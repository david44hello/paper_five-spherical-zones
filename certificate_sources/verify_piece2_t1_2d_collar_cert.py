from decimal import Decimal
import hashlib, math, os, sys, time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import verify_piece2_interval_cert as v2

EXPECTED_KERNEL_SHA = '204ed6c76ad301cbdf9e92ab131a86a26af3b9b082d3253833b902960b9a5274'
IV = v2.IV
D0, D1, D2 = v2.D0, v2.D1, v2.D2
CTX_DN = v2.CTX_DN

T_MIN_IV = IV(Decimal(63)) / IV(Decimal(64))
H2_MAX_IV = IV(D1) / IV(Decimal(64))
C_MIN_LO = (T_MIN_IV / (T_MIN_IV.sq() + H2_MAX_IV).sqrt()).lo
BETA_SPEC_MAX_HI = v2.atan_iv(IV(D1) / IV(Decimal(63))).hi

assert Decimal('0.992') < C_MIN_LO < Decimal('0.993')
assert Decimal('0.0158') < BETA_SPEC_MAX_HI < Decimal('0.0159')

C_MIN_F = float(C_MIN_LO)
BETA_SPEC_F = float(BETA_SPEC_MAX_HI)

def _build_t1_f64(u, v):
    hp = 0.5 * math.pi
    x1 = hp - u * (0.25 * math.pi + v * (math.pi / 12.0))
    x2 = u * (0.25 * math.pi - v * (math.pi / 12.0))
    x3 = u * v * (math.pi / 6.0)
    z0, z1, z2 = math.sin(x1), math.sin(x2), math.sin(x3)
    ns = [(-1.0, 0.0), (z2, math.cos(x3)), (z1, -math.cos(x2))]
    zs = [z0, z1, z2]
    uh, bh = [], []
    for i in range(3):
        dn = math.sqrt(1.0 + zs[i] * zs[i])
        uh.append((-zs[i] / dn, ns[i][0] / dn, ns[i][1] / dn))
        bh.append(math.atan(zs[i]))
    return uh, bh

def _cell_r_2d_f64(uh, bh, y, c_idx):
    nrm = math.sqrt(y[0] * y[0] + y[1] * y[1] + y[2] * y[2])
    if nrm < 1e-12 or y[0] <= 0.0:
        return -2.0
    inv = 1.0 / nrm
    yn = (y[0] * inv, y[1] * inv, y[2] * inv)
    best = math.asin(min(1.0, C_MIN_F * yn[0])) - BETA_SPEC_F
    for i in range(3):
        sgn = 1.0 if i == c_idx else -1.0
        d = sgn * (uh[i][0] * yn[0] + uh[i][1] * yn[1] + uh[i][2] * yn[2])
        if d <= -1.0:
            return -2.0
        r = math.asin(min(1.0, max(-1.0, d))) - bh[i]
        if r < best:
            best = r
    return best

def _optimize_cell_2d_f64(uh, bh, y0, c_idx):
    best_y = list(y0)
    best_r = _cell_r_2d_f64(uh, bh, best_y, c_idx)
    step = 0.20
    for _ in range(42):
        improved = False
        for ax in range(3):
            for sgn in (1.0, -1.0):
                cand = list(best_y)
                cand[ax] += sgn * step
                rc = _cell_r_2d_f64(uh, bh, cand, c_idx)
                if rc > best_r + 1e-10:
                    best_r = rc
                    best_y = cand
                    improved = True
        if not improved:
            step *= 0.5
            if step < 1e-6:
                break
    nrm = math.sqrt(best_y[0] ** 2 + best_y[1] ** 2 + best_y[2] ** 2)
    return (best_y[0] / nrm, best_y[1] / nrm, best_y[2] / nrm), best_r

def _lune3(ua, ba, ub, bb):
    cab = max(-1.0, min(1.0, ua[0] * ub[0] + ua[1] * ub[1] + ua[2] * ub[2]))
    dab = math.acos(cab)
    if dab < 1e-12:
        return ua
    th = max(0.0, min(dab, 0.5 * (dab + bb - ba)))
    ep = (ub[0] - cab * ua[0], ub[1] - cab * ua[1], ub[2] - cab * ua[2])
    en = math.sqrt(ep[0] ** 2 + ep[1] ** 2 + ep[2] ** 2)
    if en < 1e-14:
        return ua
    return tuple(math.cos(th) * ua[i] + math.sin(th) * ep[i] / en for i in range(3))

def _neg3(u):
    return (-u[0], -u[1], -u[2])

def _find_witnesses_2d_f64(u, v):
    uh, bh = _build_t1_f64(u, v)
    seeds = {
        2: [
            _lune3(_neg3(uh[0]), bh[0], _neg3(uh[1]), bh[1]),
            (0.55, 0.52, -0.65),
            (0.55, 0.52, +0.65),
            (0.45, 0.20, -0.87),
            (0.75, 0.45, -0.45),
        ],
        1: [
            _lune3(uh[1], bh[1], _neg3(uh[0]), bh[0]),
            (0.55, 0.52, +0.65),
            (0.55, 0.52, -0.65),
            (0.45, 0.20, +0.87),
            (0.75, 0.45, +0.45),
        ],
        0: [
            (0.45, -0.89, 0.0),
            _lune3(uh[0], bh[0], _neg3(uh[1]), bh[1]),
            (0.70, -0.71, 0.0),
        ],
    }
    out = []
    for c_idx in (2, 1, 0):
        best_y = seeds[c_idx][0]
        best_r = -1e9
        for sd in seeds[c_idx]:
            r = _cell_r_2d_f64(uh, bh, sd, c_idx)
            if r > best_r:
                best_r = r
                best_y = sd
        by, br = _optimize_cell_2d_f64(uh, bh, best_y, c_idx)
        if br > 1e-6 and by[0] > 1e-6:
            Y_dec = tuple(Decimal(f'{val:.8f}') for val in by)
            if Y_dec[0] > D0:
                out.append((c_idx, Y_dec, br))
    out.sort(key=lambda item: item[2], reverse=True)
    return [(c, Y) for c, Y, _ in out]

def certify_box_2d_iv(u: IV, v: IV):

    x1 = v2.HALF_PI_IV - u * (v2.QUARTER_PI_IV + v * v2.TWELFTH_PI_IV)
    x2 = u * (v2.QUARTER_PI_IV - v * v2.TWELFTH_PI_IV)
    x3 = u * v * v2.SIXTH_PI_IV

    z0 = v2.sin_iv_q1(x1)
    z1 = v2.sin_iv_q1(x2)
    z2 = v2.sin_iv_q1(x3)
    cx2 = v2.cos_iv_q1(x2)
    cx3 = v2.cos_iv_q1(x3)

    ns = [
        (IV(Decimal(-1)), IV(D0)),
        (z2, cx3),
        (z1, -cx2),
    ]
    zs = [z0, z1, z2]
    uh, bh = [], []
    for i in range(3):
        dn = (IV(D1) + zs[i].sq()).sqrt()
        uh.append((-(zs[i] / dn), ns[i][0] / dn, ns[i][1] / dn))
        bh.append(v2.atan_iv(zs[i]))

    B_lo = D0
    for bi in bh:
        B_lo = CTX_DN.add(B_lo, bi.lo)
    if B_lo >= v2.HALF_PI_IV.hi:
        return True, 'WIDTH', CTX_DN.subtract(B_lo, v2.HALF_PI_IV.hi)

    um = float((u.lo + u.hi) / D2)
    vm = float((v.lo + v.hi) / D2)
    wits = _find_witnesses_2d_f64(um, vm)

    sum_r_lo = D0
    n_used = 0
    seen_cells = set()
    for c_idx, Y_dec in wits:
        if c_idx in seen_cells or Y_dec[0] <= D0:
            continue
        Y_iv = (IV(Y_dec[0]), IV(Y_dec[1]), IV(Y_dec[2]))
        nrm_sq = Y_iv[0].sq() + Y_iv[1].sq() + Y_iv[2].sq()
        if nrm_sq.lo <= D0:
            continue
        nrm = nrm_sq.sqrt()

        d_spec = (IV(C_MIN_LO) * Y_iv[0]) / nrm
        if d_spec.lo <= D0:
            continue
        r_c_lo = CTX_DN.subtract(v2.asin_point(min(D1, d_spec.lo)).lo, BETA_SPEC_MAX_HI)
        if r_c_lo <= D0:
            continue

        feasible = True
        for i in range(3):
            dot = uh[i][0] * Y_iv[0] + uh[i][1] * Y_iv[1] + uh[i][2] * Y_iv[2]
            if i != c_idx:
                dot = -dot
            d_unit = dot / nrm
            if d_unit.lo <= D0:
                feasible = False
                break
            a_lo = v2.asin_point(min(D1, d_unit.lo)).lo
            cl_lo = CTX_DN.subtract(a_lo, bh[i].hi)
            if cl_lo <= D0:
                feasible = False
                break
            if cl_lo < r_c_lo:
                r_c_lo = cl_lo

        if feasible and r_c_lo > D0:
            seen_cells.add(c_idx)
            sum_r_lo = CTX_DN.add(sum_r_lo, r_c_lo)
            n_used += 1

    tot_lo = CTX_DN.add(B_lo, sum_r_lo)
    margin_lo = CTX_DN.subtract(tot_lo, v2.HALF_PI_IV.hi)
    if margin_lo > D0:
        return True, f'WIT_{n_used}C', margin_lo
    return False, 'SPLIT', margin_lo

def _pick_split_axis_2d_f64(ul, uh, vl, vh):
    um = 0.5 * float(ul + uh)
    vm = 0.5 * float(vl + vh)
    u_lo, b_lo = _build_t1_f64(float(ul), vm)
    u_hi, b_hi = _build_t1_f64(float(uh), vm)
    var_u = sum(abs(b_hi[i] - b_lo[i]) + math.sqrt(sum((u_hi[i][j] - u_lo[i][j]) ** 2 for j in range(3))) for i in range(3))
    u_lo, b_lo = _build_t1_f64(um, float(vl))
    u_hi, b_hi = _build_t1_f64(um, float(vh))
    var_v = sum(abs(b_hi[i] - b_lo[i]) + math.sqrt(sum((u_hi[i][j] - u_lo[i][j]) ** 2 for j in range(3))) for i in range(3))
    return 0 if var_u >= var_v else 1

def _check_grid(edges, lo, hi):
    assert edges[0] == lo and edges[-1] == hi
    for a, b in zip(edges, edges[1:]):
        assert a < b

def certify_t1_2d_collar(max_boxes=60000, max_depth=28):
    t0 = time.time()
    u_lo_c, u_hi_c = Decimal('0.125'), D1
    v_lo_c, v_hi_c = Decimal('0.03125'), D1
    assert u_lo_c * Decimal(8) == D1
    assert v_lo_c * Decimal(32) == D1

    u_edges = [Decimal('0.125') * Decimal(i) for i in range(1, 9)]
    v_edges = [
        Decimal('0.03125'), Decimal('0.0625'), Decimal('0.125'),
        Decimal('0.25'), Decimal('0.5'), Decimal('0.75'), D1,
    ]
    _check_grid(u_edges, u_lo_c, u_hi_c)
    _check_grid(v_edges, v_lo_c, v_hi_c)

    stack = []
    for ul, uh in zip(u_edges, u_edges[1:]):
        for vl, vh in zip(v_edges, v_edges[1:]):
            stack.append((ul, uh, vl, vh, 0))

    n_cert = 0
    counts = {}
    min_m = Decimal('1e9')
    worst_box = None
    max_d = 0
    uncert = []

    while stack:
        ul, uh, vl, vh, depth = stack.pop()
        ok, kind, m_lo = certify_box_2d_iv(IV(ul, uh), IV(vl, vh))
        if ok:
            n_cert += 1
            counts[kind] = counts.get(kind, 0) + 1
            if kind != 'WIDTH' and m_lo < min_m:
                min_m = m_lo
                worst_box = (ul, uh, vl, vh, kind)
            if depth > max_d:
                max_d = depth
            if n_cert % 5000 == 0:
                print(f'    ... progress: certified={n_cert}, stack={len(stack)}, elapsed={time.time()-t0:.1f}s', flush=True)
        else:
            if depth >= max_depth or (n_cert + len(stack) + len(uncert)) >= max_boxes:
                uncert.append((ul, uh, vl, vh, m_lo))
                continue
            ax = _pick_split_axis_2d_f64(ul, uh, vl, vh)
            if ax == 0:
                um = (ul + uh) / D2
                stack.append((ul, um, vl, vh, depth + 1))
                stack.append((um, uh, vl, vh, depth + 1))
            else:
                vm = (vl + vh) / D2
                stack.append((ul, uh, vl, vm, depth + 1))
                stack.append((ul, uh, vm, vh, depth + 1))

    dt = time.time() - t0
    status = 'CERTIFIED' if len(uncert) == 0 else f'PARTIAL ({len(uncert)} uncert)'
    print(f'  [{status}] 2D COLLAR t=1 CAP: t in [63/64, 1], k in [0, 1], u in [0.125, 1], v in [0.03125, 1]:')
    print(f'    Boxes={n_cert} (max_depth={max_d}, kinds={counts}) in {dt:.2f}s')
    if worst_box is not None:
        print(f'    Tightest certified non-width lower bound (exact Decimal) = +{min_m}')
        print(f'    Attaining box: u=[{worst_box[0]},{worst_box[1]}], v=[{worst_box[2]},{worst_box[3]}] ({worst_box[4]})')
    if uncert:
        print(f'    First 3 uncertified boxes:')
        for ub in uncert[:3]:
            print(f'      u=[{ub[0]},{ub[1]}], v=[{ub[2]},{ub[3]}], m={ub[4]}')
    return len(uncert) == 0, n_cert, min_m, worst_box, len(uncert)


def main():
    v2.self_test_iv()
    with open(os.path.abspath(v2.__file__), 'rb') as source:
        assert hashlib.sha256(source.read()).hexdigest() == EXPECTED_KERNEL_SHA
    ok, *_ = certify_t1_2d_collar()
    if not ok:
        raise SystemExit(2)


if __name__ == '__main__':
    main()

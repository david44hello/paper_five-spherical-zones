from decimal import Decimal, ROUND_FLOOR, ROUND_CEILING
import hashlib, math, os, sys, time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import verify_piece2_interval_cert as v2

EXPECTED_KERNEL_SHA = '204ed6c76ad301cbdf9e92ab131a86a26af3b9b082d3253833b902960b9a5274'
D0, D1, D2 = v2.D0, v2.D1, v2.D2

def _pick_split_axis_f64(hl, hh, kl, kh, ul, uh, vl, vh):

    hm = 0.5 * float(hl + hh)
    km = 0.5 * float(kl + kh)
    um = 0.5 * float(ul + uh)
    vm = 0.5 * float(vl + vh)
    bounds = [
        (float(hl), float(hh)),
        (float(kl), float(kh)),
        (float(ul), float(uh)),
        (float(vl), float(vh)),
    ]
    mid = [hm, km, um, vm]
    best_ax = 0
    best_var = -1.0
    for ax in range(4):
        lo_a, hi_a = bounds[ax]
        if hi_a - lo_a <= 1e-12:
            continue
        p_lo = list(mid); p_lo[ax] = lo_a
        p_hi = list(mid); p_hi[ax] = hi_a
        u_lo, b_lo, _ = v2._build_f64(*p_lo)
        u_hi, b_hi, _ = v2._build_f64(*p_hi)

        var = sum(abs(b_hi[i] - b_lo[i]) for i in range(5))
        for i in range(5):
            var += math.sqrt(sum((u_hi[i][j] - u_lo[i][j]) ** 2 for j in range(4)))
        if var > best_var:
            best_var = var
            best_ax = ax
    return best_ax

def certify_high_t_band(name, t_lo_dec, t_hi_dec, max_boxes=120000, max_depth=30):
    t0 = time.time()
    h_lo = (v2.IV(D1) - v2.IV(t_hi_dec)).sqrt().lo
    h_hi = (v2.IV(D1) - v2.IV(t_lo_dec)).sqrt().hi
    h_lo_c = (h_lo * Decimal('100000')).to_integral_value(rounding=ROUND_FLOOR) / Decimal('100000')
    h_hi_c = (h_hi * Decimal('100000')).to_integral_value(rounding=ROUND_CEILING) / Decimal('100000')
    assert v2.CTX_EXACT.subtract(D1, v2.CTX_EXACT.multiply(h_hi_c, h_hi_c)) <= t_lo_dec
    assert v2.CTX_EXACT.subtract(D1, v2.CTX_EXACT.multiply(h_lo_c, h_lo_c)) >= t_hi_dec

    stack = []
    nh, nk, nu, nv = 2, 1, 4, 2
    dh = (h_hi_c - h_lo_c) / Decimal(nh)
    du = D1 / Decimal(nu)
    dv = D1 / Decimal(nv)
    for ih in range(nh):
        hl = h_lo_c + dh * Decimal(ih)
        hh = h_hi_c if ih == nh - 1 else (h_lo_c + dh * Decimal(ih + 1))
        for iu in range(nu):
            ul = du * Decimal(iu); uh = D1 if iu == nu - 1 else du * Decimal(iu + 1)
            for iv_i in range(nv):
                vl = dv * Decimal(iv_i); vh = D1 if iv_i == nv - 1 else dv * Decimal(iv_i + 1)
                stack.append((hl, hh, D0, D1, ul, uh, vl, vh, 0))

    n_cert = 0
    counts = {}
    min_m = Decimal('1e9')
    worst_box = None
    max_d = 0
    uncert = []

    while stack:
        hl, hh, kl, kh, ul, uh, vl, vh, depth = stack.pop()
        ok, kind, m_lo = v2.certify_box_iv(v2.IV(hl, hh), v2.IV(kl, kh), v2.IV(ul, uh), v2.IV(vl, vh))
        if ok:
            n_cert += 1
            counts[kind] = counts.get(kind, 0) + 1
            if kind != 'WIDTH' and m_lo < min_m:
                min_m = m_lo
                worst_box = (hl, hh, kl, kh, ul, uh, vl, vh, kind)
            if depth > max_d:
                max_d = depth
        else:
            if depth >= max_depth or (n_cert + len(stack) + len(uncert)) >= max_boxes:
                uncert.append((hl, hh, kl, kh, ul, uh, vl, vh, m_lo))
                continue
            ax = _pick_split_axis_f64(hl, hh, kl, kh, ul, uh, vl, vh)
            if ax == 0:
                hm = (hl + hh) / D2
                stack.append((hl, hm, kl, kh, ul, uh, vl, vh, depth + 1))
                stack.append((hm, hh, kl, kh, ul, uh, vl, vh, depth + 1))
            elif ax == 1:
                km = (kl + kh) / D2
                stack.append((hl, hh, kl, km, ul, uh, vl, vh, depth + 1))
                stack.append((hl, hh, km, kh, ul, uh, vl, vh, depth + 1))
            elif ax == 2:
                um = (ul + uh) / D2
                stack.append((hl, hh, kl, kh, ul, um, vl, vh, depth + 1))
                stack.append((hl, hh, kl, kh, um, uh, vl, vh, depth + 1))
            else:
                vm = (vl + vh) / D2
                stack.append((hl, hh, kl, kh, ul, uh, vl, vm, depth + 1))
                stack.append((hl, hh, kl, kh, ul, uh, vm, vh, depth + 1))

    dt = time.time() - t0
    status = 'CERTIFIED' if len(uncert) == 0 else f'PARTIAL ({len(uncert)} uncert)'
    print(f'  [{status}] {name} (h in [{h_lo_c}, {h_hi_c}]):')
    print(f'    Boxes={n_cert} (max_depth={max_d}, kinds={counts}) in {dt:.2f}s')
    if worst_box is not None:
        print(f'    Tightest certified non-width lower bound (exact Decimal) = +{min_m}')
        print(f'    Attaining box: h=[{worst_box[0]},{worst_box[1]}], k=[{worst_box[2]},{worst_box[3]}], u=[{worst_box[4]},{worst_box[5]}], v=[{worst_box[6]},{worst_box[7]}] ({worst_box[8]})')
    if uncert:
        print(f'    First 3 uncertified boxes:')
        for ub in uncert[:3]:
            print(f'      h=[{ub[0]},{ub[1]}], k=[{ub[2]},{ub[3]}], u=[{ub[4]},{ub[5]}], v=[{ub[6]},{ub[7]}], m={ub[8]}')
    return len(uncert) == 0, n_cert, min_m, worst_box, len(uncert)


def main():
    v2.self_test_iv()
    with open(os.path.abspath(v2.__file__), 'rb') as source:
        assert hashlib.sha256(source.read()).hexdigest() == EXPECTED_KERNEL_SHA
    for lo, hi in [('0.90','0.96'),('0.96','0.985')]:
        ok, *_ = certify_high_t_band('['+lo+','+hi+']', Decimal(lo), Decimal(hi), max_boxes=120000, max_depth=30)
        if not ok:
            raise SystemExit(2)


if __name__ == '__main__':
    main()

from decimal import Decimal, Context, ROUND_FLOOR, ROUND_CEILING, getcontext
import hashlib, math, os, time

PREC = 24
getcontext().prec = 70
CTX_DN = Context(prec=PREC, rounding=ROUND_FLOOR)
CTX_UP = Context(prec=PREC, rounding=ROUND_CEILING)
CTX_EXACT = Context(prec=2 * PREC + 16)

D0 = Decimal(0)
D1 = Decimal(1)
D2 = Decimal(2)
D3 = Decimal(3)
D4 = Decimal(4)
D6 = Decimal(6)
D8 = Decimal(8)
D_HALF = Decimal('0.5')

class IV:

    __slots__ = ('lo', 'hi')

    def __init__(self, lo, hi=None):
        if hi is None:
            hi = lo
        if not isinstance(lo, Decimal):
            lo = Decimal(str(lo))
        if not isinstance(hi, Decimal):
            hi = Decimal(str(hi))
        if lo > hi:
            raise ValueError(f'Empty interval: [{lo}, {hi}]')
        self.lo = lo
        self.hi = hi

    def __add__(self, o):
        if not isinstance(o, IV):
            o = IV(o)
        return IV(CTX_DN.add(self.lo, o.lo), CTX_UP.add(self.hi, o.hi))

    def __sub__(self, o):
        if not isinstance(o, IV):
            o = IV(o)
        return IV(CTX_DN.subtract(self.lo, o.hi), CTX_UP.subtract(self.hi, o.lo))

    def __neg__(self):
        return IV(self.hi.copy_negate(), self.lo.copy_negate())

    def __mul__(self, o):
        if not isinstance(o, IV):
            o = IV(o)
        a, b, c, d = self.lo, self.hi, o.lo, o.hi
        p_dn = (CTX_DN.multiply(a, c), CTX_DN.multiply(a, d),
                CTX_DN.multiply(b, c), CTX_DN.multiply(b, d))
        p_up = (CTX_UP.multiply(a, c), CTX_UP.multiply(a, d),
                CTX_UP.multiply(b, c), CTX_UP.multiply(b, d))
        return IV(min(p_dn), max(p_up))

    def __truediv__(self, o):
        if not isinstance(o, IV):
            o = IV(o)
        if o.lo <= D0 <= o.hi:
            raise ZeroDivisionError(f'Division by zero-containing interval: [{o.lo}, {o.hi}]')
        a, b, c, d = self.lo, self.hi, o.lo, o.hi
        q_dn = (CTX_DN.divide(a, c), CTX_DN.divide(a, d),
                CTX_DN.divide(b, c), CTX_DN.divide(b, d))
        q_up = (CTX_UP.divide(a, c), CTX_UP.divide(a, d),
                CTX_UP.divide(b, c), CTX_UP.divide(b, d))
        return IV(min(q_dn), max(q_up))

    def sq(self):
        if self.lo <= D0 <= self.hi:
            m = max(self.lo.copy_negate(), self.hi)
            return IV(D0, CTX_UP.multiply(m, m))
        a = self.lo.copy_abs()
        b = self.hi.copy_abs()
        if a > b:
            a, b = b, a
        return IV(CTX_DN.multiply(a, a), CTX_UP.multiply(b, b))

    def sqrt(self):

        if self.lo < D0:
            raise ValueError(f'sqrt of negative interval: [{self.lo}, {self.hi}]')
        if self.lo == D0:
            lo_s = D0
        else:
            lo_s = CTX_DN.sqrt(self.lo)
            while CTX_EXACT.multiply(lo_s, lo_s) > self.lo:
                lo_s = CTX_DN.next_minus(lo_s)
        if self.hi == D0:
            hi_s = D0
        else:
            hi_s = CTX_UP.sqrt(self.hi)
            while CTX_EXACT.multiply(hi_s, hi_s) < self.hi:
                hi_s = CTX_UP.next_plus(hi_s)
        return IV(lo_s, hi_s)

_FACT = [Decimal(math.factorial(_k)) for _k in range(34)]

def _atan_small_iv(y: IV) -> IV:

    assert D0 <= y.lo and y.hi <= Decimal('0.25')
    y2 = y.sq()
    term = y
    s_cur = y
    for k in range(1, 19):
        term = term * y2
        denom = Decimal(2 * k + 1)
        s_cur = (s_cur - (term / denom)) if (k % 2 == 1) else (s_cur + (term / denom))
    s_even_hi = s_cur.hi
    term = term * y2
    s_odd = s_cur - (term / Decimal(39))
    return IV(s_odd.lo, s_even_hi)

def atan_point(x: Decimal) -> IV:
    if x < D0:
        raise ValueError('atan_point expects x >= 0')
    if x == D0:
        return IV(D0, D0)
    v = IV(x, x)
    for _ in range(3):
        v = v / (IV(D1) + (IV(D1) + v.sq()).sqrt())
    return IV(D8) * _atan_small_iv(v)

def atan_iv(X: IV) -> IV:
    return IV(atan_point(X.lo).lo, atan_point(X.hi).hi)

PI_IV = IV(Decimal(16)) * _atan_small_iv(IV(D1) / IV(Decimal(5))) - IV(D4) * _atan_small_iv(IV(D1) / IV(Decimal(239)))
HALF_PI_IV = PI_IV / IV(D2)
QUARTER_PI_IV = PI_IV / IV(D4)
SIXTH_PI_IV = PI_IV / IV(D6)
TWELFTH_PI_IV = PI_IV / IV(Decimal(12))

def asin_point(x: Decimal) -> IV:
    if x < D0 or x > D1:
        raise ValueError(f'asin_point domain error: {x}')
    if x == D0:
        return IV(D0, D0)
    if x == D1:
        return HALF_PI_IV
    vx = IV(x, x)
    t = vx / (IV(D1) - vx.sq()).sqrt()
    return IV(atan_point(t.lo).lo, atan_point(t.hi).hi)

def asin_iv(X: IV) -> IV:
    return IV(asin_point(X.lo).lo, asin_point(X.hi).hi)

def sin_point_q1(x: Decimal) -> IV:

    if x < D0:
        raise ValueError(f'sin_point_q1 domain error: {x}')
    if x == D0:
        return IV(D0, D0)
    v = IV(x, x)
    v2 = v.sq()
    term = v
    s_cur = v
    for k in range(1, 14):
        term = term * v2
        c = term / _FACT[2 * k + 1]
        s_cur = (s_cur - c) if (k % 2 == 1) else (s_cur + c)
    lo_b = s_cur.lo
    term = term * v2
    hi_b = (s_cur + term / _FACT[29]).hi
    return IV(max(D0, lo_b), min(D1, hi_b))

def cos_point_q1(x: Decimal) -> IV:

    if x < D0:
        raise ValueError(f'cos_point_q1 domain error: {x}')
    if x == D0:
        return IV(D1, D1)
    v = IV(x, x)
    v2 = v.sq()
    term = IV(D1, D1)
    s_cur = IV(D1, D1)
    for k in range(1, 14):
        term = term * v2
        c = term / _FACT[2 * k]
        s_cur = (s_cur - c) if (k % 2 == 1) else (s_cur + c)
    lo_b = s_cur.lo
    term = term * v2
    hi_b = (s_cur + term / _FACT[28]).hi
    return IV(max(D0, lo_b), min(D1, hi_b))

def sin_iv_q1(X: IV) -> IV:
    assert D0 <= X.lo and X.hi <= HALF_PI_IV.hi
    hi_v = D1 if X.hi >= HALF_PI_IV.lo else sin_point_q1(X.hi).hi
    return IV(sin_point_q1(min(X.lo, HALF_PI_IV.lo)).lo, hi_v)

def cos_iv_q1(X: IV) -> IV:
    assert D0 <= X.lo and X.hi <= HALF_PI_IV.hi
    lo_v = D0 if X.hi >= HALF_PI_IV.lo else cos_point_q1(X.hi).lo
    return IV(lo_v, cos_point_q1(min(X.lo, HALF_PI_IV.lo)).hi)

def self_test_iv():
    assert Decimal('3.14159265358979323846') < PI_IV.lo < PI_IV.hi < Decimal('3.14159265358979323847')
    r2_s = IV(D2).sqrt()
    assert r2_s.lo < r2_s.hi and CTX_EXACT.multiply(r2_s.lo, r2_s.lo) < D2 < CTX_EXACT.multiply(r2_s.hi, r2_s.hi)
    q13 = IV(D1) / IV(D3)
    assert CTX_EXACT.multiply(q13.lo, D3) < D1 < CTX_EXACT.multiply(q13.hi, D3)
    s30 = sin_iv_q1(PI_IV / IV(D6))
    assert s30.lo <= D_HALF <= s30.hi
    c60 = cos_iv_q1(PI_IV / IV(D3))
    assert c60.lo <= D_HALF <= c60.hi
    a30 = asin_iv(IV(D_HALF))
    p6 = PI_IV / IV(D6)
    assert a30.lo <= p6.hi and p6.lo <= a30.hi

def _build_f64(h, k, u, v):
    t = 1.0 - h * h
    s = math.sqrt(t)
    al = (1.0 - k * k) * h * h / (2.0 * (1.0 + t))
    delta = 0.5 * k * math.sqrt(1.0 + 2.0 * al)
    P = 0.5 + delta
    b = (1.0 + al) * t + al
    H = (1.0 - k * k) * h / (2.0 * (1.0 + t))
    n1 = math.hypot(P, H)
    n2 = math.hypot(b, P * h)
    u0 = (P / n1, H / n1, 0.0, 0.0)
    u1 = (b / n2, -P * h / n2, 0.0, 0.0)
    b0 = math.asin(min(1.0, al / n1))
    b1 = math.asin(min(1.0, P * h * h / n2))

    hp = 0.5 * math.pi
    base = (1.0 - v) * (0.25 * math.pi) + v * (math.pi / 6.0)
    x1 = (1.0 - u) * hp + u * base
    x2 = u * base
    x3 = u * v * (math.pi / 6.0)
    z0, z1, z2 = math.sin(x1), math.sin(x2), math.sin(x3)
    ns = [(-1.0, 0.0), (z2, math.cos(x3)), (z1, -math.cos(x2))]
    zs = [z0, z1, z2]
    us = [u0, u1]
    bs = [b0, b1]
    for i in range(3):
        dn = math.sqrt(1.0 + t * zs[i] * zs[i])
        us.append((-s * zs[i] / dn, 0.0, ns[i][0] / dn, ns[i][1] / dn))
        bs.append(math.atan(s * zs[i]))
    return us, bs, (t, s, al, P, b, H, z0, z1, z2)

def _cell_r_f64(us, bs, x, c_idx):

    nrm = math.sqrt(x[0]*x[0] + x[1]*x[1] + x[2]*x[2] + x[3]*x[3])
    if nrm < 1e-12:
        return -1.0
    inv = 1.0 / nrm
    xn = (x[0]*inv, x[1]*inv, x[2]*inv, x[3]*inv)
    best = 1e9
    for i in range(5):
        sgn = 1.0 if (i < 2 or i == 2 + c_idx) else -1.0
        d = sgn * (us[i][0]*xn[0] + us[i][1]*xn[1] + us[i][2]*xn[2] + us[i][3]*xn[3])
        if d <= -1.0:
            return -2.0
        r = math.asin(min(1.0, max(-1.0, d))) - bs[i]
        if r < best:
            best = r
    return best

def _optimize_cell_f64(us, bs, x0, c_idx):

    best_x = list(x0)
    best_r = _cell_r_f64(us, bs, best_x, c_idx)
    step = 0.16
    for _ in range(18):
        improved = False
        for axis in range(4):
            for sgn in (1.0, -1.0):
                cand = list(best_x)
                cand[axis] += sgn * step
                rc = _cell_r_f64(us, bs, cand, c_idx)
                if rc > best_r + 1e-8:
                    best_r = rc
                    best_x = cand
                    improved = True
        if not improved:
            step *= 0.55
            if step < 1e-4:
                break
    nrm = math.sqrt(sum(v*v for v in best_x))
    return tuple(v / nrm for v in best_x), best_r

def _lune_center_f64(ua, ba, ub, bb):
    cab = max(-1.0, min(1.0, sum(ua[i]*ub[i] for i in range(4))))
    dab = math.acos(cab)
    if dab < 1e-12:
        return ua
    th = max(0.0, min(dab, 0.5 * (dab + bb - ba)))
    ep = tuple(ub[i] - cab * ua[i] for i in range(4))
    en = math.sqrt(sum(v*v for v in ep))
    if en < 1e-14:
        return ua
    return tuple(math.cos(th) * ua[i] + math.sin(th) * ep[i] / en for i in range(4))

def _neg4(u):
    return (-u[0], -u[1], -u[2], -u[3])

def _find_witnesses_f64(h, k, u, v):

    us, bs, meta = _build_f64(h, k, u, v)

    seeds = {
        2: [
            _lune_center_f64(_neg4(us[2]), bs[2], _neg4(us[3]), bs[3]),
            (0.55, -0.068, 0.52, -0.65),
            (0.55, -0.068, 0.52, +0.65),
            (0.45, 0.0, 0.20, -0.87),
            (us[1][0], us[1][1], 0.5, -0.5),
        ],
        1: [
            _lune_center_f64(us[3], bs[3], _neg4(us[2]), bs[2]),
            (0.55, -0.068, 0.52, +0.65),
            (0.55, -0.068, 0.52, -0.65),
            (0.45, 0.0, 0.20, +0.87),
            (us[1][0], us[1][1], 0.5, +0.5),
        ],
        0: [
            (0.45, 0.0, -0.89, 0.0),
            _lune_center_f64(us[2], bs[2], _neg4(us[3]), bs[3]),
            (0.70, 0.0, -0.71, 0.0),
        ],
    }
    out = []
    for c_idx in (2, 1, 0):
        best_x = seeds[c_idx][0]
        best_r = -1e9
        for sd in seeds[c_idx]:
            r = _cell_r_f64(us, bs, sd, c_idx)
            if r > best_r:
                best_r = r
                best_x = sd

        bx, br = _optimize_cell_f64(us, bs, best_x, c_idx)
        if br > 1e-4:

            Y_dec = tuple(Decimal(f'{val:.6f}') for val in bx)
            out.append((c_idx, Y_dec, br))

    out.sort(key=lambda item: item[2], reverse=True)
    return [(c, Y) for c, Y, _ in out]

def build_poles_iv(h: IV, k: IV, u: IV, v: IV):

    h2 = h.sq()
    t = IV(D1) - h2
    s = t.sqrt()
    k2 = k.sq()
    one_m_k2 = IV(D1) - k2
    two_1pt = IV(D2) * (IV(D2) - h2)

    h2_lo = IV(h.lo).sq()
    h2_hi = IV(h.hi).sq()
    f_h2 = IV((h2_lo / (IV(D2) * (IV(D2) - h2_lo))).lo, (h2_hi / (IV(D2) * (IV(D2) - h2_hi))).hi)
    al = one_m_k2 * f_h2
    delta = (k * (IV(D1) + IV(D2) * al).sqrt()) / IV(D2)
    P = IV(D_HALF) + delta

    b = IV(D1) - ((IV(D1) + k2) * h2) / IV(D2)

    f_h1 = IV((IV(h.lo) / (IV(D2) * (IV(D2) - h2_lo))).lo, (IV(h.hi) / (IV(D2) * (IV(D2) - h2_hi))).hi)
    H = one_m_k2 * f_h1

    n1 = (P.sq() + H.sq()).sqrt()
    n2 = (b.sq() + (P * h).sq()).sqrt()

    u0 = (P / n1, H / n1, IV(D0), IV(D0))
    u1 = (b / n2, -(P * h) / n2, IV(D0), IV(D0))
    sb0 = al / n1
    sb1 = (P * h2) / n2
    if sb0.hi > D1 or sb1.hi > D1:
        return None, None
    b0 = asin_iv(sb0)
    b1 = asin_iv(sb1)

    x1 = HALF_PI_IV - u * (QUARTER_PI_IV + v * TWELFTH_PI_IV)
    x2 = u * (QUARTER_PI_IV - v * TWELFTH_PI_IV)
    x3 = u * v * SIXTH_PI_IV

    z0 = sin_iv_q1(x1)
    z1 = sin_iv_q1(x2)
    z2 = sin_iv_q1(x3)
    cx2 = cos_iv_q1(x2)
    cx3 = cos_iv_q1(x3)

    ns = [
        (IV(Decimal(-1)), IV(D0)),
        (z2, cx3),
        (z1, -cx2),
    ]
    zs = [z0, z1, z2]
    us = [u0, u1]
    bs = [b0, b1]
    for i in range(3):
        sz = s * zs[i]
        dn = (IV(D1) + sz.sq()).sqrt()
        us.append((-(sz / dn), IV(D0), ns[i][0] / dn, ns[i][1] / dn))
        bs.append(atan_iv(sz))
    return us, bs

def certify_box_iv(h: IV, k: IV, u: IV, v: IV):

    us, bs = build_poles_iv(h, k, u, v)
    if us is None:
        return False, 'SPLIT', Decimal('-1')
    B_lo = D0
    for bi in bs:
        B_lo = CTX_DN.add(B_lo, bi.lo)
    if B_lo >= HALF_PI_IV.hi:
        return True, 'WIDTH', CTX_DN.subtract(B_lo, HALF_PI_IV.hi)

    hm = float((h.lo + h.hi) / D2)
    km = float((k.lo + k.hi) / D2)
    um = float((u.lo + u.hi) / D2)
    vm = float((v.lo + v.hi) / D2)
    wits = _find_witnesses_f64(hm, km, um, vm)

    sum_r_lo = D0
    n_used = 0
    for c_idx, Y_dec in wits:
        Y_iv = tuple(IV(y) for y in Y_dec)
        nrm_sq = Y_iv[0].sq() + Y_iv[1].sq() + Y_iv[2].sq() + Y_iv[3].sq()
        if nrm_sq.lo <= D0:
            continue
        nrm = nrm_sq.sqrt()
        r_c_lo = Decimal('10')
        feasible = True
        for i in range(5):
            dot = us[i][0] * Y_iv[0] + us[i][1] * Y_iv[1] + us[i][2] * Y_iv[2] + us[i][3] * Y_iv[3]
            if not (i < 2 or i == 2 + c_idx):
                dot = -dot
            d_unit = dot / nrm
            if d_unit.lo <= D0:
                feasible = False
                break
            d_clamped = min(D1, d_unit.lo)
            a_lo = asin_point(d_clamped).lo
            cl_lo = CTX_DN.subtract(a_lo, bs[i].hi)
            if cl_lo <= D0:
                feasible = False
                break
            if cl_lo < r_c_lo:
                r_c_lo = cl_lo
        if feasible and r_c_lo > D0:
            sum_r_lo = CTX_DN.add(sum_r_lo, r_c_lo)
            n_used += 1

    tot_lo = CTX_DN.add(B_lo, sum_r_lo)
    margin_lo = CTX_DN.subtract(tot_lo, HALF_PI_IV.hi)
    if margin_lo > D0:
        return True, f'WIT_{n_used}C', margin_lo
    return False, 'SPLIT', margin_lo

def certify_piece2_band(name, t_lo_dec, t_hi_dec, max_boxes=40000, max_depth=28):

    t0 = time.time()
    h_lo = (IV(D1) - IV(t_hi_dec)).sqrt().lo
    h_hi = (IV(D1) - IV(t_lo_dec)).sqrt().hi

    h_lo_c = (h_lo * Decimal('100000')).to_integral_value(rounding=ROUND_FLOOR) / Decimal('100000')
    h_hi_c = (h_hi * Decimal('100000')).to_integral_value(rounding=ROUND_CEILING) / Decimal('100000')

    assert CTX_EXACT.subtract(D1, CTX_EXACT.multiply(h_hi_c, h_hi_c)) <= t_lo_dec
    assert CTX_EXACT.subtract(D1, CTX_EXACT.multiply(h_lo_c, h_lo_c)) >= t_hi_dec

    stack = []
    nh, nk, nu, nv = 4, 2, 4, 4
    dh = (h_hi_c - h_lo_c) / Decimal(nh)
    dk = D1 / Decimal(nk)
    du = D1 / Decimal(nu)
    dv = D1 / Decimal(nv)
    for ih in range(nh):
        hl = h_lo_c + dh * Decimal(ih)
        hh = h_hi_c if ih == nh - 1 else (h_lo_c + dh * Decimal(ih + 1))
        for ik in range(nk):
            kl = dk * Decimal(ik); kh = D1 if ik == nk - 1 else dk * Decimal(ik + 1)
            for iu in range(nu):
                ul = du * Decimal(iu); uh = D1 if iu == nu - 1 else du * Decimal(iu + 1)
                for iv_i in range(nv):
                    vl = dv * Decimal(iv_i); vh = D1 if iv_i == nv - 1 else dv * Decimal(iv_i + 1)
                    stack.append((hl, hh, kl, kh, ul, uh, vl, vh, 0))

    n_cert = 0
    counts = {}
    min_m = Decimal('1e9')
    worst_box = None
    max_d = 0
    uncert = []
    scale = (h_hi_c - h_lo_c, D1, D1, D1)

    while stack:
        hl, hh, kl, kh, ul, uh, vl, vh, depth = stack.pop()
        ok, kind, m_lo = certify_box_iv(IV(hl, hh), IV(kl, kh), IV(ul, uh), IV(vl, vh))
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

            widths = [
                (hh - hl) / scale[0] * Decimal('1.2'),
                (kh - kl) / scale[1] * Decimal('0.8'),
                (uh - ul) / scale[2] * Decimal('1.5'),
                (vh - vl) / scale[3] * Decimal('1.3'),
            ]
            ax = max(range(4), key=lambda i: widths[i])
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
        print(f'    First 3 uncertified boxes (for residual diagnosis):')
        for ub in uncert[:3]:
            print(f'      h=[{ub[0]},{ub[1]}], k=[{ub[2]},{ub[3]}], u=[{ub[4]},{ub[5]}], v=[{ub[6]},{ub[7]}], m={ub[8]}')
    return len(uncert) == 0, n_cert, min_m, worst_box, len(uncert)


def main():
    self_test_iv()
    for lo, hi in [('0.52','0.75'),('0.75','0.90')]:
        ok, *_ = certify_piece2_band('['+lo+','+hi+']', Decimal(lo), Decimal(hi), max_boxes=30000, max_depth=26)
        if not ok:
            raise SystemExit(2)


if __name__ == '__main__':
    main()

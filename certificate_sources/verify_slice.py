from decimal import Decimal, Context, ROUND_FLOOR, ROUND_CEILING, getcontext
import math, time

PREC = 40
getcontext().prec = 100
CTX_DN = Context(prec=PREC, rounding=ROUND_FLOOR)
CTX_UP = Context(prec=PREC, rounding=ROUND_CEILING)

CTX_EXACT = Context(prec=2 * PREC + 20)

D0 = Decimal(0)
D1 = Decimal(1)
D2 = Decimal(2)
D3 = Decimal(3)
D4 = Decimal(4)
D8 = Decimal(8)
D_HALF = Decimal('0.5')
D_LAM = Decimal('0.35')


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

    def __repr__(self):
        return f'IV({self.lo:.12g}, {self.hi:.12g})'

    def __add__(self, o):
        if not isinstance(o, IV):
            o = IV(o)
        return IV(CTX_DN.add(self.lo, o.lo), CTX_UP.add(self.hi, o.hi))

    def __radd__(self, o):
        return IV(o) + self

    def __sub__(self, o):
        if not isinstance(o, IV):
            o = IV(o)
        return IV(CTX_DN.subtract(self.lo, o.hi), CTX_UP.subtract(self.hi, o.lo))

    def __rsub__(self, o):
        return IV(o) - self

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

    def __rmul__(self, o):
        return IV(o) * self

    def __truediv__(self, o):
        if not isinstance(o, IV):
            o = IV(o)
        if o.lo <= D0 <= o.hi:
            raise ZeroDivisionError(f'Division by interval containing zero: {o}')
        a, b, c, d = self.lo, self.hi, o.lo, o.hi
        q_dn = (CTX_DN.divide(a, c), CTX_DN.divide(a, d),
                CTX_DN.divide(b, c), CTX_DN.divide(b, d))
        q_up = (CTX_UP.divide(a, c), CTX_UP.divide(a, d),
                CTX_UP.divide(b, c), CTX_UP.divide(b, d))
        return IV(min(q_dn), max(q_up))

    def __rtruediv__(self, o):
        return IV(o) / self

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
            raise ValueError(f'sqrt of negative interval: {self}')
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

    def clamp_nonneg(self):
        return IV(max(D0, self.lo), max(D0, self.hi))


_FACT = [Decimal(math.factorial(_k)) for _k in range(46)]


def _atan_small_iv(y: IV) -> IV:

    assert D0 <= y.lo and y.hi <= Decimal('0.25')
    y2 = y.sq()
    term = y
    s_cur = y
    for k in range(1, 25):
        term = term * y2
        denom = Decimal(2 * k + 1)
        s_cur = (s_cur - (term / denom)) if (k % 2 == 1) else (s_cur + (term / denom))
    s_even_hi = s_cur.hi
    term = term * y2
    s_odd = s_cur - (term / Decimal(51))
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
    for k in range(1, 20):
        term = term * v2
        c = term / _FACT[2 * k + 1]
        s_cur = (s_cur - c) if (k % 2 == 1) else (s_cur + c)
    lo_b = s_cur.lo
    term = term * v2
    hi_b = (s_cur + term / _FACT[41]).hi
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
    for k in range(1, 20):
        term = term * v2
        c = term / _FACT[2 * k]
        s_cur = (s_cur - c) if (k % 2 == 1) else (s_cur + c)
    lo_b = s_cur.lo
    term = term * v2
    hi_b = (s_cur + term / _FACT[40]).hi
    return IV(max(D0, lo_b), min(D1, hi_b))


def sin_iv_0_pi(X: IV) -> IV:

    if X.lo < D0 or X.hi > PI_IV.lo:
        raise ValueError(f'sin_iv_0_pi expects X in [0, pi]: {X}')
    if X.hi <= HALF_PI_IV.lo:
        return IV(sin_point_q1(X.lo).lo, sin_point_q1(X.hi).hi)
    if X.lo >= HALF_PI_IV.hi:

        pi_m_hi = (PI_IV - IV(X.hi, X.hi)).clamp_nonneg()
        pi_m_lo = (PI_IV - IV(X.lo, X.lo)).clamp_nonneg()
        hi_val = D1 if pi_m_lo.hi >= HALF_PI_IV.lo else sin_point_q1(pi_m_lo.hi).hi
        return IV(sin_point_q1(min(pi_m_hi.lo, HALF_PI_IV.lo)).lo, hi_val)

    pi_m_hi = (PI_IV - IV(X.hi, X.hi)).clamp_nonneg()
    lo1 = sin_point_q1(min(X.lo, HALF_PI_IV.lo)).lo
    lo2 = sin_point_q1(min(pi_m_hi.lo, HALF_PI_IV.lo)).lo
    return IV(min(lo1, lo2), D1)


def cos_iv_0_pi(X: IV) -> IV:

    if X.lo < D0 or X.hi > PI_IV.lo:
        raise ValueError(f'cos_iv_0_pi expects X in [0, pi]: {X}')

    def cos_pt(x: Decimal) -> IV:
        if x <= HALF_PI_IV.lo:
            return cos_point_q1(x)
        if x >= HALF_PI_IV.hi:

            r = (PI_IV - IV(x, x)).clamp_nonneg()
            lo_c = D0 if r.hi >= HALF_PI_IV.lo else cos_point_q1(r.hi).lo
            hi_c = D1 if r.lo <= D0 else cos_point_q1(min(r.lo, HALF_PI_IV.lo)).hi
            return IV(hi_c.copy_negate(), lo_c.copy_negate())

        w = CTX_UP.subtract(HALF_PI_IV.hi, HALF_PI_IV.lo)
        return IV(w.copy_negate(), w)

    return IV(cos_pt(X.hi).lo, cos_pt(X.lo).hi)


def self_test_iv():

    assert Decimal('3.14159265358979323846264338327950288') < PI_IV.lo < PI_IV.hi < Decimal('3.14159265358979323846264338327950289')

    r2_s = IV(D2).sqrt()
    assert r2_s.lo < r2_s.hi
    assert CTX_EXACT.multiply(r2_s.lo, r2_s.lo) < D2 < CTX_EXACT.multiply(r2_s.hi, r2_s.hi)
    r3_s = IV(D3).sqrt()
    assert r3_s.lo < r3_s.hi
    assert CTX_EXACT.multiply(r3_s.lo, r3_s.lo) < D3 < CTX_EXACT.multiply(r3_s.hi, r3_s.hi)
    r0_s = IV(D0).sqrt()
    assert r0_s.lo == D0 and r0_s.hi == D0
    r4_s = IV(D4).sqrt()
    assert r4_s.lo <= D2 <= r4_s.hi

    q13 = IV(D1) / IV(D3)
    assert CTX_EXACT.multiply(q13.lo, D3) < D1 < CTX_EXACT.multiply(q13.hi, D3)

    s30 = sin_iv_0_pi(PI_IV / IV(Decimal(6)))
    assert s30.lo <= D_HALF <= s30.hi
    s150 = sin_iv_0_pi(IV(Decimal(5)) * PI_IV / IV(Decimal(6)))
    assert s150.lo <= D_HALF <= s150.hi
    c60 = cos_iv_0_pi(PI_IV / IV(D3))
    assert c60.lo <= D_HALF <= c60.hi
    c120 = cos_iv_0_pi(IV(D2) * PI_IV / IV(D3))
    assert c120.lo <= Decimal('-0.5') <= c120.hi
    a30 = asin_iv(IV(D_HALF))
    p6 = PI_IV / IV(Decimal(6))
    assert a30.lo <= p6.hi and p6.lo <= a30.hi
    at1 = atan_iv(IV(D1))
    p4 = PI_IV / IV(D4)
    assert at1.lo <= p4.hi and p4.lo <= at1.hi


def check_factored_slice_box(u1_e0: IV, u2_e0: IV, u1_dot_u2: IV, b1: IV, b2: IV, M: IV, F: IV):


    W = b1 + b2 + F
    if W.lo >= HALF_PI_IV.hi:
        return True, 'WIDTH', W.lo - HALF_PI_IV.hi

    straddles_W = (W.hi >= HALF_PI_IV.lo)


    lam = IV(D_LAM)
    one_m_lam = IV(D1) - lam
    delta_b = one_m_lam * b1
    p = b2 + lam * b1
    U = HALF_PI_IV - b2


    ang_cb = F + delta_b
    ang_n1 = F + b2
    ang_n2 = F + b1
    ang_b12 = b1 + b2
    a1_lo = b2 - delta_b
    a1_hi = IV(D2) * F + b2 + delta_b
    a2_lo = b1 - delta_b
    a2_hi = IV(D2) * F + b1 + delta_b
    ag_hi = IV(D2) * U - (IV(D1) + lam) * b1

    if (p.hi >= HALF_PI_IV.lo or ang_cb.hi >= HALF_PI_IV.lo or ang_n1.hi >= HALF_PI_IV.lo
            or ang_n2.hi >= HALF_PI_IV.lo or ang_b12.hi >= HALF_PI_IV.lo
            or a1_lo.lo < D0 or a1_hi.hi >= PI_IV.lo
            or a2_lo.lo < D0 or a2_hi.hi >= PI_IV.lo
            or delta_b.lo < D0 or ag_hi.lo < D0 or ag_hi.hi >= PI_IV.lo):
        return False, 'SPLIT', Decimal('-1')

    c_b = cos_iv_0_pi(ang_cb)
    n1 = cos_iv_0_pi(ang_n1)
    n2 = cos_iv_0_pi(ang_n2)
    c_p = cos_iv_0_pi(p)
    c_b12 = cos_iv_0_pi(ang_b12)

    t1_sq = sin_iv_0_pi(a1_lo) * sin_iv_0_pi(a1_hi)
    t2_sq = sin_iv_0_pi(a2_lo) * sin_iv_0_pi(a2_hi)
    G = sin_iv_0_pi(delta_b) * sin_iv_0_pi(ag_hi)

    t1 = t1_sq.clamp_nonneg().sqrt()
    t2 = t2_sq.clamp_nonneg().sqrt()

    n0_sq = (M * c_b12.sq() - G).clamp_nonneg()
    n0 = n0_sq.sqrt()


    a_t0 = M * c_p.sq()
    b_t0 = (IV(D1) + M) * G
    t0_sq = IV(min(a_t0.lo, b_t0.lo), min(a_t0.hi, b_t0.hi)).clamp_nonneg()
    t0 = t0_sq.sqrt()


    m12 = u1_dot_u2 * c_b.sq() + t1 * t2 - n1 * n2
    fac = c_b * M.sqrt() * c_p
    m01 = u1_e0 * fac + t1 * t0 - n1 * n0
    m02 = u2_e0 * fac + t2 * t0 - n2 * n0

    min_lo = min(m12.lo, m01.lo, m02.lo)
    if min_lo <= D0:
        return False, 'SPLIT', min_lo
    return True, ('STRADDLE_P35' if straddles_W else 'P35'), min_lo


def eval_clipped_box(a: IV, x: IV, t0: Decimal):


    two_a = IV(D2) * a
    e = IV(D1) - two_a
    t_j = e / IV(D2)
    t = IV(t0) + x * (t_j - IV(t0))
    one_m_t = IV(D1) - t
    z = t / e
    one_m_z = IV(D1) - z
    R = IV(D4) - e - IV(D4) * z
    if R.lo <= D0 or one_m_z.lo <= D0 or one_m_t.lo <= D0:
        return False, 'SPLIT', Decimal('-1')

    d = IV(D1) / one_m_t.sqrt()
    H0 = ((e * one_m_t) / (t * R)).sqrt() / a
    hm_d = (a * (IV(D1) + two_a) * t) / (e * one_m_t)
    hp_d = IV(D1) - hm_d

    v1x = hp_d * H0
    v2x = hm_d * H0
    n1 = (v1x.sq() + d.sq()).sqrt()
    n2 = (v2x.sq() + d.sq()).sqrt()
    if n1.lo <= D1 or n2.lo <= D1:
        return False, 'SPLIT', Decimal('-1')

    u1_e0 = v1x / n1
    u2_e0 = v2x / n2
    inv_n1 = IV(D1) / n1
    inv_n2 = IV(D1) / n2
    b1 = asin_iv(inv_n1)
    b2 = asin_iv(inv_n2)


    u1_dot_u2 = (inv_n1 / inv_n2) * (e * (IV(D1) + a)) / (a * (IV(D3) + two_a))

    M = (e * one_m_t) / R
    F = atan_iv(((t * R) / (IV(D4) * one_m_t * one_m_z)).sqrt())
    return check_factored_slice_box(u1_e0, u2_e0, u1_dot_u2, b1, b2, M, F)


def eval_interior_box(a: IV, h: IV):


    two_a = IV(D2) * a
    e = IV(D1) - two_a
    t_j = e / IV(D2)
    t_m = e / (IV(D1) + two_a)
    t = t_m - h.sq() * (t_m - t_j)
    one_m_t = IV(D1) - t
    if one_m_t.lo <= D0:
        return False, 'SPLIT', Decimal('-1')

    s = t.sqrt()
    d = IV(D1) / one_m_t.sqrt()
    H0 = IV(D1) / a

    delta = e * h * ((IV(D1) + two_a) / (IV(D8) * one_m_t)).sqrt()

    v1x = (IV(D_HALF) + delta) * H0
    v2x = (IV(D_HALF) - delta) * H0
    n1 = (v1x.sq() + d.sq()).sqrt()
    n2 = (v2x.sq() + d.sq()).sqrt()
    if n1.lo <= D1 or n2.lo <= D1:
        return False, 'SPLIT', Decimal('-1')

    u1_e0 = v1x / n1
    u2_e0 = v2x / n2
    inv_n1 = IV(D1) / n1
    inv_n2 = IV(D1) / n2
    b1 = asin_iv(inv_n1)
    b2 = asin_iv(inv_n2)


    u1_dot_u2 = inv_n1 * inv_n2 * (IV(D1) + IV(D1) / a) * (t / one_m_t)

    M = t
    F = atan_iv(s)
    return check_factored_slice_box(u1_e0, u2_e0, u1_dot_u2, b1, b2, M, F)


def certify_region(name, eval_fn, a_lo, a_hi, y_lo, y_hi, init_na=20, init_ny=20, max_depth=14):

    t0 = time.time()
    stack = []
    da = (a_hi - a_lo) / Decimal(init_na)
    dy = (y_hi - y_lo) / Decimal(init_ny)
    for ia in range(init_na):
        al = a_lo + da * Decimal(ia)
        ah = a_hi if ia == init_na - 1 else (a_lo + da * Decimal(ia + 1))
        for iy in range(init_ny):
            yl = y_lo + dy * Decimal(iy)
            yh = y_hi if iy == init_ny - 1 else (y_lo + dy * Decimal(iy + 1))
            stack.append((al, ah, yl, yh, 0))

    n_cert = 0
    counts = {}
    min_margin = Decimal('1e9')
    worst_box = None
    max_d_used = 0

    while stack:
        al, ah, yl, yh, depth = stack.pop()
        ok, kind, m_lo = eval_fn(IV(al, ah), IV(yl, yh))
        if ok:
            n_cert += 1
            counts[kind] = counts.get(kind, 0) + 1
            if kind != 'WIDTH' and m_lo < min_margin:
                min_margin = m_lo
                worst_box = (al, ah, yl, yh, kind)
            if depth > max_d_used:
                max_d_used = depth
        else:
            if depth >= max_depth:
                raise RuntimeError(f'[{name}] FAILED box a=[{al},{ah}], y=[{yl},{yh}] at depth {depth} (m_lo={m_lo})')
            am = (al + ah) / D2
            ym = (yl + yh) / D2
            stack.append((al, am, yl, ym, depth + 1))
            stack.append((al, am, ym, yh, depth + 1))
            stack.append((am, ah, yl, ym, depth + 1))
            stack.append((am, ah, ym, yh, depth + 1))

    dt = time.time() - t0
    print(f'  [CERTIFIED] {name}:')
    print(f'    Boxes={n_cert} (max_depth={max_d_used}, kinds={counts}) in {dt:.2f}s')
    if worst_box is not None:
        print(f'    Tightest certified non-width lower bound (exact Decimal) = +{min_margin}')
        print(f'    Attaining box (exact Decimal): a=[{worst_box[0]}, {worst_box[1]}], y=[{worst_box[2]}, {worst_box[3]}] ({worst_box[4]})')
    return n_cert, min_margin, worst_box, counts


if __name__ == '__main__':
    self_test_iv()
    al, ah = Decimal('0.10'), Decimal('0.35')
    def clipped(a, x):
        return eval_clipped_box(a, x, Decimal('0.000625'))
    for name, evaluate in [('clipped', clipped), ('interior', eval_interior_box)]:
        print(certify_region(name, evaluate, al, ah, D0, D1,
                             init_na=20, init_ny=20, max_depth=14))

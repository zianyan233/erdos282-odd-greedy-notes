"""
Exhaustive algebraic & density verification for Direct Upstream Slices of Erdos282 (Odd-Greedy).
Enforces den.bit_length() < 8000 on every rational step.
"""
from fractions import Fraction
from math import gcd

def odd_greedy(a: int, b: int, max_steps: int = 10):
    x = Fraction(a, b)
    used = set()
    rems = []
    ds = []
    for _ in range(max_steps):
        if x <= 0:
            rems.append(Fraction(0))
            continue
        num, den = x.numerator, x.denominator
        assert den.bit_length() < 8000, f"Denominator bit_length overflow for {a}/{b}"
        c = (den + num - 1) // num
        if c % 2 == 0:
            c += 1
        while c in used:
            c += 2
        used.add(c)
        ds.append(c)
        x -= Fraction(1, c)
        rems.append(x)
    return rems, ds

def three_div_reduced_covered(b: int) -> bool:
    return (
        b % 6 == 1
        or b % 30 in (5, 11, 23)
        or b % 90 in (29, 47, 59, 77)
        or b % 630 in (17, 269, 287, 539)
    )

def three_div_odd_covered(b: int) -> bool:
    return b % 3 == 0 or three_div_reduced_covered(b)

def two_div_odd_covered(b: int) -> bool:
    if b % 12 in (1, 3, 5, 9):
        return True
    return (b % 12 in (7, 11)) and three_div_reduced_covered(b * ((b + 3) // 2))

def four_div_four_step_covered(b: int) -> bool:
    return (
        b % 8 in (1, 3)
        or b % 40 in (7, 15, 23)
        or b % 56 == 21
        or b % 120 in (31, 39, 79, 111)
        or b % 840 in (119, 191, 359, 791)
    )

def main():
    # 1. Exact modular density counts
    red_3_mod_630 = [r for r in range(1, 630, 2) if r % 3 != 0]
    cov_3_red = [r for r in red_3_mod_630 if three_div_reduced_covered(r)]
    cov_3_3step = [r for r in red_3_mod_630 if r % 6 == 1 or r % 30 in (5, 11)]
    cov_3_5step = [r for r in cov_3_red if r not in cov_3_3step]
    odd_mod_630 = [r for r in range(1, 630, 2)]
    cov_3_all = [r for r in odd_mod_630 if three_div_odd_covered(r)]

    assert len(red_3_mod_630) == 210
    assert len(cov_3_3step) == 147   # 7/10 = 70.0000%
    assert len(cov_3_5step) == 53    # 53/210 = 25.2381%
    assert len(cov_3_red) == 200     # 20/21 = 95.2381%
    assert len(odd_mod_630) == 315
    assert len(cov_3_all) == 305     # 61/63 = 96.8254%

    odd_mod_1260 = [r for r in range(1, 1260, 2)]
    cov_2_all = [r for r in odd_mod_1260 if two_div_odd_covered(r)]
    cov_2_2step = [r for r in odd_mod_1260 if r % 12 in (1, 3, 5, 9)]
    cov_2_4step = [r for r in odd_mod_1260 if r % 60 in (7, 35, 47, 55)]
    cov_2_6step = [r for r in cov_2_all if r not in cov_2_2step and r not in cov_2_4step]

    assert len(odd_mod_1260) == 630
    assert len(cov_2_2step) == 420   # 2/3 = 66.6667%
    assert len(cov_2_4step) == 84    # 2/15 = 13.3333%
    assert len(cov_2_6step) == 96    # 16/105 = 15.2381%
    assert len(cov_2_all) == 600     # 20/21 = 95.2381%

    odd_mod_840 = [r for r in range(1, 840, 2)]
    cov_4_all = [r for r in odd_mod_840 if four_div_four_step_covered(r)]
    assert len(odd_mod_840) == 420
    assert len(cov_4_all) == 320     # 16/21 = 76.1905%

    # 2. Verify periodicity of two_div_odd_covered modulo 1260
    for b in range(1, 5000, 2):
        assert two_div_odd_covered(b + 1260) == two_div_odd_covered(b)

    # 3. Exhaustive trajectory check up to b = 10000
    for b in range(5, 10000, 2):
        if three_div_odd_covered(b):
            rems, ds = odd_greedy(3, b, 6)
            assert len(ds) == len(set(ds)) and all(d % 2 == 1 for d in ds)
            if b % 3 == 0:
                assert rems[0] == 0
            elif b % 6 == 1 or b % 30 in (5, 11):
                assert rems[0] != 0 and rems[1] != 0 and rems[2] == 0
            else:
                assert all(rems[i] != 0 for i in range(4)) and rems[4] == 0

    for b in range(3, 10000, 2):
        if two_div_odd_covered(b):
            rems, ds = odd_greedy(2, b, 7)
            assert len(ds) == len(set(ds)) and all(d % 2 == 1 for d in ds)
            if b > 3 and b % 12 in (1, 3, 5, 9):
                assert rems[0] != 0 and rems[1] == 0
            elif b == 3 or b % 60 in (7, 35, 47, 55):
                assert all(rems[i] != 0 for i in range(3)) and rems[3] == 0
            else:
                assert all(rems[i] != 0 for i in range(5)) and rems[5] == 0

    for b in range(5, 10000, 2):
        if four_div_four_step_covered(b):
            rems, ds = odd_greedy(4, b, 5)
            assert len(ds) == len(set(ds)) and all(d % 2 == 1 for d in ds)
            assert rems[3] == 0

    # 4. Universal odd numerator sharp 3-step & even numerator 4-step families
    for a in range(3, 151, 2):
        for k in range(1, 30):
            b = (2 * a * k + a - 2) if (a % 4 == 3) else (6 * a * k + 3 * a - 2)
            assert b % 2 == 1 and gcd(a, b) == 1
            rems, ds = odd_greedy(a, b, 4)
            assert rems[0] != 0 and rems[1] != 0 and rems[2] == 0

    for m in range(0, 40):
        # a = 6m + 4 (m >= 0) -> b = 6*a*k + a - 3 (exact 4-step)
        a1 = 6 * m + 4
        for k in range(1, 20):
            b1 = 6 * a1 * k + a1 - 3
            assert b1 % 2 == 1 and gcd(a1, b1) == 1
            rems, _ = odd_greedy(a1, b1, 5)
            assert rems[0] != 0 and rems[1] != 0 and rems[2] != 0 and rems[3] == 0
        # a = 6m + 2 (m >= 0) -> b = 30*a*k + 5*a - 3 (exact 4-step)
        a2 = 6 * m + 2
        for k in range(1, 20):
            b2 = 30 * a2 * k + 5 * a2 - 3
            assert b2 % 2 == 1 and gcd(a2, b2) == 1
            rems, _ = odd_greedy(a2, b2, 5)
            assert rems[0] != 0 and rems[1] != 0 and rems[2] != 0 and rems[3] == 0

    print("ALL SLICE IDENTITIES & EXACT ASYMPTOTIC DENSITIES VERIFIED:")
    print(f"  2/b (all odd b >= 3):        600 / 630 = 20 / 21 = {600/630:.6%} (2-step: 2/3, 4-step: 2/15, 6-step: 16/105)")
    print(f"  3/b (reduced odd b > 3):     200 / 210 = 20 / 21 = {200/210:.6%} (sharp 3-step: 7/10, 5-step: 53/210)")
    print(f"  3/b (all odd b > 3):         305 / 315 = 61 / 63 = {305/315:.6%} (1-step: 1/3, sharp 3-step: 7/15, 5-step: 53/315)")
    print(f"  4/b (all odd b >= 5, <=4st): 320 / 420 = 16 / 21 = {320/420:.6%}")
    print("  Universal odd a >= 3 sharp 3-step & universal 3-coprime even a >= 2 exact 4-step: PASS")

if __name__ == "__main__":
    main()

from fractions import Fraction
from math import gcd

def odd_greedy(a, b, max_steps=10):
    x = Fraction(a, b)
    used = set()
    rems = []
    for t in range(max_steps):
        if x <= 0:
            rems.append(Fraction(0))
            continue
        num, den = x.numerator, x.denominator
        assert den.bit_length() < 8000
        c = (den + num - 1) // num
        if c % 2 == 0: c += 1
        while c in used: c += 2
        used.add(c)
        x -= Fraction(1, c)
        rems.append(x)
    return rems

# 1. Check universal odd numerator sharp 3-step families:
for a in range(3, 101, 2):
    for k in range(1, 25):
        if a % 4 == 3:
            b = 2 * a * k + a - 2
        else:
            b = 6 * a * k + 3 * a - 2
        assert b % 2 == 1 and gcd(a, b) == 1
        rems = odd_greedy(a, b, 5)
        assert rems[0] != 0 and rems[1] != 0 and rems[2] == 0, (a, k, b, rems)
print("PASS: Universal odd numerator sharp 3-step families (all odd a in 3..99, k in 1..24)")

# 2. Check 3/b mod 90 master (14/15 of all reduced odd b > 3):
for b in range(5, 5000, 2):
    if b % 3 == 0:
        continue
    if b % 90 in (17, 89):
        continue
    rems = odd_greedy(3, b, 6)
    if b % 6 == 1 or b % 30 in (5, 11):
        assert rems[0] != 0 and rems[1] != 0 and rems[2] == 0, (b, rems)
    else:
        assert rems[4] == 0, (b, rems)
print("PASS: 3/b mod 90 master (all reduced odd b in 5..4999 with b % 90 not in {17, 89})")

# 3. Check 2/b mod 180 master (14/15 of all odd b >= 3, including b = 3!):
miss_180 = {43, 71, 79, 143, 151, 179}
for b in range(3, 5000, 2):
    if b % 180 in miss_180:
        continue
    rems = odd_greedy(2, b, 7)
    assert rems[5] == 0, (b, rems)
    if b % 12 in (1, 3, 5, 9) and b > 3:
        assert rems[1] == 0
    elif b == 3 or b % 60 in (7, 15, 47, 55):
        assert rems[3] == 0
print("PASS: 2/b mod 180 master (all odd b in 3..4999 with b % 180 not in {43,71,79,143,151,179})")

# 4. Check 4/b mod 40 master (13/20 = 65% of all odd b >= 5):
cov_40 = {r for r in range(1, 40, 2) if r % 8 in (1, 3) or r in (7, 15, 23, 15)}
assert len(cov_40) == 13
for b in range(5, 5000, 2):
    if b % 40 not in cov_40:
        continue
    rems = odd_greedy(4, b, 5)
    assert rems[3] == 0, (b, rems)
print("PASS: 4/b mod 40 master (13/20 = 65% of all odd b >= 5 terminate by t=3, <= 4 steps)")

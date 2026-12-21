from fractions import Fraction

def odd_greedy_steps(a, b, max_steps=10):
    x = Fraction(a, b)
    used = set()
    for step in range(1, max_steps + 1):
        num, den = x.numerator, x.denominator
        if den.bit_length() >= 8000:
            return 99
        c = (den + num - 1) // num
        if c % 2 == 0:
            c += 1
        while c in used:
            c += 2
        used.add(c)
        x -= Fraction(1, c)
        if x == 0:
            return step
    return 99

print("=== 2/b across dyadic * prime moduli ===")
for mod in [24, 48, 72, 96, 120, 168, 240, 336, 504, 840]:
    by_s = {}
    for r in range(1, mod, 2):
        vals = set(odd_greedy_steps(2, mod * k + r, 8) for k in range(1, 25))
        if len(vals) == 1 and 99 not in vals:
            s = next(iter(vals))
            by_s.setdefault(s, []).append(r)
    tot_odds = mod // 2
    cov = sum(len(v) for v in by_s.values())
    print(f"2/b mod {mod:4d}: covered={cov}/{tot_odds} ({cov/tot_odds:.5f}) | " +
          ", ".join(f"{s}-step:{len(v)}" for s, v in sorted(by_s.items())))
    if mod in (72, 120, 168, 240, 840):
        for s, v in sorted(by_s.items()):
            if s >= 4:
                suf = "..." if len(v) > 24 else ""
                print(f"   {s}-step classes mod {mod}: {v[:24]}{suf}")

print("\n=== 3/b (gcd(3,b)=1) across dyadic * prime moduli ===")
for mod in [12, 24, 30, 60, 84, 120, 168, 210, 240, 420, 840]:
    by_s = {}
    tot_red = 0
    for r in range(1, mod, 2):
        if r % 3 == 0:
            continue
        tot_red += 1
        vals = set(odd_greedy_steps(3, mod * k + r, 8) for k in range(1, 25))
        if len(vals) == 1 and 99 not in vals:
            s = next(iter(vals))
            by_s.setdefault(s, []).append(r)
    cov = sum(len(v) for v in by_s.values())
    print(f"3/b mod {mod:4d}: covered={cov}/{tot_red} ({cov/tot_red:.5f}) | " +
          ", ".join(f"{s}-step:{len(v)}" for s, v in sorted(by_s.items())))
    if mod in (60, 120, 210, 420, 840):
        for s, v in sorted(by_s.items()):
            if s >= 3:
                suf = "..." if len(v) > 24 else ""
                print(f"   {s}-step classes mod {mod}: {v[:24]}{suf}")

print("\n=== Trace 2/b 6-step classes mod 72, 120, 168, 840 ===")
def trace_example(a, b):
    x = Fraction(a, b)
    used = set()
    steps = []
    while x != 0 and len(steps) < 8:
        num, den = x.numerator, x.denominator
        c = (den + num - 1) // num
        if c % 2 == 0:
            c += 1
        while c in used:
            c += 2
        used.add(c)
        rn = num * c - den
        g = Fraction(rn, den * c)
        steps.append(f"{num}/{den}-1/{c} (r={rn}, gcd={rn//g.numerator if rn else 0}) -> {g.numerator}/{g.denominator}")
        x = g
    return " | ".join(steps)

for b in [11, 19, 23, 31, 59, 83, 91, 103]:
    print(f"2/{b}: {trace_example(2, b)}")
for b in [17, 23, 29, 47, 53, 59]:
    print(f"3/{b}: {trace_example(3, b)}")

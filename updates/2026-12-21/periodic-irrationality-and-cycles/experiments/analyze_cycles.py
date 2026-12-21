"""Fast DP p-adic & dyadic survivor and derivative analysis for cycle 0, 1, 2."""
from math import gcd, lcm, prod

CYCLES = [
    (8, 11, 16, 13, 16, 11, 8, 13),
    (19, 20, 29, 20, 19, 34, 25, 34),
    (16, 19, 32, 29, 26, 23, 34, 29),
]

def v_p(n, p):
    if n == 0:
        return 999
    c = 0
    while n % p == 0:
        n //= p
        c += 1
    return c

def analyze_dyadic(idx, w):
    print(f"\n=== CYCLE {idx}: {w} (lcm={lcm(*w)}, prod={prod(w)}) ===")
    for k in (4, 6, 8, 10, 12, 14, 16):
        mod = 1 << k
        surv = []
        gains = set()
        for x0 in range(1, mod, 2):
            b, h = x0, k
            ok = True
            total_s_minus_q = 0
            for t in range(32):
                a, c = w[t % 8], w[(t + 1) % 8]
                q = v_p(a, 2)
                if (b + c) % (1 << min(q, h)) != 0:
                    ok = False
                    break
                if h <= q:
                    break
                s = v_p(2 * b + c, 2)
                s_eff = min(s, h)
                if t < 8:
                    total_s_minus_q += (s_eff - q)
                h = h + s_eff - q
                b = (b * ((b + c) >> q) * pow(a >> q, -1, 1 << h)) % (1 << h)
                if b % 2 == 0:
                    ok = False
                    break
            if ok:
                surv.append(x0)
                if h > 0:
                    gains.add(total_s_minus_q)
        print(f"  2^{k}: {len(surv)} survivors, 1-turn precision delta (s-q) set={sorted(gains)}, sample={surv[:8]}")

def walk_dp(w, p, max_pow=2, steps=16):
    print(f"  Odd prime p={p}: v_p(prod)={v_p(prod(w), p)}")
    for phase in range(8):
        for e in range(1, max_pow + 1):
            cur_e = 1
            cur_mod = p
            good = {y for y in range(1, p)}
            for step in range(steps - 1, -1, -1):
                a = w[(phase + step) % 8]
                c = w[(phase + step + 1) % 8]
                q = v_p(a, p)
                in_e = cur_e + q
                if step == 0 and in_e < e:
                    in_e = e
                in_mod = p ** in_e
                new_good = set()
                a_unit = a // (p ** q)
                inv_a = pow(a_unit, -1, cur_mod)
                for x in range(1, in_mod):
                    if x % p == 0:
                        continue
                    val = x * (x + c)
                    if val % (p ** q) != 0:
                        continue
                    y = ((val // (p ** q)) * inv_a) % cur_mod
                    if y in good:
                        new_good.add(x)
                cur_e = in_e
                cur_mod = in_mod
                good = new_good
                if cur_e > max_pow + 1:
                    cur_e = max_pow + 1
                    cur_mod = p ** cur_e
                    good = {x % cur_mod for x in good}
            target_mod = p ** e
            surv_e = sorted({x % target_mod for x in good})
            c0 = w[(phase + 1) % 8]
            crit_e = [x for x in surv_e if (2 * x + c0) % p == 0]
            crit_e2 = [x for x in surv_e if (2 * x + c0) % (p * p) == 0] if e >= 2 else []
            print(f"    phase {phase}, mod {p}^{e}={target_mod}: {len(surv_e)} surviving {surv_e[:8]}, crit_p={crit_e}, crit_p2={crit_e2}")
            if not crit_e:
                break

for idx, w in enumerate(CYCLES):
    analyze_dyadic(idx, w)
    primes = sorted({p for p in range(3, 36) if all(p % d for d in range(2, p)) and any(a % p == 0 for a in w)})
    for p in primes:
        walk_dp(w, p, max_pow=3 if p == 23 else 2, steps=16)

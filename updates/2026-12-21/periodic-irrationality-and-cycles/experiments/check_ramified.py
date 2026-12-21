"""Fast exact check of 23-adic, 17-adic, and 2-adic dynamics on cycle 2."""
C2 = (16, 19, 32, 29, 26, 23, 34, 29)

def v_p(n, p):
    if n == 0:
        return 999
    c = 0
    while n % p == 0:
        n //= p
        c += 1
    return c

def turn_c2_p(x0, p, e):
    b = x0
    mod = p ** e
    for k in range(8):
        a, c = C2[k], C2[(k + 1) % 8]
        if a % p == 0:
            if (b + c) % p != 0 or b % p == 0:
                return None
            mod //= p
            b = (b * ((b + c) // p) * pow(a // p, -1, mod)) % mod
        else:
            if b % p == 0:
                return None
            b = (b * (b + c) * pow(a, -1, mod)) % mod
    return b if b % p != 0 else None

print("=== C2 at p=23: forward image of survivors ===")
cur = [x for x in range(1, 23**4) if x % 23 in (1, 3)]
cur_e = 4
for t in range(1, 4):
    nxt = set()
    for x in cur:
        y = turn_c2_p(x, 23, cur_e)
        if y is not None:
            nxt.add(y)
    cur_e -= 1
    cur = sorted(nxt)
    print(f"Turn {t} image mod 23^{cur_e} (out of {23**cur_e}): {len(cur)} reachable classes: {cur[:15]}")

# Now iterate 1-turn map mod 23^30 WITH NO PRECISION LOSS when starting at phase 6 x=19!
print("\n=== C2 at p=23: exact contraction on Z_23 starting at phase 6 ===")
def turn_from_phase6_mod23(x6, e):
    # At phase 6, x6 = 19 + 23*t.
    # Steps: 6 (34), 7 (29), 0 (16), 1 (19 -> crit! x1=7+23*u -> x1*(x1+32) gains TWO digits of 23? Let's check!), 2, 3, 4, 5 (div by 23)
    b = x6
    mod = 23 ** (e + 1)
    for step in range(8):
        idx = (6 + step) % 8
        a, c = C2[idx], C2[(idx + 1) % 8]
        if a == 23:
            assert (b + c) % 23 == 0
            b = (b * ((b + c) // 23)) % (23 ** e)
        else:
            b = (b * (b + c) * pow(a, -1, mod)) % mod
    return b

# Check Lipschitz constant of turn_from_phase6_mod23 on 19 + 23*Z_23!
e = 10
imgs = [turn_from_phase6_mod23(19 + 23 * k, e) for k in range(23)]
print("f(19 + 23*k) mod 23^4 for k=0..22:", [y % (23**4) for y in imgs])
# Iterate from x = 19 to find attracting fixed point mod 23^20!
x = 19
for it in range(1, 22):
    nx = turn_from_phase6_mod23(x, 25)
    print(f"iter {it:2d}: v_23(f(x)-x) = {v_p(nx - x, 23)}, x mod 23^6 = {x % (23**6)}")
    x = nx

print("\n=== C2 at p=17: forward image of survivors ===")
cur = [x for x in range(1, 17**4) if x % 17 != 0]
cur_e = 4
for t in range(1, 4):
    nxt = set()
    for x in cur:
        y = turn_c2_p(x, 17, cur_e)
        if y is not None:
            nxt.add(y)
    cur_e -= 1
    cur = sorted(nxt)
    print(f"Turn {t} image mod 17^{cur_e} (out of {17**cur_e}): {len(cur)} reachable classes; mod 17 = {sorted({z % 17 for z in cur})}")

print("\n=== C2 at p=2: exact dyadic trace on surviving mod 2^16 classes ===")
for k in (10, 12, 14, 16):
    deltas = {}
    surv_mod16 = set()
    for x0 in range(1, 1 << k, 2):
        b, h = x0, k
        ok = True
        d1 = 0
        for step in range(24):
            a, c = C2[step % 8], C2[(step + 1) % 8]
            q = v_p(a, 2)
            if (b + c) % (1 << min(q, h)) != 0:
                ok = False
                break
            if h <= q:
                break
            s = v_p(2 * b + c, 2)
            if s >= h:
                ok = "ambig"
                break
            if step < 8:
                d1 += s - q
            h += s - q
            b = (b * ((b + c) >> q) * pow(a >> q, -1, 1 << h)) % (1 << h)
            if b % 2 == 0:
                ok = False
                break
        if ok is True:
            deltas[d1] = deltas.get(d1, 0) + 1
            surv_mod16.add(x0 % 16)
        elif ok == "ambig":
            deltas["ambig"] = deltas.get("ambig", 0) + 1
    print(f"  mod 2^{k}: 1-turn dyadic delta counts = {deltas}, x0%16={sorted(surv_mod16)}")

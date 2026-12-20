#!/usr/bin/env python3
"""
Global PowerTest & Unconditional Counterexample / Obstruction Investigation
for Erdos Problem #282 (Stein odd-greedy conjecture).
Strict hang-prevention caps: b.bit_length() < 8000, branch list <= 500.
"""
from math import gcd

MAX_BITS = 7999
MAX_STEPS = 80
MAX_BRANCHES = 500

def odd_greedy(a0, b0, max_bits=MAX_BITS, max_steps=MAX_STEPS):
    g = gcd(a0, b0)
    a, b = a0 // g, b0 // g
    used = set()
    nums = [a]
    cands = []
    gs = []
    for step in range(max_steps):
        if a == 0:
            return ("TERM", step, nums, gs, b.bit_length())
        if b.bit_length() >= max_bits:
            return ("BIT_CAP", step, nums, gs, b.bit_length())
        d = (b + a - 1) // a
        if d % 2 == 0:
            d += 1
        while d in used:
            d += 2
        used.add(d)
        cands.append(d)
        na = a * d - b
        nb = b * d
        if na == 0:
            nums.append(0)
            gs.append(nb)
            return ("TERM", step + 1, nums, gs, nb.bit_length())
        g = gcd(na, nb)
        a, b = na // g, nb // g
        nums.append(a)
        gs.append(g)
    return ("STEP_CAP", max_steps, nums, gs, b.bit_length())

print("=== 1. Exhaustive Odd-Denominator Scan (3 <= b <= 301, cap 7999 bits) ===")
term_count = 0
cap_list = []
max_term_steps = (0, None)
parity_checks = 0
mod4_8_checks = 0

for b in range(3, 302, 2):
    for a in range(1, b):
        if gcd(a, b) != 1:
            continue
        st, steps, nums, gs, bits = odd_greedy(a, b)
        # Verify step parity law on all terminating traces
        if st == "TERM":
            term_count += 1
            assert (steps % 2) == (a % 2), f"Step parity violation on {a}/{b}: {steps}"
            parity_checks += 1
            if steps > max_term_steps[0]:
                max_term_steps = (steps, (a, b, bits, nums))
        else:
            cap_list.append((a, b, st, steps, bits, max(nums), nums[:12], nums[-5:]))
        # Reconstruct unreduced word A_i = u_i * prod_{j<i} g_j on non-zero prefix and test mod-4 / mod-8 law
        G = 1
        A = []
        for idx, u in enumerate(nums):
            if u == 0:
                break
            A.append(u * G)
            if idx < len(gs):
                G *= gs[idx]
        for idx in range(len(A) - 1):
            assert (A[idx] + A[idx+1]) % 2 == 1, f"Parity alternation failed at {a}/{b}"
        for idx in range(len(A) - 2):
            if A[idx] % 2 == 1:
                assert (A[idx] + A[idx+2]) % 4 == 0, f"Mod-4 law failed at {a}/{b}"
                if A[idx+1] % 4 == 0:
                    assert (A[idx] + A[idx+2]) % 8 == 0, f"Mod-8 law failed at {a}/{b}"
                else:
                    assert (A[idx] + A[idx+2]) % 4 == 0
                mod4_8_checks += 1

print(f"Terminated within <8000 bits: {term_count}; hit 7999-bit cap: {len(cap_list)}")
print(f"Verified step-parity N == a0 (mod 2) on {parity_checks} traces; mod-4/8 reflection on {mod4_8_checks} triples!")
print(f"Longest terminating <=301 (<8000 bits): {max_term_steps[0]} steps for {max_term_steps[1][0]}/{max_term_steps[1][1]} (final den bits before 0: {max_term_steps[1][2]}), nums={max_term_steps[1][3]}")
print("Sample >7999-bit survivors (first 8):")
for item in cap_list[:8]:
    print(" ", item)

# Specifically test 2/43
print("\n=== 2. Classic Golomb/Stein 2/43 check (<8000 bits) ===")
print("2/43:", odd_greedy(2, 43))

# Backward CRT congruential solver for arbitrary candidate periodic words
def backward_word_crt(word, depth):
    """
    Given unreduced word a_0, ..., a_{depth}, find modulus M and odd residues r mod M (capped at 500)
    such that starting at b_0 == r (mod M) keeps b_i integer and odd for depth steps.
    Uses exact CRT lifting step-by-step from the tail backward.
    """
    # At tail depth, b_{depth} is any odd integer: b == 1 (mod 2)
    M = 2
    roots = [1]
    for i in range(depth - 1, -1, -1):
        ai = word[i]
        ai1 = word[i + 1]
        # Need b_i odd, a_i | (b_i + a_{i+1}), and b_{i+1} = b_i*(b_i + a_{i+1}) // a_i in roots (mod M).
        # Thus b_i*(b_i + a_{i+1}) must be divisible by a_i and (b_i*(b_i + a_{i+1})//a_i) % M in roots.
        # Modulus for b_i is L = lcm(2, a_i * M)
        L = (ai * M) * 2 // gcd(ai * M, 2)
        if L > 2_000_000:
            return (L, len(roots), "MOD_CAP")
        root_set = set(roots)
        new_roots = []
        for b in range(1, L, 2):
            if (b + ai1) % ai == 0:
                b_next = (b * (b + ai1)) // ai
                if (b_next % M) in root_set:
                    new_roots.append(b)
                    if len(new_roots) > MAX_BRANCHES:
                        return (L, len(new_roots), "BRANCH_CAP")
        M = L
        roots = new_roots
        if not roots:
            return (M, 0, f"EMPTY_AT_STEP_{i}_DEPTH_{depth-i}")
    return (M, len(roots), f"SURVIVED_{len(roots)}_ROOTS_Sample_{roots[:5]}")

print("\n=== 3. Backward CRT Periodic Word Obstruction Verification ===")
test_words = [
    ("period-2 (4,3)^inf", [4, 3] * 4),
    ("period-2 (2,3)^inf", [2, 3] * 4),
    ("period-4 bad mod8 (8,3,8,5)^inf [3+5=8 ok!]", [8, 3, 8, 5] * 3),
    ("period-4 bad mod8 (8,3,8,9)^inf [3+9=12!=0 mod 8]", [8, 3, 8, 9] * 3),
    ("period-6 (4,3,4,5,4,7)^inf [p=6 == 2 mod 4]", [4, 3, 4, 5, 4, 7] * 2),
    ("8-cycle (8,11,16,13,16,11,8,13)", [8, 11, 16, 13, 16, 11, 8, 13]),
]
for name, w in test_words:
    print(f"  {name}: {backward_word_crt(w, min(len(w)-1, 6))}")

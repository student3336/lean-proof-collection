from math import gcd
limit = 150000
tested = []
for d in range(5, 100, 2):
    if gcd(3,d) != 1:
        continue
    expected = {3*d}
    for seed in ([6*d] if d%6 == 5 else [d,2*d,6*d]):
        n = seed
        while n < limit:
            expected.add(n)
            n = d*(n+3)
    g = bytearray(limit)
    for n in range(1,limit):
        mask = (1 << g[n-3]) if n >= 3 else 0
        if n % d == 0:
            mask |= 1 << g[n//d]
        g[n] = ((~mask)&(mask+1)).bit_length()-1
    actual = {n for n in range(limit) if g[n] == 2}
    if actual != expected:
        raise ValueError((d, sorted(actual ^ expected)[:10]))
    tested.append(d)
print("cutoff exclusive",limit,"divisors",tested)

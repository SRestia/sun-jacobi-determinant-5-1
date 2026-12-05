"""Sun 2405.03626 Conj. 5.1(ii),(iii), prime case: exact integer check of the block factorisation.
   G = F_p^* = H x {+-1}, H = squares (odd order m). f(t) = chi((t+1)(t+2)).
   A_+[a,b] = f(a/b)+f(-a/b), A_-[a,b] = f(a/b)-f(-a/b)  (a,b in H): integer circulants on H.
   Claims checked:
   p = 3 mod 8:  D_p = kappa(A_+) * kappa(A_-),  kappa = principal (m-1)-minor;
                 kappa(A_+) is a perfect square;  kappa(A_-) = m * y^2.
   p = 7 mod 8:  D_p = det(principal (m-1)-minor of A_+) * kappa(A_-),  kappa(A_-) = m * y^2."""
from math import isqrt
def leg(a, p):
    a %= p
    return 0 if a == 0 else (1 if pow(a, (p - 1) // 2, p) == 1 else -1)
def det(M):
    n = len(M); M = [r[:] for r in M]; sign = 1; prev = 1
    if n == 0: return 1
    for k in range(n - 1):
        if M[k][k] == 0:
            sw = next((i for i in range(k + 1, n) if M[i][k] != 0), None)
            if sw is None: return 0
            M[k], M[sw] = M[sw], M[k]; sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                M[i][j] = (M[i][j] * M[k][k] - M[i][k] * M[k][j]) // prev
        prev = M[k][k]
    return sign * M[-1][-1]
def issq(v): return v >= 0 and isqrt(v) ** 2 == v
ok_all = True
for p in [q for q in range(7, 200) if q % 4 == 3 and all(q % d for d in range(2, int(q ** .5) + 1))]:
    m = (p - 1) // 2
    f = lambda t: leg((t + 1) * (t + 2), p)
    idx = list(range(2, p - 1))
    D = det([[leg(j * j + 3 * j * k + 2 * k * k, p) for k in idx] for j in idx])
    H = sorted({x * x % p for x in range(1, p)})
    inv = lambda b: pow(b, -1, p)
    Ap = [[f(a * inv(b) % p) + f(-a * inv(b) % p) for b in H] for a in H]
    Am = [[f(a * inv(b) % p) - f(-a * inv(b) % p) for b in H] for a in H]
    rowsum = (sum(Ap[0]), sum(Am[0]))
    kp = det([r[1:] for r in Ap[1:]]); km = det([r[1:] for r in Am[1:]])
    if p % 8 == 3:
        ok = (D == kp * km) and issq(kp) and km % m == 0 and issq(km // m) and rowsum == (0, 0)
        print("p=%d (3 mod 8) m=%d rowsums=%s D==k+*k-: %s  k+ square: %s (sqrt=%d)  k-/m square: %s (sqrt=%d)" % (
            p, m, rowsum, D == kp * km, issq(kp), isqrt(abs(kp)), km % m == 0 and issq(km // m), isqrt(abs(km) // m)))
    else:
        ok = (D == kp * km) and km % m == 0 and issq(km // m) and rowsum[1] == 0 and D % m == 0
        print("p=%d (7 mod 8) m=%d rowsums=%s D==minor(A+)*k-: %s  k-/m square: %s  m | D: %s  D=0: %s" % (
            p, m, rowsum, D == kp * km, km % m == 0 and issq(km // m), D % m == 0, D == 0))
    ok_all &= ok
print("ALL OK" if ok_all else "SOME FAILED")

if not ok_all:
    raise SystemExit(1)

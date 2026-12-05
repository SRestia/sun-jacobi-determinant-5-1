# Independent numeric check for the Sun51 audit (written from scratch; no project scripts used).
# {c,d}_n = det[ ((j^2 + c j k + d k^2) / n) ]_{2<=j,k<=n-2}, Jacobi symbol, exact integer Bareiss.
import sys
from math import isqrt

def jacobi(a, n):
    assert n > 0 and n % 2 == 1
    a %= n
    res = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                res = -res
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3:
            res = -res
        a %= n
    return res if n == 1 else 0

def det_bareiss(M):
    M = [row[:] for row in M]
    n = len(M)
    if n == 0:
        return 1
    sign, prev = 1, 1
    for k in range(n - 1):
        if M[k][k] == 0:
            for i in range(k + 1, n):
                if M[i][k] != 0:
                    M[k], M[i] = M[i], M[k]
                    sign = -sign
                    break
            else:
                return 0
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                M[i][j] = (M[i][j] * M[k][k] - M[i][k] * M[k][j]) // prev
        prev = M[k][k]
    return sign * M[n - 1][n - 1]

def sundet(c, d, n, transpose=False):
    idx = range(2, n - 1)  # 2..n-2
    M = [[jacobi(j * j + c * j * k + d * k * k, n) for k in idx] for j in idx]
    if transpose:
        M = [list(r) for r in zip(*M)]
    return det_bareiss(M)

def phi(n):
    r, m, p = n, n, 2
    while p * p <= m:
        if m % p == 0:
            while m % p == 0:
                m //= p
            r -= r // p
        p += 1
    if m > 1:
        r -= r // m
    return r

def is_sq(x):
    return x >= 0 and isqrt(x) ** 2 == x

def isprime(n):
    return n > 1 and phi(n) == n - 1

def main():
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 151
    print("small values:", {n: sundet(3, 2, n) for n in (3, 7, 11, 15, 19, 23)})
    # OEIS A372314: a(n) = {3,2}_{2n+1}; known a(5)=125, a(9)=9126441
    assert sundet(3, 2, 11) == 125 and sundet(3, 2, 19) == 9126441
    # transpose (row/col order) gives the same value
    assert all(sundet(3, 2, n) == sundet(3, 2, n, True) for n in range(3, 60, 2))

    fail_ii, fail_iii, rows = [], [], []
    ctrl1_ii_fail, ctrl7_iii_fail = [], []
    for n in range(3, N + 1, 2):
        D = sundet(3, 2, n)
        h = phi(n) // 2
        div = D % h == 0
        sq = div and is_sq(D // h)
        if n % 4 == 3:
            if not div:
                fail_ii.append(n)
            rows.append((n, isprime(n), D == 0, sq))
        if n % 8 == 3 and not sq:
            fail_iii.append(n)
        if n % 4 == 1 and not div:
            ctrl1_ii_fail.append(n)
        if n % 8 == 7 and not sq:
            ctrl7_iii_fail.append(n)
    print(f"N={N}")
    print("(ii) failures among n%4==3:", fail_ii)
    print("(iii) failures among n%8==3:", fail_iii)
    print("n%4==3 composite with nonzero det:", [r[0] for r in rows if not r[1] and not r[2]])
    print("n%8==3 prime with det==0:", [r[0] for r in rows if r[1] and r[0] % 8 == 3 and r[2]])
    print("control n%4==1: phi/2 does NOT divide det at n =", ctrl1_ii_fail)
    print("control n%8==7: det is NOT phi/2*square at n =", ctrl7_iii_fail)
    print("count n%4==3 checked:", len(rows), " n%8==3:", sum(1 for r in rows if r[0] % 8 == 3))

    if fail_ii or fail_iii or any(not prime and not zero for _, prime, zero, _ in rows):
        raise SystemExit("A determinant check failed.")

if __name__ == "__main__":
    main()

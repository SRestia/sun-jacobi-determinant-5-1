# Checks the integer-matrix identities used by the Lean route (no eigenvalues).
# For random even zero-sum g on Z/m (m odd) and for the actual g_- of Sun's determinant.
from math import isqrt
import random
from fractions import Fraction
def det(M):
    n=len(M); A=[[Fraction(x) for x in r] for r in M]; d=Fraction(1)
    for c in range(n):
        p=next((r for r in range(c,n) if A[r][c]!=0),None)
        if p is None: return 0
        if p!=c: A[c],A[p]=A[p],A[c]; d=-d
        d*=A[c][c]
        for r in range(c+1,n):
            f=A[r][c]/A[c][c]
            if f:
                for k in range(c,n): A[r][k]-=f*A[c][k]
    assert d.denominator==1; return int(d)
def minor(c,m): return det([[c[(i-j)%m] for j in range(1,m)] for i in range(1,m)])
def check_even(g,m):
    h=(m-1)//2
    X=lambda s:[[g[(i-j)%m]+s*g[(i+j)%m] for j in range(1,h+1)] for i in range(1,h+1)]
    dP,dM=det(X(1)),det(X(-1))
    assert minor(g,m)==dP*dM, 'block'
    assert dM==m*dP, 'intertwiner'
    return dP
random.seed(1)
for m in (3,5,7,9,11,13,15,21):
    h=(m-1)//2
    for _ in range(30):
        g=[0]*m
        for k in range(1,h+1): g[k]=g[m-k]=random.randint(-4,4)
        g[0]=-2*sum(g[1:h+1])
        check_even(g,m)
        # shift invariance of the minor for arbitrary zero-sum c
        c=[random.randint(-4,4) for _ in range(m)]; c[0]-=sum(c)
        t=random.randrange(m)
        assert minor(c,m)==minor([c[(t+k)%m] for k in range(m)],m), 'shift'
        # odd g: minor is a square
        o=[0]*m
        for k in range(1,h+1): o[k]=random.randint(-4,4); o[m-k]=-o[k]
        d=minor(o,m); r=isqrt(abs(d)); assert d>=0 and r*r==d, 'skew'
print('random tests OK')
def leg(a,p):
    a%=p
    return 0 if a==0 else (1 if pow(a,(p-1)//2,p)==1 else -1)
for p in [q for q in range(7,120) if all(q%d for d in range(2,q)) and q%4==3]:
    m=(p-1)//2
    r=next(r for r in range(2,p) if len({pow(r,k,p) for k in range(p-1)})==p-1)
    ga=r*r%p
    f=lambda t: leg((t+1)*(t+2),p)
    fp=[f(pow(ga,k,p))+f(-pow(ga,k,p)) for k in range(m)]
    fm=[f(pow(ga,k,p))-f(-pow(ga,k,p)) for k in range(m)]
    full=det([[leg((j+k)*(j+2*k),p) for k in range(2,p-1)] for j in range(2,p-1)])
    assert full==minor(fp,m)*minor(fm,m), 'reduction'
    # t with gamma^(2t) = 2*eps
    eps=leg(2,p); t=next(t for t in range(m) if pow(ga,2*t,p)==(2*eps)%p)
    assert all(fm[(t-k)%m]==fm[(t+k)%m] for k in range(m)) and sum(fm)==0
    if p%8==3: assert all(fp[(t-k)%m]==-fp[(t+k)%m] for k in range(m))
    y=check_even([fm[(t+k)%m] for k in range(m)],m)
    assert minor(fm,m)==m*y*y
print('Sun determinant interface OK for p<120')

# Intertwiner identity  M * D = D * (I + 2J) * P  with D[k][j] = [k==j+1] - [k==j-1] - [k==h][j==h]  (1-based, h x h)
def mul(A,B): return [[sum(A[i][k]*B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
for m in (3,5,7,9,11,13,15,21):
    h=(m-1)//2
    for _ in range(20):
        g=[0]*m
        for k in range(1,h+1): g[k]=g[m-k]=random.randint(-4,4)
        g[0]=-2*sum(g[1:h+1])
        P=[[g[(i-j)%m]+g[(i+j)%m] for j in range(1,h+1)] for i in range(1,h+1)]
        M=[[g[(i-j)%m]-g[(i+j)%m] for j in range(1,h+1)] for i in range(1,h+1)]
        D=[[(1 if k==j+1 else 0)-(1 if k==j-1 else 0)-(1 if k==h and j==h else 0) for j in range(1,h+1)] for k in range(1,h+1)]
        IJ=[[(1 if i==j else 0)+2 for j in range(h)] for i in range(h)]
        assert mul(M,D)==mul(mul(D,IJ),P), 'M D = D (I+2J) P'
        assert abs(det(D))==1 and det(IJ)==m
print('intertwiner identity OK')

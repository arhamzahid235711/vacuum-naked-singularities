"""GC-008. Exact log-frequency test of the mixed electric and magnetic quadrupole.

Only the coefficient of the unit torsion datum is needed for the proof.
The remaining entries independently test its high-frequency asymptotic.
"""
from fractions import Fraction as F
from math import comb
from functools import reduce
N=8

def at(P,i): return P[i] if 0<=i<len(P) else F()
def poly(*vals): return list(map(F,vals))+[F()]*(N+1-len(vals))
def scale(a,P): return [a*p for p in P]
def add(*Ps): return [sum(terms,F()) for terms in zip(*Ps)]
def prod(P,Q): return [sum((P[k]*Q[i-k] for k in range(i+1)),F()) for i in range(N+1)]
def mul(*Ps): return reduce(prod,Ps)
def deriv(P): return [i*x for i,x in enumerate(P) if i>0]+[F()]
def coeff(P,i): return at(P,i)

r=poly(1,1)
r2=prod(r,r)
r4=prod(r2,r2)
ir=poly(*[(-1)**i for i in range(N+1)])
ir2=prod(ir,ir)
D=add(poly(1),scale(-1,ir))
def first(a,electric):
    a=F(a)
    t1=F(48)/(a+1) if electric else F(0)
    t=scale(t1,D)
    k=poly(1)
    b=poly(0,-4)
    for i in range(1,N+1):
        if i>=2:
            b[i]=(2*prod(ir2,b)[i-2]+(i-1)*(4*k[i-1]+t[i-1]))/(i*(i-1))
        k[i]=(i*b[i]-((2*i-1)*a+i*(i-1))*k[i-1]-(i-1)*a*at(k,i-2))/(i*(a+i))
    if electric:
        # r^2 f_r = 6 b + (r^2-1)t1_nu + t1 D
        df=prod(ir2,add(scale(6,b),scale(a*t1/2,poly(0,2,1)),t))
        f=poly()
        for i in range(1,N+1):
            f[i]=df[i-1]/i
        return t,k,b,f
    return k,prod(ir2,b)

def sources(a0,c0):
    a,c = F(a0),F(c0)
    assert a+c==-8
    t,k,b,f=first(a,True)
    h,j=first(c,False)
    G=add(scale(F(2,7),t),scale(-F(12,7),k))
    J=add(scale(-F(2,7),t),scale(-F(36,7),k))
    dH=deriv(h)
    dJ=deriv(j)
    Q=add(mul(r4,G,dJ),scale(-F(12,7),mul(r2,b,dH)))
    r2S=mul(r2,J,dH)
    r2T=mul(r2,add(prod(J,add(scale(c/2,h),scale(-1,j),prod(D,dH))),
                      scale(F(2,7),prod(f,dH)),scale(F(3,7),prod(b,dJ))))
    return Q,r2S,r2T

def solve(Q,r2S,r2T,X0=F(18,7),P0=F(0),verbose=False):
    X=poly(X0)
    P=poly(0,P0-Q[0])
    for i in range(1,N+1):
        if i>=2:
            P[i]=(-sum(comb(4,m)*(i-m)*at(P,i-m) for m in range(1,5))-Q[i-1]
                +F(4,i-1)*(prod(r2,deriv(X))[i-2]+r2S[i-2]))/i
        L=(-(8*(2*i-1)-i*(i-1))*X[i-1]-8*(i-1)*at(X,i-2)
           -i*prod(r2,P)[i]-4*r2S[i-1]+i*r2T[i])
        if i<8: X[i]=-L/(i*(i-8))
        if verbose: print('i=',i,' X_i',X[i], 'P_i',P[i],'L_i',L)
    return L

def sym(a):
    a=F(a)
    c=-8-a
    A=solve(*sources(a,c),P0=-F(18,7)*(c+4))
    B=solve(*sources(c,a),P0=-F(18,7)*(a+4))
    return (A+B)/2,A,B

if __name__=="__main__":
    print('linear horizon correction compatibility')
    assert solve(poly(),poly(),poly(),X0=F(1),P0=F(-4),verbose=True)==0
    print('unit torsion sensitivity')
    assert solve(poly(),poly(),poly(),X0=F(0),P0=F(1),verbose=True)==F(88744,9)
    print('exact finite-rate log-symbol with torsion history')
    assert solve(*sources(1,-9),P0=F(90,7),verbose=True)==-F(8455485,392)
    print('a, sym, EM, ME, EM/(a+4)')
    for a in [F(1),F(2),F(10),F(100),F(100000)]:
        print(a,*sym(a),float(sym(a)[1]/(a+4)))
    print('asymptotic value',float(F(177488,7)))

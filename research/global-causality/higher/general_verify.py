"""GC-009 exact checks of residual coefficient by two independent recurrences."""
from fractions import Fraction as F
from math import comb

def at(P,i): return P[i] if 0<=i<len(P) else F()
def direct(n,X0,P1):
    l=n-2
    m=n*l//3
    X=[F(X0)]+[F()]*m
    P=[F(),F(P1)]+[F()]*(m-1)
    for i in range(1,m+1):
        if i>=2:
            P[i]=(-sum(comb(4,j)*(i-j)*at(P,i-j) for j in range(1,5))
                  +F(l,i-1)*((i-1)*X[i-1]+2*(i-2)*at(X,i-2)+(i-3)*at(X,i-3)))/i
        L=(i*(i-1)-m*(2*i-1))*X[i-1]-m*(i-1)*at(X,i-2)-i*(P[i]+2*P[i-1]+at(P,i-2))
        if i<m: X[i]=L/(i*(m-i))
    return L

def b(n,i,k):
    d=i-k
    return F((-1)**d*(k*(k-1)+k*(3*(d+2)+4*(d+1))+(n-6)*(d+1)+15*comb(d+2,2)),i+1)
def teuk(n,X0,P1):
    m=n*(n-2)//3
    X1=F(P1+m*X0,1-m)
    t=[((n+m)*X1+m*X0)/(2*(m-2))]
    for i in range(m-2):
        S=sum(b(n,i,k)*tk for k,tk in enumerate(t))
        if i<m-3: t.append(S/(i+3-m))
    return F(2,m-1)*S

if __name__=='__main__':
    for ell in range(2,6):
        n=ell*(ell+1)
        m=n*(n-2)//3
        C=direct(n,0,1)
        assert C>0
        assert direct(n,1,2-n)==0
        assert teuk(n,1,2-n)==0
        assert C==teuk(n,0,1)
        print(ell,n,m,str(C) if ell<4 else (len(str(C.numerator)),len(str(C.denominator))))


"""Referee 3. Independent convolution kernel check for HZ and TJ.
Given the homogeneous operators at r=1, solve the retarded Volterra
kernels as polynomials of s and the original impulse time t.
"""
from sympy import Rational as R, symbols, diff, series, Poly, expand, factor, integrate, simplify
n,x,s,t,u=symbols('n x s t u')
def c(i,j):
    F=x/(1+x)*diff(x**j,x,2)+(3-4*x)/(1+x)**2*diff(x**j,x)+((6-n)/(1+x)**2-15/(1+x)**3)*x**j
    return series(F,x,0,i+1).removeO().expand().coeff(x,i)
C={}
for i in range(6):
    assert c(i,i+1)==(i+1)*(i+3)
    for j in range(i+1):
        z=C[i,j]=-c(i,j)/(i+1)
        assert ((-1)**(i-j)*z).subs(n,6)>0
        assert diff(((-1)**(i-j)*z),n)>=0
    assert simplify(C[i,i]-(n+i*i+9*i+9)/(i+1))==0
assert factor((n-3)*(n+1)-2*n*(n-2))==-n*(n-2)-3 or expand((n-3)*(n+1)-2*n*(n-2)+n*(n-2)+3)==0
for electric in (0,1):
    # delta A' = -(D delta B) +3h. For a unit impulse k at t,
    # h=(n-3)/2 + (s/2)delta_t, B loses the delta_t part.
    Bend=-(n-2)*(n-3)/2+electric*n*(n-2)
    K0=(-Bend+3*(n-3)/2)*(s-t)+R(3,2)*t
    M=((1-2*electric)*n*(n-2)-6)/2
    assert expand(K0.subs(s,2)-(3+M*(2-t)))==0
    K=[K0]
    print("E" if electric else "F")
    print("j, factored coefficient of (degree j+1)-moment, value at n=6")
    for i in range(6):
        j=i+1
        # Direct retarded integration of each lower kernel
        D=sum(C[i,k]*u**(i-k)*K[k].subs(s,u) for k in range(i+1))
        K.append(expand(integrate(expand(D),(u,t,s))))
        z=Poly(K[j].subs(s,2),t)
        assert z.degree()==j+1
        lead=z.LC()
        print(j,factor(lead),lead.subs(n,6))
        assert Poly(lead,n).degree()==j+2
        # Strict sign on [6,infty) except magnetic j=6,n=6
        y=symbols('y')
        test=Poly((-1)**(j-1+electric)*lead.subs(n,y+6),y)
        assert all(cc>=0 for cc in test.all_coeffs())
        assert (test.TC()>0)==(not(electric==0 and j==6))
print("All retarded kernels and first failed multiplier verified.")


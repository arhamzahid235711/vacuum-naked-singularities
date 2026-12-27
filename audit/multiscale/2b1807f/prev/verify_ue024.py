"""Exact polynomial sign checks for B5995, B6011–15 and B6075.
Independent internal checks only. The differential and compactness arguments
are outside the scope of this script.
"""
import sympy as sp
from itertools import product
from functools import lru_cache
def stf(prefix):
    a,b,c,d,e=sp.symbols(f'{prefix}0:5')
    return sp.Matrix([[a,c,d],[c,b,e],[d,e,-a-b]])
E,B = stf('E'),stf('B')
eps=sp.LeviCivita
@lru_cache(maxsize=None)
def R(i,j,k,l):
    if i==j or k==l:return sp.Integer(0)
    if i==0:return -R(j,0,k,l)
    if k==0:return -R(i,j,l,0)
    if j==l==0:return E[i-1,k-1]
    if j==0:return R(k,l,i,j)
    if l==0:return sum(eps(i,j,m)*B[m-1,k-1] for m in range(1,4))
    return -sum(eps(i,j,m)*eps(k,l,n)*E[m-1,n-1] for m,n in product(range(1,4),repeat=2))
s=[-1,1,1,1]
for i,j in product(range(4),repeat=2):
    assert sp.expand(sum(s[k]*R(i,k,j,k) for k in range(4)))==0
for i,j in product(range(1,4),repeat=2):
    assert sum(eps(i,k,l)*R(k,l,j,0) for k,l in product(range(1,4),repeat=2))==2*B[i-1,j-1]
t,u=sp.symbols('t u')
# Angular rotation to the xz-plane is allowed here as E,B are arbitrary STF.
om=sp.Matrix([t,0,u]); e=sp.Matrix([0,0,1]); J=e.cross(om); p=u*om-e
m=[0,*p]; n=[0,*J]; L=[1,*om]
args=list(product(range(4),repeat=4))
q=sum(R(i,j,k,l)*m[i]*L[j]*n[k]*L[l] for i,j,k,l in args)
rhs=-2*e.dot(E*J)+2*u*om.dot(E*J)+2*B[2,2]-4*u*e.dot(B*om)+(1+u**2)*om.dot(B*om)
assert sp.rem(sp.expand(q-rhs),t*t+u*u-1,t)==0
rr=sum(s[i]*s[j]*s[k]*s[l]*R(i,j,k,l)**2 for i,j,k,l in args)
assert sp.expand(rr-8*((E*E).trace()-(B*B).trace()))==0
def star(i,j,k,l):
    return sum(eps(i,j,a,b)*s[a]*s[b]*R(a,b,k,l) for a,b in product(range(4),repeat=2))/2
rs=sum(s[i]*s[j]*s[k]*s[l]*R(i,j,k,l)*star(i,j,k,l) for i,j,k,l in args)
v=16*(E*B).trace()
assert sp.expand(rs-v)==0 or sp.expand(rs+v)==0
print('Ricci, magnetic reconstruction, moment integrand, R.R, R.*R checked in exact arithmetic.')
print('epsilon_0123=+1 gives R.*R =', '+' if sp.expand(rs-v)==0 else '-', '16 E:B')


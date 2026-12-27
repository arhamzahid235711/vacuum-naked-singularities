#!/usr/bin/env python3
"""Independent exact vacuum checks from Gaussian-null metric Taylor coefficients.
No short-pulse, background linearization or harmonic ansatz. At a single point,
take geodesic normal angular coordinates for the cut, and G=I there. Keep
all angular second derivatives of G, all X, N, z and A values and the
angular jets needed below as independent symbols. Use the coordinate Riemann
tensor and its derivatives rather than null structure or Bianchi equations.
"""
import itertools as it
from collections import defaultdict
from sympy import symbols, Integer, Matrix, eye, zeros, Rational as Q, expand, simplify, trace
s,w=0,1
S=range(2)
D=range(4)
sympairs=[(0,0),(0,1),(1,1)]
half=Q(1,2)
zero=Integer(0)
def sym(name,a,b,*args):
    return symbols(name+''.join(map(str,sorted((a,b))))+'_'+''.join(map(str,sorted(args))))
def valm(name):return Matrix(2,2,lambda i,j:sym(name,i,j))
def key(i,j,*args):return (tuple(sorted((i,j))),tuple(sorted(args)))
def dg(i,j,*args):return storage.get(key(i,j,*args),zero)
def put(i,j,val,*args):storage[key(i,j,*args)]=val
storage={}
def putcut(M,*args):
    for i,j in sympairs: put(i+2,j+2,M[i,j],*args)
def putshift(V,*args):
    for i in S: put(s,i+2,V[i],*args)
def inner(A,B):return trace(A*B)
X,N=valm('X'),valm('N')
z=Matrix(symbols('z0:2'))
a,b=symbols('a b')
A=Matrix([[a,b],[b,-a]])
I=eye(2)
epsilon=Matrix([[0,1],[-1,0]])
T,theta=trace(N),trace(X)
W,Y=N-half*T*I,X-half*theta*I
gxx=lambda a,b,i,j:sym('g',a,b,i,j)
nx=lambda a,b,*args:sym('n',a,b,*args)
xx=lambda a,b,i:sym('xx',a,b,i)
zx=lambda a,i:symbols('dz'+str(a)+str(i))
for i,j in sympairs:
    for a0,b0 in sympairs:
        put(i+2,j+2,gxx(i,j,a0,b0),a0+2,b0+2)
        put(i+2,j+2,2*nx(i,j,a0,b0),w,a0+2,b0+2)
    for a0 in S:
        put(i+2,j+2,2*nx(i,j,a0),w,a0+2)
        put(i+2,j+2,2*xx(i,j,a0),s,a0+2)
for i,a0 in it.product(S,repeat=2):
    put(s,i+2,4*zx(i,a0),w,a0+2)
putcut(2*X,s);putcut(2*N,w);putcut(2*(N*N-A),w,w)
putcut(inner(X,X)*I,s,s) # Ric_ss=0 with irrelevant zero extreme outgoing part
putshift(4*z,w)
zprime=Matrix([sum(xx(a0,a0,i)-xx(a0,i,a0) for a0 in S)-theta*z[i] for i in S])
putshift(4*zprime,s,w)
K=gxx(0,1,0,1)-(gxx(0,0,1,1)+gxx(1,1,0,0))*half
dz=Matrix(2,2,lambda i,j:zx(j,i))
Np=half*theta*W+inner(Y,W)*I+half*T*Y+dz+dz.T+2*z*z.T-K*I
putcut(2*Np,s,w)
rho=-K-theta*T/4+inner(Y,W)*half
sigma=zx(0,1)-zx(1,0)+half*sum(epsilon[i,j]*Y[i,k]*W[j,k] for i,j,k in it.product(S,repeat=3))
def gamma_x(p,i,j,r):
    return half*(gxx(i,p,j,r)+gxx(j,p,i,r)-gxx(i,j,p,r))
def tx(r):return sum(nx(a,a,r) for a in S)
def txx(i,r):return sum(nx(a,a,i,r) for a in S)-sum(gxx(a,b,i,r)*N[a,b] for a,b in it.product(S,repeat=2))
B=Matrix([sum(nx(a,i,a) for a in S)-tx(i) for i in S])+N*z-T*z
def Bx(i,r):
    return (sum(nx(a,i,a,r) for a in S)
            -sum(gamma_x(p,a,a,r)*N[p,i]+gamma_x(p,a,i,r)*N[a,p] for p,a in it.product(S,repeat=2))
            -txx(i,r)
            +sum(nx(a,i,r)*z[a]+N[a,i]*zx(a,r) for a in S)
            -tx(r)*z[i]-T*zx(i,r))
dB=Matrix(2,2,lambda i,j:Bx(j,i))
DB=dB+dB.T-trace(dB)*I
zhatB=z*B.T+B*z.T-z.dot(B)*I
Ap=half*theta*A-DB-5*zhatB-3*rho*W+3*sigma*epsilon*W+inner(X,A)*I
putcut(2*(Np*N+N*Np-2*N*X*N-Ap),s,w,w)
# Metric inverse and derivative at the point.
inv=Matrix([[0,-half,0,0],[-half,0,0,0],[0,0,1,0],[0,0,0,1]])
def invd(r):
    return -inv*Matrix(4,4,lambda a,b:dg(a,b,r))*inv
def entries(M):
    return [(a,b,M[a,b]) for a,b in it.product(D,repeat=2) if M[a,b]!=0]
V=entries(inv)
Vr=[entries(invd(r)) for r in D]
def gm(a,i,j,*args):
    return half*(dg(a,j,i,*args)+dg(a,i,j,*args)-dg(i,j,a,*args))
def R(i,j,k,l,r=None):
    args=() if r is None else (r,)
    ans=half*(dg(i,l,j,k,*args)+dg(j,k,i,l,*args)-dg(j,l,i,k,*args)-dg(i,k,j,l,*args))
    def prod(a,b,p,q):
        return gm(a,i,l,*p)*gm(b,j,k,*q)-gm(a,i,k,*p)*gm(b,j,l,*q)
    if r is None:
        return ans+sum(h*prod(a,b,(),()) for a,b,h in V)
    return (ans+sum(h*prod(a,b,(),()) for a,b,h in Vr[r])
            +sum(h*(prod(a,b,args,())+prod(a,b,(),args)) for a,b,h in V))
def ric(i,j,r=None):
    return expand(sum(h*R(a,i,b,j,r) for a,b,h in V)
            + (0 if r is None else sum(h*R(a,i,b,j) for a,b,h in Vr[r])))
def expect(label,v):
    z=expand(v)
    if z!=0:raise AssertionError((label,z))
    print('PASS',label)
for i in S:
    for j in S:
        expect(f'extreme {i}{j}',R(i+2,w,j+2,w)-A[i,j])
    expect(f'Ric_s{i+2}',ric(s,i+2))
expect('Ric_ss',ric(s,s));expect('Ric_ww',ric(w,w))
for i,j in sympairs:
    expect(f'Ric_{i+2}{j+2}',ric(i+2,j+2))
# Eliminate B_ww and its first angular jet as well as F_ww in the Ric_w* equations.
for i in S:
    put(s,i+2,4*ric(w,i+2),w,w)
    expect(f'Ric_w{i+2}',ric(w,i+2))
for i,j in it.product(S,repeat=2):
    put(s,i+2,4*ric(w,i+2,j+2),w,w,j+2)
    expect(f'd{j+2} Ric_w{i+2}',ric(w,i+2,j+2))
put(s,s,4*ric(w,s),w,w)
expect('Ric_ws',ric(w,s))
for i,j in sympairs:
    expect(f'dw Ric_{i+2}{j+2} [nonlinear A transport]',ric(i+2,j+2,w))
print('All nonlinear jet identities verified over the rationals.')


# Independent coefficient recovery in the six-tensor ansatz, including the trace.
from sympy import Poly, linsolve
cc=symbols('c1:7')
Atrial=sum((c*M for c,M in zip(cc,[theta*A, DB, zhatB, rho*W, sigma*epsilon*W,inner(X,A)*I])),zeros(2,2))
putcut(2*(Np*N+N*Np-2*N*X*N-Atrial),s,w,w)
constraints=[]
for i,j in sympairs:
    polynomial=ric(i+2,j+2,w)
    vars=sorted(polynomial.free_symbols-set(cc),key=str)
    constraints.extend(Poly(polynomial,*vars).coeffs())
solution=linsolve(constraints,*cc)
assert solution=={(half,-1,-5,-3,3,1)},solution
print("Unique recovered coefficients of theta*A, D(B), z-hat-B, rho*W, sigma*star(W), <X,A>*g", solution)


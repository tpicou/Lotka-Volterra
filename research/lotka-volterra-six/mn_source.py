"""Joint m,n source endpoint increments, with k=0; algebraic recipes only."""
NAMES=('c','delta','g','f','B','u','q','nu','omega','l0','n')
def components(xs):
 c,delta,g,f,B,u,q,nu,omega,l0,n=xs
 A=1+B*u;L=1+q;M=A+q;J=M+A*nu;T=A*(M+L*omega);Dt=B*J;Dnum=(c+n+delta)*Dt+T;D=B*Dt*c
 Z=B*T+n*B*Dt+Dnum*(A+omega);h0=Z+g*D+f*T*B*c;ell=1+l0;C=c+n*ell;H0=D+ell*h0
 GD=A*M+B*J;GB=D+ell*Z
 P0r=(c+n)*f*M*A*B*D+(c+n)*g*B*Dt*D+(M*B+Dnum)*A*(D+h0)
 P1r=(c+n)*B*Dt+A*(1+omega)*(M*B+Dnum)
 GC0=A*H0*(Dt+Dnum)+C*(f*A+g*B)*D*Dt
 GC1r=A*ell*(1+omega)*(Dt+Dnum)+C*B*Dt
 I0=Dnum*(A*u*q-J)-A*Dt*L
 ID0=I0*H0-C*(f-g)*A*Dt*L*D
 ID1r=I0*ell*(1+omega)-C*(A*u+J)*B*Dt
 UE0=l0*(f*Dnum*A-g*B*Dt)*D
 return locals()
def increment(z,degree):
 A,B,c,D,Dt,J,GD,GB,l0,omega,nu=[z[k] for k in ('A','B','c','D','Dt','J','GD','GB','l0','omega','nu')]
 if degree==1:return GD*GB*(z['P0r']*z['GC1r']+z['P1r']*z['GC0'])-omega*nu*A*A*B*B*c*(z['UE0']*z['ID1r']-l0*B*Dt*z['ID0'])
 if degree==2:return GD*GB*z['P1r']*z['GC1r']+l0*omega*nu*A*A*B*B*D*z['ID1r']
 raise ValueError('degree')

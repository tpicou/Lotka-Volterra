"""Reduced polynomial increments for the negative common-input extension.

No case dispatch: this module exports algebraic formulas only. Verification is
performed by source_transfer_replay.py after independently derived SymPy hashes.
"""
NAMES=('c','delta','g','f','B','u','q','nu','omega','l0','kappa')
def components(xs,regime):
 if regime not in ('low','high'):raise ValueError('regime')
 c,delta,g,f,B,u,q,nu,omega,l0,kappa=xs
 A=1+B*u;L=1+q;M=A+q;J=M+A*nu;T=A*(M+L*omega);Dt=B*J;Dnum=(c+delta)*Dt+T;D=B*Dt*c
 Z=B*T+Dnum*(A+omega);h0=Z+g*D+f*T*B*c;h1=(1+omega)*Dt*c
 if regime=='low':E=1+kappa;ln=E*l0+1;Q=A*kappa
 else:E=1;ln=l0;Q=A*(1+kappa)
 H0=D*E+h0*ln
 P0r=c*f*M*A*B*D+c*g*B*Dt*D+(M*B+Dnum)*A*(D+h0)
 P1r=D+A*(1+omega)*(M*B+Dnum)
 GD=A*M+B*J;GB=D*E+ln*Z+Q*(1+omega)*B*J*c
 GC0=A*H0*(Dt+Dnum)+c*f*D*Dt*A*E+c*g*B*D*Dt*E+c*h0*Q*Dt
 GC1r=A*(1+omega)*ln*(Dt+Dnum)+D*E+c*(1+omega)*Q*Dt
 I0=Dnum*(A*u*q-J)-A*Dt*L
 ID0=I0*H0-c*(f-g)*A*Dt*L*D*E-c*h0*Q*(A*u+J)*Dt
 ID1r=I0*(1+omega)*ln-(A*u+J)*D*E-c*(1+omega)*Q*(A*u+J)*Dt
 U0r=(ln-E)*(f*Dnum*A-g*B*Dt)*B*c+Q*((f*c+1)*D+h0)
 U1r=-B*(ln-E)+Q*(1+omega)
 UAn=A*(ln-E)+Q;GAnr=M*B+Dnum-c*Dt
 return dict(A=A,L=L,M=M,J=J,T=T,Dt=Dt,Dnum=Dnum,D=D,Z=Z,h0=h0,h1=h1,E=E,ln=ln,Q=Q,P0r=P0r,P1r=P1r,GD=GD,GB=GB,GC0=GC0,GC1r=GC1r,ID0=ID0,ID1r=ID1r,U0r=U0r,U1r=U1r,UAn=UAn,GAnr=GAnr,omega=omega,nu=nu,B=B)
def increment(z,degree):
 A,D,B,GD,GB,omega,nu=[z[k] for k in ('A','D','B','GD','GB','omega','nu')]
 if degree==2:return GD*GB*z['P1r']*z['GC1r']-omega*nu*A*A*B*D*z['U1r']*z['ID1r']
 if degree==1:return GD*GB*(z['P0r']*z['GC1r']+z['P1r']*z['GC0'])-omega*nu*A*A*B*D*(z['U0r']*z['ID1r']+z['U1r']*z['ID0'])
 if degree==0:return z['GAnr']*GD*GB*z['GC1r']-z['UAn']*omega*nu*A*B*D*z['ID1r']
 raise ValueError('degree')



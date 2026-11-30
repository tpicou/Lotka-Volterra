// Necessary sign conditions on partial invasion cycles, using expansions at every visited support.
// Bit 6*j+i in a signed support mask denotes the input from species j to species i.
using System;

public sealed class AnchoredItineraries
{
    struct Bits
    {
        ulong a, b, c, d, e, f;
        public void Add(int species, int support)
        {
            ulong bit = 1UL << support;
            switch (species) {
            case 0: a |= bit; break; case 1: b |= bit; break; case 2: c |= bit; break;
            case 3: d |= bit; break; case 4: e |= bit; break; case 5: f |= bit; break;
            }
        }
        public static Bits operator |(Bits x, Bits y)
        {
            return new Bits {a=x.a|y.a, b=x.b|y.b, c=x.c|y.c, d=x.d|y.d, e=x.e|y.e, f=x.f|y.f};
        }
        public static Bits operator &(Bits x, Bits y)
        {
            return new Bits {a=x.a&y.a, b=x.b&y.b, c=x.c&y.c, d=x.d&y.d, e=x.e&y.e, f=x.f&y.f};
        }
        public static Bits operator ~(Bits x)
        {
            return new Bits {a=~x.a, b=~x.b, c=~x.c, d=~x.d, e=~x.e, f=~x.f};
        }
        public bool Meets(Bits y)
        {
            return ((a&y.a)|(b&y.b)|(c&y.c)|(d&y.d)|(e&y.e)|(f&y.f)) != 0;
        }
        public bool Contains(Bits other) { return !other.Meets(~this); }
        public bool Single()
        {
            int words=(a!=0?1:0)+(b!=0?1:0)+(c!=0?1:0)+(d!=0?1:0)+(e!=0?1:0)+(f!=0?1:0);
            ulong w=a|b|c|d|e|f;
            return words==1 && (w&(w-1))==0;
        }
        public ulong Word(int i)
        {
            switch (i) { case 0: return a; case 1: return b; case 2: return c;
            case 3: return d; case 4: return e; default: return f; }
        }
    }

    readonly int n, full, size, limit;
    readonly int[] spread = new int[64];
    readonly int[,] positivePaths = new int[64,6], negativePaths = new int[64,6];
    readonly Bits[] disallowPositive = new Bits[24], disallowNonpositive = new Bits[24], strict = new Bits[24];
    readonly Bits[] forcedPositive = new Bits[4096], forcedNonpositive = new Bits[4096], resident = new Bits[64];
    readonly bool[] cached = new bool[4096];
    readonly Bits[] requiredPositive = new Bits[4096], requiredNonpositive = new Bits[4096];
    readonly Bits[] pairPositive = new Bits[4096], pairNonpositive = new Bits[4096];
    readonly ulong[,] ordered = new ulong[6,64], strictOrder = new ulong[6,64];
    readonly Bits[] saturated = new Bits[4096];
    readonly ulong[] edges = new ulong[64], reach = new ulong[64];
    ulong support, negative;
    int visits;
    public bool WasLimited { get { return visits>limit; } }
    public Func<int,ulong[],ulong[],ulong,bool> ArithmeticWitness { get; set; }
    public bool UseComplementarity { get; set; }
    public bool UseOriginAnchor { get; set; }
    public bool UseAllFeasibleAnchors { get; set; }
    Action<ulong,ulong[],ulong[]> cycleScope;
    bool closedLiterals;

    // Each reported bit indexes a support on a candidate elementary cycle.
    // False means that the visit limit interrupted the enumeration.
    public bool EnumerateCycleScopes(Action<ulong> receive)
    {
        if (receive==null) throw new ArgumentNullException("receive");
        return EnumerateCycleLiterals((scope,positive,nonpositive)=>receive(scope));
    }

    // For species i, bit S certifies a strict positive or a nonpositive invasion rate on S.
    public bool EnumerateCycleLiterals(Action<ulong,ulong[],ulong[]> receive)
    {
        return EnumerateCycleLiterals(receive,false);
    }

    public bool EnumerateCycleLiterals(Action<ulong,ulong[],ulong[]> receive, bool closure)
    {
        if (receive==null) throw new ArgumentNullException("receive");
        cycleScope=receive; closedLiterals=closure;
        try { return Certifies(); }
        finally { cycleScope=null; closedLiterals=false; }
    }

    // Called within an enumeration callback. Test each additional feasible support against
    // the necessary signs of this branch, retaining every support the tests cannot exclude.
    public ulong FeasibleSupportEnvelope(ulong cycle, ulong[] positive, ulong[] nonpositive)
    {
        Bits p=new Bits(),m=new Bits();
        for(int i=0;i<n;i++) for(int s=0;s<full;s++){
            ulong bit=1UL<<s;
            if((positive[i]&bit)!=0)p.Add(i,s);
            if((nonpositive[i]&bit)!=0)m.Add(i,s);
        }
        bool report=closedLiterals; closedLiterals=false;
        try {
            ulong result=0;
            for(int s=0;s<full;s++){
                if(m.Meets(resident[s]))continue;
                ulong bit=1UL<<s;
                if(p.Contains(resident[s]) || !Inconsistent(p|resident[s],m,cycle|bit))result|=bit;
            }
            return result;
        } finally { closedLiterals=report; }
    }
    ulong firstOnly,secondOnly;
    public bool SetSharedPair(int first,int second)
    {
        firstOnly=secondOnly=0;
        if(first==second || first<0 || second<0 || first>=n || second>=n)return false;
        int left=0,right=0;
        for(int k=0;k<n;k++) {
            if((support&(1UL<<(6*k+first)))!=0) left|=1<<k;
            if((support&(1UL<<(6*k+second)))!=0) right|=1<<k;
        }
        if(left==0 || left!=right || (left&(left-1))!=0)return false;
        int driver=0;while((1<<driver)!=left)driver++;
        if(((negative>>(6*driver+first))&1)!=((negative>>(6*driver+second))&1))return false;
        for(int s=1;s<full;s++){
            bool a=(s&(1<<first))!=0,b=(s&(1<<second))!=0;
            if(a && !b)firstOnly|=1UL<<s;
            if(b && !a)secondOnly|=1UL<<s;
        }
        return true;
    }
    static readonly int[] log16 = BuildLogs();

    static int[] BuildLogs()
    {
        var result = new int[65536];
        for (int i=2; i<result.Length; i++) result[i] = 1+result[i>>1];
        return result;
    }
    static int Index(ulong isolatedBit)
    {
        if ((isolatedBit & 0xffffffffUL) == 0)
            return (isolatedBit & 0xffff00000000UL) == 0 ? 48+log16[isolatedBit>>48] : 32+log16[isolatedBit>>32];
        return (isolatedBit & 0xffffUL) == 0 ? 16+log16[isolatedBit>>16] : log16[isolatedBit];
    }

    public AnchoredItineraries(int dimension, ulong graph, ulong inhibitory, int workLimit)
    {
        if (dimension < 2 || dimension > 6) throw new ArgumentException("Dimension must be 2 through 6.");
        n=dimension; size=1<<n; full=size-1; support=graph; negative=inhibitory; limit=workLimit;
        for (int s=1; s<size; s++) spread[s]=(spread[s>>1]<<2)|(s&1);
        for (int h=0;h<size;h++) for (int s=h;;s=(s-1)&h) {
            for (int i=0;i<n;i++) if (((h&~s)&(1<<i))!=0) saturated[h*size+s].Add(i,s);
            if (s==0)break;
        }
    }

    public void Reset(ulong graph, ulong inhibitory)
    {
        support=graph; negative=inhibitory; visits=0;
        firstOnly=secondOnly=0;
        Array.Clear(positivePaths,0,positivePaths.Length);
        Array.Clear(negativePaths,0,negativePaths.Length);
        Array.Clear(cached,0,cached.Length);
        Array.Clear(edges,0,edges.Length);
        Array.Clear(ordered,0,ordered.Length); Array.Clear(strictOrder,0,strictOrder.Length);
    }

    void Trace(int source, int current, int used, bool odd)
    {
        for (int i=0; i<n; i++) {
            int bit=1<<i;
            ulong arc=1UL<<(6*current+i);
            if ((bit&used)!=0 || (support&arc)==0) continue;
            bool newOdd=odd != ((negative&arc)!=0);
            int through=used ^ (1<<source);
            if (newOdd) negativePaths[through,source] |= bit;
            else positivePaths[through,source] |= bit;
            Trace(source,i,used|bit,newOdd);
        }
    }

    void PrepareSigns()
    {
        for (int k=0; k<n; k++) Trace(k,k,1<<k,false);
        for (int j=0; j<n; j++)
            for (int s=0; s<size; s++) if ((s & (1<<j))!=0)
                for (int k=0; k<n; k++) {
                    positivePaths[s,k] |= positivePaths[s^(1<<j),k];
                    negativePaths[s,k] |= negativePaths[s^(1<<j),k];
                }
        for (int k=0; k<n; k++) {
            Bits ip=new Bits(), im=new Bits(), ep=new Bits(), em=new Bits();
            for (int s=0; s<full; s++)
                for (int i=0; i<n; i++) {
                    int bit=1<<i;
                    if ((s&bit)!=0) continue;
                    if (k==i) { ip.Add(i,s); ep.Add(i,s); continue; }
                    bool plus=(positivePaths[s,k]&bit)!=0, minus=(negativePaths[s,k]&bit)!=0;
                    if ((s & (1<<k))!=0) {
                        if (plus) ip.Add(i,s);
                        if (minus) im.Add(i,s);
                    } else {
                        if (plus) em.Add(i,s);
                        if (minus) ep.Add(i,s);
                    }
                }
            int h=4*k;
            // State 0: free exterior rate; 1: positive exterior rate;
            // 2: nonpositive exterior rate; 3: positive resident density.
            disallowPositive[h]=disallowNonpositive[h]=ip|im;
            disallowPositive[h+1]=im; disallowNonpositive[h+1]=ip; strict[h+1]=ip;
            disallowPositive[h+2]=ip; disallowNonpositive[h+2]=im;
            disallowPositive[h+3]=em; disallowNonpositive[h+3]=ep; strict[h+3]=ep;
        }
    }

    int Signature(int anchor, int entering, int leaving)
    {
        int code=3*spread[anchor] | spread[entering&~anchor] | 2*spread[leaving&~anchor];
        if (cached[code]) return code;
        Bits p=new Bits(), m=new Bits(), certain=new Bits();
        for (int k=0; k<n; k++) {
            int h=4*k + ((code>>(2*k))&3);
            p=p|disallowPositive[h]; m=m|disallowNonpositive[h]; certain=certain|strict[h];
        }
        forcedPositive[code]=~p & certain; forcedNonpositive[code]=~m; cached[code]=true;
        return code;
    }

    void PreparePairs()
    {
        // Eliminate the common resident block in two feasible equilibria.
        // Every remaining changed density is positive, with sign of the
        // contribution determined by which equilibrium contains its species.
        for (int s=0; s<size; s++) for (int t=s+1; t<size; t++) {
            int h=s&t, diff=s^t;
            Bits p=new Bits(), m=new Bits();
            for (int i=0; i<n; i++) {
                int bit=1<<i;
                if ((h&bit)!=0) {
                    ordered[i,s] |= 1UL<<t; ordered[i,t] |= 1UL<<s; continue;
                }
                bool canRise=false, canFall=false;
                for (int j=0; j<n; j++) if ((diff & (1<<j))!=0) {
                    bool add=(t & (1<<j))!=0;
                    bool pos=i!=j && (positivePaths[h,j]&bit)!=0;
                    bool neg=i==j || (negativePaths[h,j]&bit)!=0;
                    canRise|=add ? pos : neg;
                    canFall|=add ? neg : pos;
                }
                // lambda_i(t)-lambda_i(s) has the sign just computed.
                // The rate at the endpoint containing i is exactly zero.
                if (canRise && canFall) continue;
                if (!canFall) ordered[i,s] |= 1UL<<t;
                if (!canRise) ordered[i,t] |= 1UL<<s;
                if (canRise) strictOrder[i,s] |= 1UL<<t;
                if (canFall) strictOrder[i,t] |= 1UL<<s;
                if ((diff&bit)==0) continue;
                bool inS=(s&bit)!=0;
                if (inS ? canRise : canFall) p.Add(i,inS ? t : s);
                else m.Add(i,inS ? t : s);
            }
            pairPositive[s*size+t]=pairPositive[t*size+s]=p;
            pairNonpositive[s*size+t]=pairNonpositive[t*size+s]=m;
        }
    }

    static bool Conflict(Bits rp, Bits rn, Bits fp, Bits fn)
    {
        return (rp|fp).Meets(rn|fn);
    }

    bool Complementarity(ref Bits p,ref Bits m)
    {
        for(int h=1;h<size;h++) {
            int candidate=-1,certain=-1,count=0;
            for(int s=h;;s=(s-1)&h) {
                Bits rp=resident[s], rn=saturated[h*size+s];
                if(!rp.Meets(m) && !rn.Meets(p)) {
                    count++;candidate=s;
                    if(p.Contains(rp) && m.Contains(rn)) {if(certain>=0)return true;certain=s;}
                }
                if(s==0)break;
            }
            if(count==0)return true;
            if(count==1) {p=p|resident[candidate];m=m|saturated[h*size+candidate];continue;}
            if(certain<0)continue;
            for(int s=h;;s=(s-1)&h) {
                Bits rp=resident[s], rn=saturated[h*size+s];
                if(s!=certain && !rp.Meets(m) && !rn.Meets(p)) {
                    Bits u=rp&~p, v=rn&~m;
                    if((u|v).Single()){p=p|v;m=m|u;}
                }
                if(s==0)break;
            }
        }
        return p.Meets(m);
    }

    bool Inconsistent(Bits pos, Bits nonpos, ulong visited)
    {
        var closure=new ulong[64];
        while (true) {
            Bits p=pos, m=nonpos;
            ulong feasible=0;
            for (int s=0; s<size; s++) if (pos.Contains(resident[s])) {
                ulong bit=1UL<<s; int enter=0, leave=0;
                for (int i=0; i<n; i++) if ((s&(1<<i))==0) {
                    if ((pos.Word(i)&bit)!=0) enter|=1<<i;
                    if ((nonpos.Word(i)&bit)!=0) leave|=1<<i;
                }
                int code=Signature(s,enter,leave);
                p=p|forcedPositive[code]; m=m|forcedNonpositive[code];
                ulong other=feasible;
                while (other!=0) {
                    ulong u=other & (~other+1); other^=u;
                    int ix=s*size+Index(u);
                    p=p|pairPositive[ix]; m=m|pairNonpositive[ix];
                }
                feasible |= bit;
            }
            if (p.Meets(m) || (UseComplementarity && Complementarity(ref p,ref m))) return true;
            for (int i=0; i<n; i++) {
                ulong indices=feasible, knownP=p.Word(i)&feasible, knownM=m.Word(i)&feasible;
                while (indices!=0) {
                    ulong u=indices & (~indices+1); indices^=u; int s=Index(u);
                    closure[s]=ordered[i,s]&feasible;
                    if ((s&(1<<i))!=0) knownM|=u;
                }
                for (ulong ks=feasible; ks!=0;) {
                    ulong kb=ks & (~ks+1); ks^=kb; int k=Index(kb);
                    for (ulong ss=feasible; ss!=0;) {
                        ulong sb=ss & (~ss+1); ss^=sb; int s=Index(sb);
                        if ((closure[s]&kb)!=0) closure[s]|=closure[k];
                    }
                }
                for (ulong ss=feasible; ss!=0;) {
                    ulong sb=ss & (~ss+1); ss^=sb; int s=Index(sb);
                    if ((closure[s]&knownM)!=0) {
                        if ((knownP&sb)!=0) return true;
                        if ((s&(1<<i))==0) m.Add(i,s);
                    }
                    if ((knownP&sb)!=0)
                        for (ulong ts=closure[s]; ts!=0;) {
                            ulong tb=ts & (~ts+1); ts^=tb; int t=Index(tb);
                            if ((t&(1<<i))==0) p.Add(i,t);
                        }
                    for (ulong ts=strictOrder[i,s]&feasible; ts!=0;) {
                        ulong tb=ts & (~ts+1); ts^=tb;
                        if ((closure[Index(tb)]&sb)!=0) return true;
                    }
                }
            }
            if (p.Meets(m)) return true;
            if (pos.Contains(p) && nonpos.Contains(m)) {
                if (ArithmeticWitness==null && !closedLiterals) return false;
                ulong[] highs=new ulong[n], lows=new ulong[n];
                for (int i=0;i<n;i++){highs[i]=p.Word(i);lows[i]=m.Word(i);}
                if(ArithmeticWitness!=null) {
                    if (ArithmeticWitness(full,highs,lows,visited)) return true;
                    if (UseOriginAnchor && ArithmeticWitness(0,highs,lows,visited)) return true;
                    ulong testAnchors=UseAllFeasibleAnchors ? (feasible|visited)&~(1UL<<full) : visited;
                    if(UseOriginAnchor)testAnchors&=~1UL;
                    for (ulong rest=testAnchors;rest!=0;) {
                        ulong b=rest & (~rest+1);rest^=b;
                        if (ArithmeticWitness(Index(b),highs,lows,visited)) return true;
                    }
                }
                if(closedLiterals) cycleScope(visited,highs,lows);
                return false;
            }
            pos=p; nonpos=m;
        }
    }

    public bool Certifies()
    {
        PrepareSigns();
        PreparePairs();
        for (int s=1; s<size; s++)
            for (int i=0; i<n; i++) if ((s & (1<<i))!=0) resident[s].Add(i,s^(1<<i));
        int whole=Signature(full,0,0);
        for (int s=1; s<full; s++)
            for (int t=1; t<full; t++) {
                int gain=t&~s, loss=s&~t;
                if (gain==0) continue;
                if (UseComplementarity && loss!=0 && (s|t)==full) continue;
                Bits p=resident[s]|resident[t], m=new Bits();
                for (int i=0; i<n; i++) {
                    if ((gain & (1<<i))!=0) p.Add(i,s);
                    if ((loss & (1<<i))!=0) m.Add(i,t);
                }
                int si=Signature(s,t,0), ti=Signature(t,0,s);
                int index=s*size+t;
                Bits fp=forcedPositive[whole]|forcedPositive[si]|forcedPositive[ti]|pairPositive[index]
                         |pairPositive[s]|pairPositive[t]|pairPositive[full*size+s]|pairPositive[full*size+t];
                Bits fn=forcedNonpositive[whole]|forcedNonpositive[si]|forcedNonpositive[ti]|pairNonpositive[index]
                         |pairNonpositive[s]|pairNonpositive[t]|pairNonpositive[full*size+s]|pairNonpositive[full*size+t];
                if (Conflict(p|resident[full],m,fp,fn)) continue;
                edges[s] |= 1UL<<t;
                requiredPositive[index]=p; requiredNonpositive[index]=m;
            }
        for (int s=1; s<full; s++) reach[s]=edges[s] | (1UL<<s);
        for (int k=1; k<full; k++)
            for (int s=1; s<full; s++) if ((reach[s]&(1UL<<k))!=0) reach[s] |= reach[k];
        for (int s=1; s<full; s++)
            for (int t=1; t<full; t++) if ((reach[t]&(1UL<<s))==0) edges[s]&=~(1UL<<t);
        for (int s=1; s<full; s++)
            if (Search(s,0,0,s,1UL<<s,1,resident[full],new Bits(),
                       forcedPositive[whole]|pairPositive[s]|pairPositive[full*size+s],
                       forcedNonpositive[whole]|pairNonpositive[s]|pairNonpositive[full*size+s])) return false;
        return true;
    }

    bool Search(int start,int second,int prev,int s,ulong used,int depth,Bits rp,Bits rn,Bits fp,Bits fn)
    {
        if (++visits>limit) return true;  // Conservative unknown on the work limit.
        ulong options=edges[s] & ~((1UL<<start)-1) & (~used | (1UL<<start));
        while (options!=0) {
            ulong low=options & (~options+1); options ^= low;
            int t=Index(low);
            if ((prev&t&~s)!=0 || (t==start && (depth<3 || (s&second&~start)!=0))) continue;
            if (((used|low)&firstOnly)!=0 && ((used|low)&secondOnly)!=0) continue;
            int index=s*size+t, mid=Signature(s,t,prev), target=Signature(t,t==start ? second : 0,s);
            Bits newP=rp|requiredPositive[index], newN=rn|requiredNonpositive[index];
            Bits newFP=fp|forcedPositive[mid]|forcedPositive[target], newFN=fn|forcedNonpositive[mid]|forcedNonpositive[target];
            if (t!=start) {
                ulong other=used;
                while (other!=0) {
                    ulong u=other & (~other+1); other^=u;
                    int pair=t*size+Index(u);
                    newFP=newFP|pairPositive[pair]; newFN=newFN|pairNonpositive[pair];
                }
                newFP=newFP|pairPositive[t]|pairPositive[full*size+t];
                newFN=newFN|pairNonpositive[t]|pairNonpositive[full*size+t];
            }
            if (Conflict(newP,newN,newFP,newFN)) continue;
            if (t==start) {
                if (!Inconsistent(newP|newFP,newN|newFN,used)) {
                    if (cycleScope==null) return true;
                    if(!closedLiterals) {
                        Bits positive=newP|newFP, nonpositive=newN|newFN;
                        ulong[] highs=new ulong[n],lows=new ulong[n];
                        for(int i=0;i<n;i++){highs[i]=positive.Word(i);lows[i]=nonpositive.Word(i);}
                        cycleScope(used,highs,lows);
                    }
                }
            } else if (Search(start, depth==1 ? t : second, s,t,used|low,depth+1,newP,newN,newFP,newFN)) return true;
        }
        return false;
    }
}

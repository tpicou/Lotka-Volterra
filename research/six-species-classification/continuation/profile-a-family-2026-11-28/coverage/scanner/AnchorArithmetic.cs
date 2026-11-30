// Exact Farkas witnesses for the linear gain-moment relaxation at a feasible support.
// The floating-point LP only nominates multipliers. Accept() checks the sign contradiction with integers.
using System;
using System.Collections.Generic;
using System.Security.Cryptography;
using System.Text;

public sealed class AnchorArithmetic
{
    struct Term { public int key,c; public Term(int k,int v) {key=k; c=v;} }
    sealed class Form { public List<Term> terms=new List<Term>(); public bool strict; }
    readonly int n,size,full;
    readonly int[,] sign, gain;
    readonly Dictionary<int,int>[,] minors;
    readonly List<Term>[] interior, intrinsic;
    readonly int[] pop;
    readonly bool unitEquilibrium, unitBasis, signedBasis;
    readonly bool linked;
    public AnchorArithmetic(int dimension, ulong graph, ulong negative, int order=0, bool linkAnchors=false)
    {
        n=dimension; size=1<<n; full=size-1; sign=new int[n,n]; gain=new int[n,n];
        minors=new Dictionary<int,int>[size,size]; pop=new int[size];
        for(int s=1;s<size;s++)pop[s]=pop[s>>1]+(s&1);
        int[] components=new int[n]; for(int i=0;i<n;i++)components[i]=i;
        int gains=0;unitEquilibrium=order==6;unitBasis=order==7;signedBasis=order==8;linked=linkAnchors;
        if(signedBasis && linked)throw new ArgumentException("Linked and fully signed bases use different charts.");
        var arcs=new List<int>();
        for(int i=0;i<n;i++)for(int j=0;j<n;j++){
            if(i==j){sign[i,j]=1;continue;}
            ulong bit=1UL<<(6*j+i);if((graph&bit)==0)continue;
            sign[i,j]=(negative&bit)!=0 ? 1 : -1;
            arcs.Add(i*n+j);
        }
        Func<int,int> rank=e=>{
            int i=e/n,j=e%n;
            switch(order){
            case 1:return j*n+i;
            case 2:return -e;
            case 3:return -(j*n+i);
            case 4:return (sign[i,j]>0 ? size : 0)+e;
            case 5:return (sign[i,j]<0 ? size : 0)+e;
            default:return e;
            }
        };
        var tree=new bool[n,n];
        arcs.Sort((x,y)=>rank(x).CompareTo(rank(y)));
        if(!unitEquilibrium && !unitBasis && !signedBasis)foreach(int e in arcs){
            int i=e/n,j=e%n;
            int a=components[i],b=components[j];
            if(a==b)continue;
            tree[i,j]=true;
            for(int k=0;k<n;k++)if(components[k]==b)components[k]=a;
        }
        for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j && sign[i,j]!=0 && !tree[i,j]){
            if(gains>=26)throw new ArgumentOutOfRangeException("graph","Too many gain bits for this normalization.");
            gain[i,j]=1<<gains++;
        }
        minors[0,0]=new Dictionary<int,int>{{0,1}};
        interior=new List<Term>[size*n];intrinsic=new List<Term>[size*n];
        for(int s=0;s<full;s++)for(int i=0;i<n;i++)if((s&(1<<i))==0){
            int r=s|(1<<i), ix=s*n+i, after=pop[s&~((2<<i)-1)];
            interior[ix]=new List<Term>();intrinsic[ix]=new List<Term>();
            for(int k=0;k<n;k++){
                if((s&(1<<k))==0)
                    Append(interior[ix],Minor(r,s|(1<<k)),k,after+pop[s&~((2<<k)-1)]);
                if((r&(1<<k))!=0)
                    Append(intrinsic[ix],Minor(r^(1<<k),s),k,after+pop[r&((1<<k)-1)]+pop[s]);
            }
        }
    }
    static void Append(List<Term> form, Dictionary<int,int> polynomial, int k,int parity)
    {
        int f=(parity&1)==0 ? 1 : -1;
        foreach(var v in polynomial)if(v.Value!=0)form.Add(new Term((v.Key<<3)|k,f*v.Value));
    }
    Dictionary<int,int> Minor(int rows,int cols)
    {
        if(minors[rows,cols]!=null)return minors[rows,cols];
        var result=new Dictionary<int,int>();int i=0;
        while((rows&(1<<i))==0)i++;
        int parity=1;
        for(int j=0;j<n;j++)if((cols&(1<<j))!=0){
            if(sign[i,j]!=0)foreach(var term in Minor(rows^(1<<i),cols^(1<<j))){
                int key=term.Key|gain[i,j],old;result.TryGetValue(key,out old);
                result[key]=old+parity*sign[i,j]*term.Value;
            }
            parity=-parity;
        }
        return minors[rows,cols]=result;
    }

    public string CoefficientFingerprint()
    {
        var output=new StringBuilder();
        foreach(string mode in new[]{"interior","intrinsic"}) {
            var forms=mode=="interior" ? interior : intrinsic;
            for(int s=0;s<full;s++)for(int i=0;i<n;i++)if((s&(1<<i))==0){
                var terms=new List<Term>(forms[s*n+i]);
                terms.Sort((x,y)=>x.key.CompareTo(y.key));
                foreach(var term in terms)output.AppendFormat("{0} {1} {2} {3} {4}\n",mode,s,i,term.key,term.c);
            }
        }
        using(var sha=SHA256.Create())
            return BitConverter.ToString(sha.ComputeHash(Encoding.UTF8.GetBytes(output.ToString()))).Replace("-","").ToLowerInvariant();
    }

    public bool Excludes(int anchor, ulong[] pos, ulong[] nonpos, ulong cycleSupports)
    {
        int[] source=new int[n];
        for(int k=0;k<n;k++)source[k]=(anchor&(1<<k))!=0 || (pos[k]&(1UL<<anchor))!=0 ? 1 :
                                       (nonpos[k]&(1UL<<anchor))!=0 ? -1 : 0;
        if(signedBasis){
            int branches=1;
            foreach(int v in source)branches*=v==1 ? 1 : v<0 ? 2 : 3;
            if(branches>54)return false;
            return AllSigns(anchor,pos,nonpos,cycleSupports,source,0);
        }
        return ExcludesSigns(anchor,pos,nonpos,cycleSupports,source);
    }

    bool AllSigns(int anchor,ulong[] pos,ulong[] nonpos,ulong cycle,int[] source,int k)
    {
        if(k==n)return ExcludesSigns(anchor,pos,nonpos,cycle,source);
        int initial=source[k];
        if(initial==1)return AllSigns(anchor,pos,nonpos,cycle,source,k+1);
        int[] signs=initial<0 ? new[]{-1,0} : new[]{1,-1,0};
        foreach(int signValue in signs){
            source[k]=signValue;
            if(!AllSigns(anchor,pos,nonpos,cycle,source,k+1)){source[k]=initial;return false;}
        }
        source[k]=initial;return true;
    }

    bool ExcludesSigns(int anchor,ulong[] pos,ulong[] nonpos,ulong cycleSupports,int[] source)
    {
        int firstPositive=Array.IndexOf(source,1);
        var forms=new List<Form>();var columns=new Dictionary<int,int>();var strictCols=new List<bool>();
        for(int priority=0;priority<2;priority++)for(int s=0;s<full;s++)for(int i=0;i<n;i++){
            if((s&(1<<i))!=0)continue;
            bool nearby=((cycleSupports>>s)&1)!=0 || ((cycleSupports>>(s|(1<<i)))&1)!=0;
            if(nearby!=(priority==0))continue;
            bool plus=(pos[i]&(1UL<<s))!=0;
            if(!plus && (nonpos[i]&(1UL<<s))==0)continue;
            var f=new Form {strict=plus};bool hasPos=false,hasNeg=false,strictPos=false,strictNeg=false;
            int ix=s*n+i;
            for(int part=0;part<2;part++)foreach(var term in part==0 ? interior[ix] : intrinsic[ix]){
                int k=term.key&7, role=source[k];
                if(((anchor>>k)&1)!=(part==0 ? 1 : 0))continue;
                if(signedBasis && role==0)continue;
                int c=(plus ? term.c : -term.c)*(role<0 ? -1 : 1);
                int key=unitEquilibrium && anchor==full ? term.key & ~7 : term.key;
                if(unitBasis && role>0)key=(term.key & ~7)|firstPositive;
                if(signedBasis)key=term.key & ~7;
                f.terms.Add(new Term(key*2,c));
                if(role==0)f.terms.Add(new Term(key*2+1,-c));
                hasPos|=c>0 || role==0;hasNeg|=c<0 || role==0;
                strictPos|=c>0 && (signedBasis || role>0);strictNeg|=c<0 && (signedBasis || role>0);
            }
            if(!hasPos && (plus || strictNeg))return true;
            if(!hasNeg && (!plus || strictPos))continue;
            // Dropping remaining inequalities weakens the test without changing the implication.
            if(forms.Count>=90)continue;
            foreach(var term in f.terms)if(!columns.ContainsKey(term.key)){
                columns[term.key]=columns.Count;strictCols.Add(signedBasis || source[(term.key>>1)&7]>0);
            }
            forms.Add(f);
        }
        if(linked && anchor!=full) {
            int count=0;
            for(int priority=0;priority<2;priority++)for(int s=0;s<full;s++)for(int i=0;i<n;i++){
                if((s&(1<<i))!=0 || count>=28)continue;
                bool endpoints=s==0 || (s|(1<<i))==full;
                if(endpoints!=(priority==0))continue;
                if(!endpoints && ((cycleSupports>>s)&1)==0 && ((cycleSupports>>(s|(1<<i)))&1)==0)continue;
                var f=new Form();int ix=s*n+i;
                foreach(var term in interior[ix]) {
                    int k=term.key&7;
                    if((anchor&(1<<k))!=0){
                        int anchorKey=unitBasis ? (term.key & ~7)|firstPositive : term.key;
                        f.terms.Add(new Term(anchorKey*2,term.c));
                    }
                    int key=unitEquilibrium ? term.key & ~7 : term.key;
                    f.terms.Add(new Term(~(key*2),-term.c));
                }
                foreach(var term in intrinsic[ix]){
                    int k=term.key&7;if((anchor&(1<<k))!=0)continue;
                    int c=term.c*(source[k]<0 ? -1 : 1);
                    int anchorKey=unitBasis && source[k]>0 ? (term.key & ~7)|firstPositive : term.key;
                    f.terms.Add(new Term(anchorKey*2,c));
                    if(source[k]==0)f.terms.Add(new Term(term.key*2+1,-c));
                }
                var reverse=new Form();
                foreach(var term in f.terms){
                    reverse.terms.Add(new Term(term.key,-term.c));
                    if(!columns.ContainsKey(term.key)){
                        columns[term.key]=columns.Count;strictCols.Add(term.key<0 || source[(term.key>>1)&7]>0);
                    }
                }
                forms.Add(f);forms.Add(reverse);count++;
            }
        }
        if(forms.Count==0 || columns.Count==0)return false;
        int[,] coefficients=new int[columns.Count,forms.Count];
        for(int l=0;l<forms.Count;l++)foreach(var term in forms[l].terms)
            coefficients[columns[term.key],l]+=term.c;
        return FindWitness(coefficients,strictCols.ToArray(),forms);
    }

    static bool Accept(int[,] a,bool[] strictCols,List<Form> forms,double[] proposal)
    {
        int cols=a.GetLength(0),rows=a.GetLength(1);
        var weights=new long[rows];
        for(int t=1;t<=140;t++){
            long scale=t<=128 ? t : (1L<<(t-120));
            bool strict=false;
            for(int j=0;j<rows;j++){
                if(Double.IsNaN(proposal[j]) || proposal[j]<-1e-7 || proposal[j]>1.000001)return false;
                weights[j]=Math.Max(0,(long)Math.Round(scale*proposal[j]));
                strict|=weights[j]>0 && forms[j].strict;
            }
            bool valid=true;
            for(int i=0;i<cols && valid;i++){
                long sum=0;
                for(int j=0;j<rows;j++)sum=checked(sum+weights[j]*a[i,j]);
                if(sum>0)valid=false;
                if(sum<0 && strictCols[i])strict=true;
            }
            if(valid && strict)return true;
        }
        return false;
    }

    static bool FindWitness(int[,] a,bool[] strictCols,List<Form> forms)
    {
        int cols=a.GetLength(0),rows=a.GetLength(1),m=cols+1;
        double[,] d=new double[m+1,rows+1];int[] basic=new int[m],nb=new int[rows];
        for(int i=0;i<m;i++)basic[i]=rows+i;
        for(int j=0;j<rows;j++){
            nb[j]=j;int objective=forms[j].strict ? 1 : 0;
            for(int i=0;i<cols;i++){d[i,j]=a[i,j];if(strictCols[i])objective-=a[i,j];}
            d[cols,j]=1;d[m,j]=-objective;
        }
        d[cols,rows]=1;
        for(int iter=0;iter<480;iter++){
            int s=-1;
            for(int j=0;j<rows;j++)if(d[m,j]<-1e-9 && (s<0 || nb[j]<nb[s]))s=j;
            if(s<0 || iter==479){
                if(!(d[m,rows]>1e-8))return false;
                double[] proposed=new double[rows];
                for(int i=0;i<m;i++)if(basic[i]<rows)proposed[basic[i]]=d[i,rows];
                return Accept(a,strictCols,forms,proposed);
            }
            int r=-1;double best=0;
            for(int i=0;i<m;i++)if(d[i,s]>1e-9){
                double ratio=d[i,rows]/d[i,s];
                if(r<0 || ratio<best-1e-10 || (Math.Abs(ratio-best)<=1e-10 && basic[i]<basic[r])){
                    r=i;best=ratio;
                }
            }
            if(r<0)return false;
            double inverse=1.0/d[r,s];
            for(int i=0;i<=m;i++)if(i!=r && Math.Abs(d[i,s])>1e-14){
                double q=d[i,s]*inverse;
                for(int j=0;j<=rows;j++)if(j!=s)d[i,j]-=q*d[r,j];
                d[i,s]=-q;
            }
            for(int j=0;j<=rows;j++)if(j!=s)d[r,j]*=inverse;
            d[r,s]=inverse;int swap=basic[r];basic[r]=nb[s];nb[s]=swap;
        }
        return false;
    }
}

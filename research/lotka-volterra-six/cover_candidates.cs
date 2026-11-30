// Rank one-arc deletions for solver exploration. Results here only order the
// worklist. A classification requires a separate independently replayed query.
using System;
using System.IO;
using System.Collections.Generic;

partial class Frontier
{
    void LoadMasks(ulong g,ulong neg)
    {
        Array.Clear(arcs,0,arcs.Length);
        Array.Clear(signature,0,signature.Length);
        for (int i=0;i<n;++i) for (int j=0;j<n;++j) {
            ulong bit=1UL<<(6*i+j);
            if ((g&bit)!=0) Change(i,j,(neg&bit)!=0 ? 2 : 1,1);
        }
    }
    static void Decode(string pattern,out ulong g,out ulong neg)
    {
        g=neg=0; string[] rows=pattern.Split('/');
        for(int j=0;j<rows.Length;++j) for(int i=0;i<rows.Length;++i) {
            if (i==j || rows[j][i]=='0') continue;
            ulong bit=1UL<<(6*i+j); g|=bit;
            if (rows[j][i]=='-') neg|=bit;
        }
    }
    static long Choose(int m,int k)
    {
        long result=1;
        for(int j=0;j<k;++j) result=result*(m-j)/(j+1);
        return result;
    }
    double Estimate(ulong g,ulong neg,HashSet<ulong> unknown,Random rng,int samples)
    {
        var bits=new List<ulong>();
        for(ulong h=g;h!=0;h&=h-1) bits.Add(h&(~h+1));
        double total=0;
        for(int size=9;size<=bits.Count;++size) {
            long multiplicity=Choose(bits.Count,size);
            int trials=(int)Math.Min(multiplicity,samples), hits=0;
            for(int trial=0;trial<trials;++trial) {
                ulong sub=g;
                for(int i=0;i<bits.Count-size;++i){
                    int j=rng.Next(i,bits.Count);
                    ulong temp=bits[i];bits[i]=bits[j];bits[j]=temp;sub^=bits[i];
                }
                LoadMasks(sub,neg&sub);
                if(unknown.Contains(Canonical())) ++hits;
            }
            total+=multiplicity*(double)hits/trials;
        }
        return total;
    }
    public void Candidates(string data,string parents,int samples)
    {
        var unknown=new HashSet<ulong>(); var allowed=new HashSet<ulong>();
        foreach(string line in File.ReadLines(data)) {
            if(!line.StartsWith("6\t"))continue;
            string[] f=line.Split('\t'); int mask=Int32.Parse(f[3]);
            if(mask!=0 && mask!=8)continue;
            LoadMasks(Convert.ToUInt64(f[1],16),Convert.ToUInt64(f[2],16));
            ulong id=Canonical(); allowed.Add(id);
            if(mask==0)unknown.Add(id);
        }
        var possible=new HashSet<ulong>();
        foreach(string line in File.ReadLines(parents)) {
            string p=line.Split('\t')[0]; if(p.Length!=41)continue;
            ulong g,neg;Decode(p,out g,out neg);
            for(ulong h=g;h!=0;h&=h-1){
                ulong sub=g^(h&(~h+1));
                LoadMasks(sub,neg&sub);
                ulong id=Canonical();
                if(allowed.Contains(id))possible.Add(id);
            }
        }
        var ranked=new List<KeyValuePair<double,string>>();
        foreach(ulong id in possible) {
            string p=Pattern(id);ulong g,neg;Decode(p,out g,out neg);
            double score=Estimate(g,neg,unknown,new Random(unchecked((int)(id^(id>>31)))),samples);
            if(score>0)ranked.Add(new KeyValuePair<double,string>(score,p));
        }
        ranked.Sort((a,b)=>a.Key!=b.Key ? b.Key.CompareTo(a.Key) : String.CompareOrdinal(a.Value,b.Value));
        foreach(var row in ranked)Console.WriteLine("{0}\t{1:F1}",row.Value,row.Key);
    }
    public static void Rank(string[] args) { new Frontier(6).Candidates(args[0],args[1],Int32.Parse(args[2])); }
    struct Target { public ulong Support,Negative; public int Index; }
    // Two off-diagonal positions in each source row supply a twelve-digit ternary index.
    static int Projection(ulong value)
    {
        int prefix=0;
        for(int i=0;i<6;++i)for(int j=1;j<=2;++j)
            prefix=(prefix<<1)|(int)((value>>(6*i+(i+j)%6))&1);
        return prefix;
    }
    public void Exact(string strong,string list,bool children)
    {
        var power=new int[4096];
        for(int i=1;i<power.Length;++i)power[i]=3*power[i>>1]+(i&1);
        var index=new List<Target>[531441];
        int count=0;
        foreach(string line in File.ReadLines(strong)){
            string[] f=line.Split('\t');
            if(f[0]!="6" || f[3]!="0")continue;
            ulong g=Convert.ToUInt64(f[1],16),b=Convert.ToUInt64(f[2],16);
            int slot=power[Projection(g)]+power[Projection(b)];
            if(index[slot]==null)index[slot]=new List<Target>();
            index[slot].Add(new Target{Support=g,Negative=b,Index=count++});
        }
        var hosts=new HashSet<ulong>();
        foreach(string line in File.ReadLines(list)){
            string p=line.Split('\t')[0];if(p.Length!=41)continue;
            ulong g,b;Decode(p,out g,out b);
            if(!children){LoadMasks(g,b);hosts.Add(Canonical());continue;}
            for(ulong h=g;h!=0;h&=h-1){
                ulong sub=g^(h&(~h+1));LoadMasks(sub,b&sub);hosts.Add(Canonical());
            }
        }
        var seen=new int[count];int stamp=0;
        var scores=new List<KeyValuePair<int,string>>();
        foreach(ulong id in hosts){
            string p=Pattern(id);ulong g,b;Decode(p,out g,out b);
            int score=0; ++stamp;
            int[] perm={0,1,2,3,4,5};
            do{
                ulong host=0,negative=0;
                for(int i=0;i<6;++i)for(int j=0;j<6;++j){
                    ulong bit=1UL<<(6*i+j),image=1UL<<(6*perm[i]+perm[j]);
                    if((g&bit)!=0)host|=image;
                    if((b&bit)!=0)negative|=image;
                }
                int prefix=Projection(host),signs=Projection(negative);
                for(int sub=prefix;;sub=(sub-1)&prefix){
                    var targets=index[power[sub]+power[signs&sub]];
                    if(targets!=null)foreach(var t in targets)
                        if(seen[t.Index]!=stamp && (t.Support&~host)==0 && (t.Support&negative)==t.Negative){
                            seen[t.Index]=stamp;++score;
                        }
                    if(sub==0)break;
                }
            }while(Advance(perm));
            if(score!=0)scores.Add(new KeyValuePair<int,string>(score,p));
        }
        scores.Sort((a,b)=>a.Key!=b.Key ? b.Key.CompareTo(a.Key) : String.CompareOrdinal(a.Value,b.Value));
        foreach(var entry in scores)Console.WriteLine("{0}\t{1}",entry.Value,entry.Key);
    }
    public static void ExactRank(string[] args){new Frontier(6).Exact(args[1],args[2],args[0]=="--exact-children");}
    public void Prune(string candidates)
    {
        var rows=new List<string>(File.ReadAllLines(candidates));
        rows.Sort((a,b)=> {
            int cmp=CountArcs(b).CompareTo(CountArcs(a));
            if(cmp!=0)return cmp;
            // Prefer the prior published certificate in a tie.
            cmp=b.EndsWith("\tprior").CompareTo(a.EndsWith("\tprior"));
            return cmp!=0 ? cmp : String.CompareOrdinal(a,b);
        });
        var index=new List<KeyValuePair<ulong,ulong>>[19683];
        var power=new int[512];
        for(int v=1;v<512;++v)power[v]=3*power[v>>1]+(v&1);
        int[] perm={0,1,2,3,4,5};
        foreach(string line in rows) {
            string[] fields=line.Split('\t'); ulong graph,neg; Decode(fields[0],out graph,out neg);
            int key=power[graph&511]+power[neg&511]; bool covered=false;
            if(index[key]!=null) foreach(var host in index[key]) {
                if ((graph&~host.Key)==0 && (graph&host.Value)==neg) {covered=true;break;}
            }
            if (covered)continue;
            if (!line.EndsWith("\tprior")) Console.WriteLine(String.Join("\t",fields,0,3));
            Array.Sort(perm);
            do {
                ulong g=0,b=0;
                for(int i=0;i<6;++i)for(int j=0;j<6;++j) {
                    ulong bit=1UL<<(6*i+j),img=1UL<<(6*perm[i]+perm[j]);
                    if((graph&bit)!=0)g|=img;
                    if((neg&bit)!=0)b|=img;
                }
                int prefix=(int)(g&511);
                for(int sub=prefix;;sub=(sub-1)&prefix) {
                    int k=power[sub]+power[sub&(int)b];
                    if(index[k]==null)index[k]=new List<KeyValuePair<ulong,ulong>>();
                    index[k].Add(new KeyValuePair<ulong,ulong>(g,b));
                    if(sub==0)break;
                }
            } while(Advance(perm));
        }
    }
    static int CountArcs(string line)
    {
        int count=0;
        for(int i=0;i<41;++i) if(line[i]=='+' || line[i]=='-')++count;
        return count-6;
    }
    static bool Advance(int[] p)
    {
        int i=p.Length-2; while(i>=0 && p[i]>=p[i+1])--i;
        if (i<0) return false;
        int j=p.Length-1; while(p[j]<=p[i])--j;
        int v=p[i];p[i]=p[j];p[j]=v;
        Array.Reverse(p,i+1,p.Length-i-1); return true;
    }
    public static void Keep(string file){new Frontier(6).Prune(file);}
}
class Cover { public static void Main(string[] args){
    if(args[0]=="--prune")Frontier.Keep(args[1]);
    else if(args[0]=="--exact" || args[0]=="--exact-children")Frontier.ExactRank(args);
    else Frontier.Rank(args);
}}

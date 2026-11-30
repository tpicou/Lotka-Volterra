// Reclassify a verified strong-six export when only six-species certificates change.
// Compile with census.cs, Sequential.cs and AnchoredItineraries.cs, /main:CensusUpdate.
using System;
using System.IO;
using System.Collections.Generic;

partial class Census
{
    static int SignedOrbitSize(ulong support,ulong negative)
    {
        Prepare(support,false);
        automorphisms.Clear(); PermuteTies(0,0,0,true);
        int stabilizer=0;
        foreach(var p in automorphisms) if(p.Act(negative)==negative)++stabilizer;
        if(stabilizer==0 || 720%stabilizer!=0)throw new Exception("invalid stabilizer");
        return 720/stabilizer;
    }
    static void LowerObstructions(string strong)
    {
        n=5; BuildPermutations(0,0,0,new int[n]);
        for(int i=0;i<n;++i)ExtendCycle(i,i,1<<i,0);
        fiveCycles.AddRange(cycles);
        foreach(string line in File.ReadLines(strong)){
            if(line.StartsWith("6\t"))break;
            if(!line.StartsWith("5\t"))continue;
            string[] cells=line.Split('\t');
            if((Int32.Parse(cells[3])&1)==0)continue;
            ulong g=Convert.ToUInt64(cells[1],16),neg=Convert.ToUInt64(cells[2],16);
            foreach(var p in allPermutations)negativeStrongFive.Add(SignKey(5,p.Act(g),p.Act(neg)));
        }
        allPermutations.Clear();
    }
    public static void AdditionalSixPositives(string[] args)
    {
        if(args.Length<7)throw new ArgumentException(
            "OLD_STRONG OLD_CENSUS OLD_EDGES DATA_DIR NEW_STRONG NEW_CENSUS NEW_EDGES [VERIFIED_ANCHOR_PAIRS ...]");
        dataDirectory=args[3];
        for(int i=1;i<64;++i)pop[i]=pop[i>>1]+(i&1);
        for(int i=0;i<6;++i)log[1<<i]=i;
        for(int m=1;m<PrefixLimit;++m)prefixSigns[m]=3*prefixSigns[m>>1]+(m&1);
        LowerObstructions(args[0]); n=6; BuildPermutations(0,0,0,new int[n]);
        LoadObstructions(Path.Combine(dataDirectory,"relay-patterns.json"));
        BuildMotifs(); BuildPositiveTemplates();
        var lastSeed=new long[3,2];
        ulong previousSupport=UInt64.MaxValue;
        var additional=new HashSet<ulong>();
        for(int i=7;i<args.Length;++i)
            foreach(string line in File.ReadLines(args[i])){
                if(line=="support_hex\tnegative_hex")continue;
                string[] c=line.Split('\t');
                if(c.Length!=2)throw new Exception("invalid verified anchor pair");
                additional.Add(SignKey(6,Convert.ToUInt64(c[0],16),Convert.ToUInt64(c[1],16)));
            }
        var seen=new HashSet<ulong>();var old=new long[2,128,2];var updated=new long[2,128,2];
        var oldUnknown=new long[31,2];var arcChange=new long[31,3,2];
        using(var writer=new StreamWriter(args[4])){
            foreach(string line in File.ReadLines(args[0])){
                if(!line.StartsWith("6\t")){writer.WriteLine(line);continue;}
                string[] c=line.Split('\t');int before=Int32.Parse(c[3]),after=before;
                ulong g=Convert.ToUInt64(c[1],16),neg=Convert.ToUInt64(c[2],16),key=SignKey(6,g,neg);
                if(!seen.Add(key))throw new Exception("duplicate strong-six representative");
                int orbit=SignedOrbitSize(g,neg),m=0; bool symmetric=true;
                if(g!=previousSupport){PrepareMatching(g,6);previousSupport=g;}
                int robust=0;bool containsLast=false;
                foreach(var motif in matching)if((neg&motif.Support)==motif.Negative){
                    robust|=motif.Kind;
                    if(motif.Template==templates.Count-1)containsLast=true;
                }
                if(((before&55)&~robust)!=0)throw new Exception("prior unrestricted certificate lost");
                if(containsLast){
                    int category=(before&55)!=0 ? 0 : (before&64)!=0 ? 1 : 2;
                    lastSeed[category,0]+=orbit;++lastSeed[category,1];
                }
                after|=robust;
                for(int i=0;i<6;++i){m+=pop[row[i]];if(row[i]!=col[i])symmetric=false;}
                // A strong graph with no long cycle is a bidirected tree.
                int length=(symmetric && m==10) ? 0 : 1;
                twinPairs.Clear();
                for(int a=0;a<6;++a) for(int b=a+1;b<6;++b)
                    if(((col[a]^col[b])&~((1<<a)|(1<<b)))==0)twinPairs.Add(6*a+b);
                if(SynchronyQuotient(neg))after|=64;
                else if((before&64)!=0)throw new Exception("prior synchrony certificate lost");
                bool positive=additional.Remove(key) || before==8 || CataloguedPositive(6,g,neg,key);
                if(positive){
                    if(after!=0 && after!=8)throw new Exception("positive/negative overlap");
                    after=8;
                }
                int from=Outcome(before),to=Outcome(after);
                if(before==0){oldUnknown[m,0]+=orbit;++oldUnknown[m,1];}
                old[length,before,0]+=orbit;++old[length,before,1];
                updated[length,after,0]+=orbit;++updated[length,after,1];
                arcChange[m,from,0]-=orbit;--arcChange[m,from,1];
                arcChange[m,to,0]+=orbit;++arcChange[m,to,1];
                if(after==before)writer.WriteLine(line);
                else{c[3]=after.ToString();writer.WriteLine(String.Join("\t",c));}
            }
        }
        if(additional.Count!=0)throw new Exception("verified pair absent from the strong census");
        // Independently reconstruct every strongly connected cell in the old census.
        using(var writer=new StreamWriter(args[5])){
            foreach(string line in File.ReadLines(args[1])){
                if(!line.StartsWith("6\t6\t")){writer.WriteLine(line);continue;}
                string[] c=line.Split('\t');int l=Int32.Parse(c[2]), k=Int32.Parse(c[3]);
                for(int h=0;h<2;++h){old[l,k,h]-=Int64.Parse(c[4+h]);}
            }
            foreach(long value in old)if(value!=0)throw new Exception("prior strong-six totals disagree");
            for(int l=0;l<2;++l)for(int k=0;k<128;++k)if(updated[l,k,1]!=0)
                writer.WriteLine("6\t6\t{0}\t{1}\t{2}\t{3}",l,k,updated[l,k,0],updated[l,k,1]);
        }
        using(var writer=new StreamWriter(args[6])){
            foreach(string line in File.ReadLines(args[2])){
                if(!line.StartsWith("6\t")){writer.WriteLine(line);continue;}
                string[] c=line.Split('\t');int m=Int32.Parse(c[1]);
                for(int h=0;h<2;++h){
                    if(Int64.Parse(c[8+h])!=oldUnknown[m,h])throw new Exception("prior unresolved edge counts disagree");
                    for(int k=0;k<3;++k){
                        int col=8-2*k+h;
                        long value=Int64.Parse(c[col])+arcChange[m,k,h];
                        if(value<0)throw new Exception("negative edge count");
                        c[col]=value.ToString();
                    }
                }
                writer.WriteLine(String.Join("\t",c));
            }
        }
        Console.WriteLine("Remaining strong-six classes = {0}; labelled matrices = {1}",
            updated[1,0,1],updated[1,0,0]);
        Console.WriteLine("Last seed: {0}",templates[templates.Count-1]);
        for(int i=0;i<3;++i)Console.WriteLine("{0}: {1} classes; {2} labelled",
            new[]{"Earlier unrestricted obstruction","Earlier synchrony only","Newly obstructed"}[i],
            lastSeed[i,1],lastSeed[i,0]);
    }
}
class CensusUpdate {public static void Main(string[] args){Census.AdditionalSixPositives(args);}}

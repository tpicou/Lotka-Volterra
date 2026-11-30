// Compile with AnchoredItineraries.cs and AnchorArithmetic.cs. No third-party libraries are used.
using System;
using System.Collections.Generic;
using System.IO;
using System.IO.Compression;
using System.Linq;
using System.Threading;

public static class AnchorScan
{
    sealed class Input { public int n; public ulong graph,negative; }

    static IEnumerable<Input> Read(TextReader reader)
    {
        string line;
        while((line=reader.ReadLine())!=null) {
            if(line.Trim().Length==0)continue;
            string[] f=line.Split((char[])null,StringSplitOptions.RemoveEmptyEntries);
            if(f[0]=="n" || f[0]=="support_hex")continue;
            if(f.Length!=2 && f.Length!=3 && f.Length!=4)throw new InvalidDataException("Unexpected certificate row.");
            int offset=f.Length==2 ? 0 : 1;
            yield return new Input {n=offset==0 ? 6 : int.Parse(f[0]),
                graph=Convert.ToUInt64(f[offset],16),negative=Convert.ToUInt64(f[offset+1],16)};
        }
    }

    static bool Cycles(Input v, int start, int at, int used, int negatives)
    {
        for(int j=start;j<v.n;j++) {
            ulong edge=1UL<<(6*at+j);if((v.graph&edge)==0)continue;
            int count=negatives+((v.negative&edge)!=0 ? 1 : 0);
            if(j==start){if(count!=1)return false;}
            else if((used&(1<<j))==0 && !Cycles(v,start,j,used|(1<<j),count))return false;
        }
        return true;
    }
    static void Validate(Input v)
    {
        if(v.n<2 || v.n>6 || (v.negative&~v.graph)!=0)throw new InvalidDataException("Invalid signed masks.");
        ulong allowed=0;int[] reached=new int[v.n];
        for(int i=0;i<v.n;i++){
            reached[i]=1<<i;
            for(int j=0;j<v.n;j++)if(i!=j){
                ulong edge=1UL<<(6*i+j);allowed|=edge;if((v.graph&edge)!=0)reached[i]|=1<<j;
            }
        }
        if((v.graph&~allowed)!=0)throw new InvalidDataException("Unexpected diagonal or species.");
        for(int k=0;k<v.n;k++)for(int i=0;i<v.n;i++)if((reached[i]&(1<<k))!=0)reached[i]|=reached[k];
        for(int i=0;i<v.n;i++)if(reached[i]!=(1<<v.n)-1 || !Cycles(v,i,i,1<<i,0))
            throw new InvalidDataException("Input must be one admissible strongly connected component.");
    }

    static TextReader Open(string path)
    {
        Stream stream=File.OpenRead(path);
        if(path.EndsWith(".gz",StringComparison.OrdinalIgnoreCase))stream=new GZipStream(stream,CompressionMode.Decompress);
        return new StreamReader(stream);
    }
    public static int Main(string[] args)
    {
        if(args.Length>=1 && args.Length<=2 && args[0]=="fingerprints"){
            int order=args.Length==2 ? int.Parse(args[1]) : 0;
            foreach(var row in Read(Console.In)){
                Validate(row);
                Console.WriteLine(new AnchorArithmetic(row.n,row.graph,row.negative,order).CoefficientFingerprint());
            }
            return 0;
        }
        if(args.Length<2 || args.Length>3 || (args[0]!="verify" && args[0]!="pure")){
            Console.Error.WriteLine("Usage: AnchorScan verify|pure table.tsv[.gz] [workers], or AnchorScan fingerprints < table.tsv");
            return 2;
        }
        bool arithmetic=args[0]=="verify";
        int workers=args.Length==3 ? int.Parse(args[2]) : 1;
        if(workers<1 || workers>64)throw new ArgumentOutOfRangeException("workers");
        int checkedRows=0;
        using(var input=Open(args[1]))
        using(var local=new ThreadLocal<AnchoredItineraries[]>(()=>new AnchoredItineraries[7])) {
            var passed=Read(input).AsParallel().AsOrdered().WithDegreeOfParallelism(workers).Select(row=>{
                Validate(row);var scan=local.Value[row.n];
                if(scan==null)local.Value[row.n]=scan=new AnchoredItineraries(row.n,row.graph,row.negative,25000);
                else scan.Reset(row.graph,row.negative);
                scan.UseComplementarity=false;
                AnchorArithmetic[] oracle=new AnchorArithmetic[7];
                if(arithmetic){
                    scan.ArithmeticWitness=(anchor,positive,nonpositive,used)=>{
                        if(oracle[0]==null)oracle[0]=new AnchorArithmetic(row.n,row.graph,row.negative);
                        return oracle[0].Excludes(anchor,positive,nonpositive,used);
                    };
                }
                bool ok=scan.Certifies();
                for(int stage=0;!ok && arithmetic && stage<2;stage++){
                    bool linked = stage==1;
                    if(linked) oracle=new AnchorArithmetic[7];
                    scan.Reset(row.graph,row.negative);scan.UseComplementarity=true;
                    scan.ArithmeticWitness=(anchor,positive,nonpositive,used)=>{
                        foreach(int k in new[]{0,6,1,2,4,5,3}){
                            if(oracle[k]==null)oracle[k]=new AnchorArithmetic(row.n,row.graph,row.negative,k,linked);
                            if(oracle[k].Excludes(anchor,positive,nonpositive,used))return true;
                        }
                        return false;
                    };
                    ok=scan.Certifies();
                }
                if(!ok && arithmetic){
                    var normalized=new AnchorArithmetic[9];
                    var expanded=new AnchoredItineraries(row.n,row.graph,row.negative,35000);
                    expanded.UseComplementarity=true;expanded.UseOriginAnchor=true;
                    expanded.ArithmeticWitness=(anchor,positive,nonpositive,used)=>{
                        foreach(int k in new[]{7,0,6,1,2,4,5,3,8}){
                            if(normalized[k]==null)normalized[k]=new AnchorArithmetic(row.n,row.graph,row.negative,k);
                            if(normalized[k].Excludes(anchor,positive,nonpositive,used))return true;
                        }
                        return false;
                    };
                    ok=expanded.Certifies();
                }
                return new {row,ok};
            });
            foreach(var answer in passed){
                if(!answer.ok){
                    Console.Error.WriteLine("Unverified row {0:x} {1:x}",answer.row.graph,answer.row.negative);
                    return 1;
                }
                checkedRows++;
            }
        }
        Console.WriteLine("Verified {0} component certificates.",checkedRows);
        return 0;
    }
}

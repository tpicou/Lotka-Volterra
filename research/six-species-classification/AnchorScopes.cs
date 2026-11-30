// Compile with AnchoredItineraries.cs and AnchorArithmetic.cs.
using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;

public static class AnchorScopes
{
    static string Enumerate(string line, string mode, int limit)
    {
        string[] fields=line.Split((char[])null,StringSplitOptions.RemoveEmptyEntries);
        if (fields.Length!=2) throw new InvalidDataException("Expected two hexadecimal masks.");
        ulong graph=Convert.ToUInt64(fields[0],16), negative=Convert.ToUInt64(fields[1],16);
        var scan=new AnchoredItineraries(6,graph,negative,limit);
        scan.UseComplementarity=true;
        bool envelope=mode.EndsWith("-envelope",StringComparison.Ordinal);
        bool closure=envelope || mode.EndsWith("-closure",StringComparison.Ordinal);
        bool literals=closure || mode.EndsWith("-literals",StringComparison.Ordinal);
        if(literals) mode=mode.Substring(0,mode.IndexOf('-'));
        var arithmetic=new AnchorArithmetic[7];
        int[] gauges=mode=="single" ? new[]{0} : new[]{0,6,1,2,4,5,3};
        if(mode!="sign") {
            scan.ArithmeticWitness=(anchor,positive,nonpositive,used)=>{
                foreach(int k in gauges) {
                    if(arithmetic[k]==null) arithmetic[k]=new AnchorArithmetic(6,graph,negative,k);
                    if(arithmetic[k].Excludes(anchor,positive,nonpositive,used)) return true;
                }
                return false;
            };
        }
        var scopes=new SortedSet<string>(StringComparer.Ordinal);
        bool complete=scan.EnumerateCycleLiterals((scope,highs,lows)=>{
            string s=scope.ToString("x");
            if(literals)
                s+=":"+String.Join("+",highs.Select(v=>v.ToString("x")))+
                   ":"+String.Join("+",lows.Select(v=>v.ToString("x")));
            if(envelope) {
                int carrier=0;
                for(int vertex=1;vertex<63;vertex++)
                    if((scope&(1UL<<vertex))!=0)carrier|=vertex;
                if(carrier!=63) s+=":"+scan.FeasibleSupportEnvelope(scope,highs,lows).ToString("x");
            }
            scopes.Add(s);
        },closure);
        string result=complete ? String.Join(",",scopes) : "LIMIT";
        return graph.ToString("x")+"\t"+negative.ToString("x")+"\t"+result;
    }

    public static int Main(string[] args)
    {
        if (args.Length!=4 || !(from m in new[]{"sign","single","portfolio"}
                                from suffix in new[]{"","-literals","-closure","-envelope"} select m+suffix).Contains(args[0])) {
            Console.Error.WriteLine("Usage: AnchorScopes sign|single|portfolio[-literals|-closure|-envelope] input.tsv workers maxVisits");
            return 2;
        }
        int workers=int.Parse(args[2]), limit=int.Parse(args[3]);
        if (workers<1 || workers>64 || limit<1) throw new ArgumentOutOfRangeException();
        Console.WriteLine("support_hex\tnegative_hex\tcycle_support_masks");
        var input=File.ReadLines(args[1]).Where(s=>s.Trim().Length>0 && !s.StartsWith("support_hex"));
        foreach(string row in input.AsParallel().AsOrdered().WithDegreeOfParallelism(workers)
                                   .Select(s=>Enumerate(s,args[0],limit))) {
            Console.WriteLine(row);
            Console.Out.Flush();
        }
        return 0;
    }
}

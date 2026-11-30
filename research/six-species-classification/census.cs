// Reproduce with a C# 5 or newer compiler. No third-party libraries are used.
// A row is a set of targets of outgoing arcs. Diagonals are implicit and negative.
// Use --strong FILE to export one representative of every admissible strong class.
using System;
using System.Collections.Generic;
using System.IO;
using System.Text.RegularExpressions;

partial class Census
{
    const int Stride = 6;
    static int n;
    static readonly int[] pop = new int[64], log = new int[64];
    static readonly int[] factorial = { 1, 1, 2, 6, 24, 120, 720 };
    static readonly int[] unsignedTotals = { 1, 1, 3, 16, 218, 9608, 1540944 };
    static ulong Arc(int from, int to) { return 1UL << (Stride * from + to); }
    static ulong Low(ulong bits) { return bits & (~bits + 1); }

    class Permutation
    {
        public int[] oldAt;
        public int[] image = new int[64];
        public ulong Act(ulong x)
        {
            ulong result = 0;
            for (int i = 0; i < n; ++i)
                result |= (ulong)image[(x >> (Stride * oldAt[i])) & 63] << (Stride * i);
            return result;
        }
    }
    static readonly Permutation[] permutations = new Permutation[46656];
    static readonly List<Permutation> allPermutations = new List<Permutation>();
    static void BuildPermutations(int i, int mask, int code, int[] order)
    {
        if (i == n) {
            var p = new Permutation { oldAt = (int[])order.Clone() };
            for (int s = 0; s < (1 << n); ++s)
                for (int j = 0; j < n; ++j)
                    if ((s & (1 << order[j])) != 0) p.image[s] |= 1 << j;
            allPermutations.Add(p);
            permutations[code] = p;
            return;
        }
        for (int j = 0; j < n; ++j)
            if ((mask & (1 << j)) == 0) {
                order[i] = j;
                BuildPermutations(i + 1, mask | (1 << j), code * 6 + j, order);
            }
    }

    static readonly int[] row = new int[6], col = new int[6], degree = new int[6];
    static readonly int[] sorted = new int[6], allowed = new int[6];
    static ulong graph, canonical;
    static readonly List<Permutation> automorphisms = new List<Permutation>();
    // Order vertices by a degree invariant, then try every tie permutation.
    static bool Prepare(ulong g, bool requireLastMaximum)
    {
        graph = g;
        for (int i = 0; i < n; ++i) { row[i] = (int)((g >> (Stride * i)) & 63); col[i] = 0; }
        for (int i = 0; i < n; ++i)
            for (int s = row[i]; s != 0; s &= s - 1) col[log[s & -s]] |= 1 << i;
        for (int i = 0; i < n; ++i)
            degree[i] = 49 * pop[row[i]] + 7 * pop[col[i]] + pop[row[i] & col[i]];
        if (requireLastMaximum)
            for (int i = 0; i < n - 1; ++i) if (degree[i] > degree[n - 1]) return false;
        Array.Copy(degree, sorted, n);
        Array.Sort(sorted, 0, n);
        for (int i = 0; i < n; ++i) {
            allowed[i] = 0;
            for (int j = 0; j < n; ++j) if (degree[j] == sorted[i]) allowed[i] |= 1 << j;
        }
        return true;
    }
    static void PermuteTies(int i, int used, int code, bool collectAut)
    {
        if (i == n) {
            var p = permutations[code];
            ulong image = p.Act(graph);
            if (collectAut) { if (image == graph) automorphisms.Add(p); }
            else if (image < canonical) canonical = image;
            return;
        }
        for (int s = allowed[i] & ~used; s != 0; s &= s - 1) {
            int bit = s & -s;
            PermuteTies(i + 1, used | bit, code * 6 + log[bit], collectAut);
        }
    }

    struct Cycle { public ulong Mask; public int Size; }
    static readonly List<Cycle> cycles = new List<Cycle>();
    static readonly ulong[] presentCycles = new ulong[409];
    static int numCycles;
    static void ExtendCycle(int first, int last, int visited, ulong edges)
    {
        if (last != first)
            cycles.Add(new Cycle { Mask = edges | Arc(last, first), Size = pop[visited] });
        for (int j = first + 1; j < n; ++j)
            if ((visited & (1 << j)) == 0)
                ExtendCycle(first, j, visited | (1 << j), edges | Arc(last, j));
    }

    struct Motif { public ulong Support, Negative; public int Kind, Template; }
    // The four matrices in Beldiman--Halanay, section 6, then the six-species
    // example in ../counterexample. Matrix rows are TARGETS (transpose for arcs).
    static readonly string[] patterns = {
        "-++00/--0+0/-0-00/000--/0+00-",
        "-++00/0-++0/-0-00/000--/0+00-",
        "-++00/0-00-/-0--0/00+-0/+000-",
        "-0+00/0-++0/-0-++/0-0-0/00-0-",
        "-++000/--0+00/-0-000/000--0/0000-+/0+000-"
    };
    static readonly List<Motif>[] motifBuckets = new List<Motif>[4096];
    static readonly List<Motif> matching = new List<Motif>();
    static readonly List<string> templates = new List<string>(patterns);
    static readonly List<int> templateKinds = new List<int>(new[] {1,1,1,1,2});
    static void BuildMotifs()
    {
        for (int j = 0; j < motifBuckets.Length; ++j) motifBuckets[j] = new List<Motif>();
        for (int k = 0; k < templates.Count; ++k) {
            var rows = templates[k].Split('/');
            if (rows.Length > n) continue;
            ulong support = 0, negative = 0;
            for (int i = 0; i < rows.Length; ++i)
                for (int j = 0; j < rows.Length; ++j)
                    if (i != j && rows[i][j] != '0') {
                        support |= Arc(j, i);
                        if (rows[i][j] == '-') negative |= Arc(j, i);
                    }
            int vertices = (1 << rows.Length) - 1;
            for (int i = 0; i < rows.Length; ++i) {
                int reached = 1 << i;
                for (int j = 0; j < rows.Length; ++j)
                    for (int v = 0; v < rows.Length; ++v)
                        if ((reached & (1 << v)) != 0) reached |= (int)((support >> (Stride*v)) & 63);
                if (reached != vertices) throw new Exception("motif is not strongly connected");
            }
            foreach (var p in allPermutations) {
                var m = new Motif { Support = p.Act(support), Negative = p.Act(negative),
                                    Kind = templateKinds[k], Template=k };
                motifBuckets[m.Support & 4095].Add(m);
            }
        }
    }

    static readonly int[] blocks = new int[6], predecessors = new int[6];
    static int numBlocks;
    static int LargestComponent()
    {
        int[] reach = (int[])row.Clone();
        for (int i = 0; i < n; ++i) reach[i] |= 1 << i;
        for (int k = 0; k < n; ++k)
            for (int i = 0; i < n; ++i)
                if ((reach[i] & (1 << k)) != 0) reach[i] |= reach[k];
        int largest = 0, visited = 0;
        numBlocks = 0;
        for (int i = 0; i < n; ++i) {
            if ((visited & (1 << i)) != 0) continue;
            int block = 0;
            for (int j = 0; j < n; ++j)
                if ((reach[i] & (1 << j)) != 0 && (reach[j] & (1 << i)) != 0) block |= 1 << j;
            visited |= block;
            blocks[numBlocks++] = block;
            largest = Math.Max(largest, pop[block]);
        }
        return largest;
    }

    static bool FoodChain(int block, ulong negative)
    {
        // For a strong block in food-chain order, every prefix has exactly
        // one outgoing arc to the unused vertices, the positive subdiagonal.
        for (int starts = block; starts != 0; starts &= starts - 1) {
            int current = log[starts & -starts], rest = block ^ (1 << current);
            while (rest != 0) {
                int next = row[current] & rest;
                if (pop[next] != 1 || (negative & Arc(current, log[next])) != 0) break;
                rest ^= next;
                current = log[next];
            }
            if (rest == 0) return true;
        }
        return false;
    }
    static void PositivePaths(int source, int last, int unused, bool odd, ulong negative)
    {
        for (int s = row[last] & unused; s != 0; s &= s - 1) {
            int bit = s & -s, next = log[bit];
            bool newOdd = odd ^ ((negative & Arc(last, next)) != 0);
            if (!newOdd) predecessors[next] |= 1 << source;
            PositivePaths(source, next, unused ^ bit, newOdd, negative);
        }
    }
    static void EffectivePaths(int source, int last, int through, int endpoints,
                               bool odd, ulong negative, ref ulong plus, ref ulong minus)
    {
        // Stop at the next residual vertex. Other interiors can only come
        // from the set of already persistent, eliminated coordinates.
        for (int s = row[last] & (through | endpoints); s != 0; s &= s - 1) {
            int bit = s & -s, next = log[bit];
            bool newOdd = odd ^ ((negative & Arc(last, next)) != 0);
            if ((endpoints & bit) != 0) {
                if (newOdd) minus |= Arc(source, next);
                else plus |= Arc(source, next);
            } else EffectivePaths(source, next, through ^ bit, endpoints,
                                  newOdd, negative, ref plus, ref minus);
        }
    }
    static bool Residual(int block, int remaining, ulong negative)
    {
        int size = pop[remaining];
        if (size > 4) return false;
        ulong plus = 0, minus = 0;
        for (int s = remaining; s != 0; s &= s-1) {
            int bit = s & -s, source = log[bit];
            EffectivePaths(source, source, block ^ remaining, remaining ^ bit,
                           false, negative, ref plus, ref minus);
        }
        foreach (var cycle in cycles) {
            if (cycle.Size > size) break;
            if (size == 3) {
                if (cycle.Size == 3 && (cycle.Mask & minus) == cycle.Mask) return false;
            } else if ((cycle.Mask & (plus | minus)) == cycle.Mask) {
                ulong neg = cycle.Mask & minus;
                if (neg == 0 || (neg & (neg - 1)) != 0 || (neg & plus) != 0) return false;
            }
        }
        return true;
    }
    static bool Peel(int block, int remaining, ulong negative, ref ulong tried)
    {
        if (pop[remaining] <= 2) return true;
        ulong state = 1UL << remaining;
        if ((tried & state) != 0) return false;
        tried |= state;
        if (remaining != block && Residual(block, remaining, negative)) return true;
        // Distinct prefixes may have distinct residual certificates. Explore all
        // valid next species to keep the answer independent of species labels.
        for (int s = remaining; s != 0; s &= s-1) {
            int bit = s & -s;
            if ((predecessors[log[bit]] & remaining) == 0 &&
                Peel(block, remaining ^ bit, negative, ref tried)) return true;
        }
        return false;
    }
    static bool Sequential(int block, ulong negative)
    {
        // The predecessor graph remains fixed while its vertices are removed.
        Array.Clear(predecessors, 0, n);
        for (int s = block; s != 0; s &= s - 1) {
            int bit = s & -s, v = log[bit];
            PositivePaths(v, v, block ^ bit, false, negative);
        }
        ulong tried = 0;
        return Peel(block, block, negative, ref tried);
    }
    static readonly Dictionary<ulong,bool> fiveChecks = new Dictionary<ulong,bool>();
    static readonly HashSet<ulong> uncertifiedStrongFive = new HashSet<ulong>();
    static readonly List<Cycle> fiveCycles=new List<Cycle>();
    static readonly HashSet<ulong> negativeStrongFive=new HashSet<ulong>();
    static readonly List<int> twinPairs=new List<int>();
    static bool SynchronyQuotient(ulong negative)
    {
        foreach(int pair in twinPairs) {
            int a=pair/6, b=pair%6;
            bool agree=true;
            for(int j=0;j<6;++j)
                if(j!=a && j!=b && ((negative&Arc(j,a))!=0)!=((negative&Arc(j,b))!=0)) {agree=false;break;}
            if(!agree)continue;
            ulong plus=0,minus=0;
            int ii=0;
            for(int i=0;i<6;++i) if (i!=b) {
                int jj=0;
                for(int j=0;j<6;++j) if (j!=b) {
                    if (i!=j) {
                        ulong src=Arc(i,j);
                        if(i==a)src|=Arc(b,j);
                        ulong dst=Arc(ii,jj);
                        if((graph&~negative&src)!=0)plus|=dst;
                        if((negative&src)!=0)minus|=dst;
                    }
                    ++jj;
                }
                ++ii;
            }
            // Every possible row-sum sign and magnitude is individually realizable.
            // A violating cycle needs only its own active entries.
            ulong g=plus|minus;
            foreach(var c in fiveCycles)if((c.Mask&g)==c.Mask) {
                ulong need=c.Mask&~plus, possible=c.Mask&minus;
                if(need==0 || (possible&(possible-1))!=0) return true;
            }
            ulong choices=plus&minus;
            for(ulong selected=choices;;selected=(selected-1)&choices) {
                if(negativeStrongFive.Contains(SignKey(5,g,(minus&~choices)|selected)))return true;
                if(selected==0)break;
            }
        }
        return false;
    }
    class PendingAnchor
    {
        public ulong Support, Negative;
        public int Kind, Length, LongCycle, Labelled;
        public bool Positive;
    }
    static readonly List<PendingAnchor> pendingAnchors=new List<PendingAnchor>();
    static int workers=Math.Min(8,Environment.ProcessorCount);
    static void FinishAnchors()
    {
        // The visit-capped oracle always sees the canonical signed representative.
        var options=new System.Threading.Tasks.ParallelOptions {MaxDegreeOfParallelism=workers};
        System.Threading.Tasks.Parallel.For<AnchoredItineraries>(0,pendingAnchors.Count,options,
            ()=>new AnchoredItineraries(6,0,0,25000),
            (index,state,solver)=>{
                var item=pendingAnchors[index];
                solver.Reset(item.Support,item.Negative);
                item.Positive=solver.Certifies();
                return solver;
            }, local=>{});
        foreach(var item in pendingAnchors) {
            int kind=item.Kind;
            if(item.Positive) {
                if(kind!=0)throw new Exception("overlapping anchor and obstruction certificates");
                int l=item.LongCycle, k=item.Length;
                labelled[6,l,0]-=item.Labelled; labelled[6,l,8]+=item.Labelled;
                --unlabelled[6,l,0]; ++unlabelled[6,l,8];
                if(edgeExport!=null) {
                    edgeLabelled[k,0]-=item.Labelled;edgeLabelled[k,2]+=item.Labelled;
                    --edgeClasses[k,0];++edgeClasses[k,2];
                }
                kind=8;
            }
            if(export!=null)export.WriteLine("6\t{0:x}\t{1:x}\t{2}",item.Support,item.Negative,kind);
        }
    }
    static bool ProvenStrongFive(ulong support,ulong negative)
    {
        return !uncertifiedStrongFive.Contains(SignKey(5,support,negative));
    }
    static readonly HashSet<ulong>[] positivePatterns = new HashSet<ulong>[7];
    const int PrefixLimit=512; // Nine fixed arc positions, encoded in base three.
    static readonly int[] prefixSigns=new int[PrefixLimit];
    static readonly List<Motif>[][] closedPrefixes=new List<Motif>[7][];
    static readonly HashSet<ulong> closedLabels=new HashSet<ulong>();
    static string dataDirectory;
    static ulong SignKey(int size, ulong support, ulong negative)
    {
        ulong key = 0;
        for (int i=0; i<size; ++i)
            for (int j=0; j<size; ++j) {
                if (i==j) continue;
                ulong arc = Arc(i,j);
                key <<= 2;
                if ((support & arc)!=0) key |= (negative & arc)!=0 ? 2UL : 1UL;
            }
        return key;
    }
    static void AddPositiveTemplate(string matrix, bool allowSubpatterns)
    {
        string[] rows = matrix.Split('/');
        if (rows.Length != n) return;
        ulong support=0, negative=0;
        for (int i=0; i<n; ++i)
            for (int j=0; j<n; ++j) {
                if (i==j || rows[i][j]=='0') continue;
                support |= Arc(j,i);
                if (rows[i][j]=='-') negative |= Arc(j,i);
            }
        if (!allowSubpatterns) {
            // Six-species blocks queried here always equal the full canonical
            // unsigned support. Store only its signed labellings on that support.
            // A five-species block inside a six-species system can have any labels.
            if (n==6) {
                Prepare(support,false);
                canonical=UInt64.MaxValue;
                PermuteTies(0,0,0,false);
            }
            foreach (var p in allPermutations) {
                ulong g=p.Act(support);
                if (n==5 || g==canonical)
                    positivePatterns[n].Add(SignKey(n,g,p.Act(negative)));
            }
            return;
        }
        foreach (var p in allPermutations) {
            ulong g=p.Act(support), neg=p.Act(negative);
            if (!closedLabels.Add(SignKey(n,g,neg))) continue;
            var host = new Motif { Support=g, Negative=neg };
            int prefix=(int)(g & (PrefixLimit-1));
            for (int retained=prefix; ; retained=(retained-1)&prefix) {
                int key=prefixSigns[retained]+prefixSigns[retained & (int)neg];
                var bucket=closedPrefixes[n][key];
                if (bucket==null) closedPrefixes[n][key]=bucket=new List<Motif>();
                bucket.Add(host);
                if (retained==0) break;
            }
        }
    }
    static bool CataloguedPositive(int size,ulong support,ulong negative,ulong key)
    {
        if (positivePatterns[size].Contains(key)) return true;
        int prefix=prefixSigns[support & (PrefixLimit-1)] + prefixSigns[negative & (PrefixLimit-1)];
        var hosts=closedPrefixes[size][prefix];
        if (hosts!=null)
            foreach (var h in hosts)
                if ((support & ~h.Support)==0 && (support & h.Negative)==negative) return true;
        return false;
    }
    static void BuildPositiveTemplates()
    {
        positivePatterns[n] = new HashSet<ulong>();
        if (n<5) return;
        if (n==6) LoadCanonicalCatalogues();
        closedPrefixes[n]=new List<Motif>[19683];
        closedLabels.Clear();
        string[] signs = File.ReadAllLines(Path.Combine(dataDirectory, "invasion-sign-patterns.tsv"));
        if (signs[0]!="pattern") throw new Exception("sign-graph certificate header");
        for (int i=1; i<signs.Length; ++i) AddPositiveTemplate(signs[i],false);
        foreach (string file in File.ReadAllLines(Path.Combine(dataDirectory,"certificate-tables.txt"))) {
            string[] queries = File.ReadAllLines(Path.Combine(dataDirectory, file));
            bool hasCore = queries[0] == "pattern\tmode\tencoding\tcore";
            if (!hasCore && queries[0]!="pattern\tmode\tencoding") throw new Exception("algebraic certificate header");
            for (int i=1; i<queries.Length; ++i) {
                string[] fields=queries[i].Split('\t');
                if (fields.Length!=(hasCore ? 4 : 3) || (fields[1]!="exact" && fields[1]!="subpatterns"))
                    throw new Exception("unknown algebraic certificate mode");
                AddPositiveTemplate(fields[0],fields[1]=="subpatterns");
            }
        }
    }
    static void LoadCanonicalCatalogues()
    {
        string[] files=File.ReadAllLines(Path.Combine(dataDirectory,"canonical-tables.txt"));
        if(files.Length==0 || files[0]!="table")throw new Exception("canonical table inventory header");
        foreach(string file in new ArraySegment<string>(files,1,files.Length-1)) {
            using(var input=File.OpenRead(Path.Combine(dataDirectory,file)))
            using(Stream unpack=file.EndsWith(".gz",StringComparison.Ordinal)
                ? (Stream)new System.IO.Compression.GZipStream(input,System.IO.Compression.CompressionMode.Decompress)
                : input)
            using(var stream=new StreamReader(unpack)){
                if(stream.ReadLine()!="support_hex\tnegative_hex")throw new Exception("canonical table header");
                ulong previous=UInt64.MaxValue;
                for(string line=stream.ReadLine();line!=null;line=stream.ReadLine()){
                    string[] f=line.Split('\t');
                    if(f.Length!=2)throw new Exception("malformed canonical table");
                    ulong g=Convert.ToUInt64(f[0],16),neg=Convert.ToUInt64(f[1],16);
                    if((neg&~g)!=0)throw new Exception("sign outside support");
                    if(g!=previous){
                        Prepare(g,false);canonical=UInt64.MaxValue;PermuteTies(0,0,0,false);
                        if(canonical!=g)throw new Exception("noncanonical unsigned support");
                        automorphisms.Clear();PermuteTies(0,0,0,true);previous=g;
                    }
                    foreach(var p in automorphisms){
                        ulong image=p.Act(neg);
                        if(image<neg)throw new Exception("noncanonical signs");
                        positivePatterns[6].Add(SignKey(6,g,image));
                    }
                }
            }
        }
    }
    static bool GrowthSignCertificate(int block, ulong negative)
    {
        if (pop[block] == 6)
            return CataloguedPositive(6,graph,negative,SignKey(6,graph,negative)) ||
                   global::Sequential.Certifies(6, graph, negative, ProvenStrongFive);
        // A five-species block can recur with many different acyclic couplings.
        // Compress its ordered vertex set and cache its outcome across embeddings.
        ulong support = 0, signs = 0, key = 0;
        int i = 0;
        for (int a = block; a != 0; a &= a - 1, ++i) {
            int j = 0, from = log[a & -a];
            for (int b = block; b != 0; b &= b - 1, ++j) {
                if (i == j) continue;
                ulong old = Arc(from, log[b & -b]);
                key <<= 2;
                if ((graph & old) != 0) {
                    support |= Arc(i, j);
                    if ((negative & old) != 0) { signs |= Arc(i,j); key |= 2; }
                    else key |= 1;
                }
            }
        }
        bool answer;
        if (!fiveChecks.TryGetValue(key, out answer)) {
            answer = CataloguedPositive(5,support,signs,key) || global::Sequential.Certifies(5, support, signs);
            fiveChecks.Add(key, answer);
        }
        return answer;
    }
    static bool CertifiedPositive(ulong negative)
    {
        if (largest <= 4 || longCycle == 0) return true;
        for (int j = 0; j < numBlocks; ++j) {
            int b = blocks[j];
            // At most one SCC can have size >=5 when n<=6. If it has no
            // long cycle, the other SCCs cannot supply one either.
            if (pop[b] > 4 && !FoodChain(b, negative) && !Sequential(b, negative) &&
                !GrowthSignCertificate(b, negative)) return false;
        }
        return true;
    }

    static ulong free;
    static bool initialized;
    static int largest, longCycle;
    static readonly long[,,] labelled = new long[7,2,128], unlabelled = new long[7,2,128];
    static readonly long[] fixedSums = new long[128], freeChoices = new long[720];
    static TextWriter export, edgeExport;
    static int edgeCount;
    static readonly long[,] edgeLabelled=new long[31,3], edgeClasses=new long[31,3];
    static void InitializeSigningCounts()
    {
        initialized = true;
        largest = LargestComponent();
        twinPairs.Clear();
        if(n==6 && largest==6)
            for(int a=0;a<6;++a) for(int b=a+1;b<6;++b)
                if(((col[a]^col[b]) & ~((1<<a)|(1<<b)))==0)twinPairs.Add(6*a+b);
        automorphisms.Clear();
        PermuteTies(0, 0, 0, true);
        if (automorphisms.Count == 0) throw new Exception("noncanonical support");
        for (int i = 0; i < automorphisms.Count; ++i) {
            ulong remaining = free;
            int orbits = 0;
            while (remaining != 0) {
                ulong edge = Low(remaining);
                ++orbits;
                while ((edge & remaining) != 0) {
                    remaining ^= edge;
                    edge = automorphisms[i].Act(edge);
                }
            }
            freeChoices[i] = 1L << orbits;
        }
        PrepareMatching(graph,largest);
    }
    static void PrepareMatching(ulong support,int largestComponent)
    {
        matching.Clear();
        // Every required motif arc belongs to a cycle in that motif.
        if (largestComponent >= 5) {
            int prefix = (int)(support & 4095);
            for (int s = prefix; ; s = (s - 1) & prefix) {
                foreach (var m in motifBuckets[s])
                    if ((support & m.Support) == m.Support) matching.Add(m);
                if (s == 0) break;
            }
        }
    }
    static void CountSigning(ulong negative)
    {
        if (!initialized) InitializeSigningCounts();
        int kind = 0;
        foreach (var motif in matching)
            if ((negative & motif.Support) == motif.Negative) kind |= motif.Kind;
        if(twinPairs.Count!=0 && SynchronyQuotient(negative))kind|=64;
        if (CertifiedPositive(negative)) {
            if (kind != 0) throw new Exception("overlapping positive/negative certificates");
            kind |= 8;
        }
        // Identity is first since graph rows are already in sorted degree order.
        long contribution=factorial[n] / automorphisms.Count * freeChoices[0];
        labelled[largest,longCycle,kind] += contribution;
        if (edgeExport!=null) edgeLabelled[edgeCount,Outcome(kind)] += contribution;
        bool representative = true;
        int stabilizer=0;
        for (int i = 0; i < automorphisms.Count; ++i) {
            ulong image = i == 0 ? negative : automorphisms[i].Act(negative);
            if (image == negative) { fixedSums[kind] += freeChoices[i]; ++stabilizer; }
            if (image < negative) representative = false;
        }
        if (n==6 && largest==6 && representative && kind!=8)
            pendingAnchors.Add(new PendingAnchor {Support=graph,Negative=negative,Kind=kind,
                LongCycle=longCycle,Length=edgeCount,Labelled=factorial[6]/stabilizer});
        else if (export != null && largest == n && representative)
            export.WriteLine("{0}\t{1:x}\t{2:x}\t{3}", n, graph, negative, kind);
        if (n==5 && largest==5 && kind!=8 && representative)
            foreach (var p in allPermutations) {
                ulong key=SignKey(5,p.Act(graph),p.Act(negative));
                uncertifiedStrongFive.Add(key);
                if ((kind&1)!=0)negativeStrongFive.Add(key);
            }
    }
    // After processing a cycle all its edges have fixed signs. Inconsistent
    // choices terminate immediately. Every complete assignment is reached once.
    static void Assign(int index, ulong negative, ulong positive)
    {
        while (index < numCycles) {
            ulong cycle = presentCycles[index++];
            ulong chosen = cycle & negative;
            if (chosen != 0) {
                if ((chosen & (chosen - 1)) != 0) return;
                positive |= cycle ^ chosen;
            } else {
                ulong possible = cycle & ~positive;
                if (possible == 0) return;
                if ((possible & (possible - 1)) == 0) {
                    negative |= possible;
                    positive |= cycle ^ possible;
                } else {
                    for (ulong s = possible; s != 0; s &= s - 1) {
                        ulong edge = Low(s);
                        Assign(index, negative | edge, positive | (cycle ^ edge));
                    }
                    return;
                }
            }
        }
        CountSigning(negative);
    }
    static void Analyze(ulong g)
    {
        Prepare(g, false);
        edgeCount=0;
        for (int i=0; i<n; ++i) edgeCount+=pop[row[i]];
        numCycles = 0;
        longCycle = 0;
        free = g;
        foreach (var cycle in cycles)
            if ((cycle.Mask & g) == cycle.Mask) {
                presentCycles[numCycles++] = cycle.Mask;
                free &= ~cycle.Mask;
                if (cycle.Size > 2) longCycle = 1;
            }
        initialized = false;
        Array.Clear(fixedSums, 0, fixedSums.Length);
        Assign(0, 0, 0);
        if (initialized)
            for (int kind = 0; kind < fixedSums.Length; ++kind) {
                if (fixedSums[kind] % automorphisms.Count != 0)
                    throw new Exception("Burnside divisibility");
                long count=fixedSums[kind] / automorphisms.Count;
                unlabelled[largest,longCycle,kind] += count;
                if (edgeExport!=null) edgeClasses[edgeCount,Outcome(kind)] += count;
            }
    }

    static int Outcome(int mask) { return mask==0 ? 0 : (mask==8 ? 2 : 1); }
    static void WriteEdgeCounts()
    {
        // Each arc orbit of size k contributes 1 + 2 x^k to the generating
        // polynomial for all ternary patterns fixed by this permutation.
        int maximum=n*(n-1);
        long[] rawLabelled=null, rawFixed=new long[maximum+1];
        ulong arcs=0;
        for (int i=0; i<n; ++i)
            for (int j=0; j<n; ++j) if (j!=i) arcs|=Arc(i,j);
        foreach (var p in allPermutations) {
            var coeff=new long[maximum+1];
            coeff[0]=1;
            ulong remaining=arcs;
            while (remaining!=0) {
                ulong arc=Low(remaining);
                int length=0;
                while ((remaining&arc)!=0) {
                    remaining^=arc;
                    ++length;
                    arc=p.Act(arc);
                }
                for (int k=maximum; k>=length; --k) coeff[k]+=2*coeff[k-length];
            }
            if (rawLabelled==null) rawLabelled=coeff; // First permutation is the identity.
            for (int k=0; k<=maximum; ++k) rawFixed[k]+=coeff[k];
        }
        for (int k=0; k<=maximum; ++k) {
            if (rawFixed[k]%factorial[n]!=0) throw new Exception("arc-count orbit divisibility");
            edgeExport.WriteLine("{0}\t{1}\t{2}\t{3}\t{4}\t{5}\t{6}\t{7}\t{8}\t{9}",
                n,k,rawLabelled[k],rawFixed[k]/factorial[n],edgeLabelled[k,2],edgeClasses[k,2],
                edgeLabelled[k,1],edgeClasses[k,1],edgeLabelled[k,0],edgeClasses[k,0]);
        }
    }

    public static void Main(string[] args)
    {
        int limit = 6;
        string relayFile = "relay-patterns.json";
        for (int i = 0; i < args.Length; ++i) {
            if (args[i] == "--strong") export = new StreamWriter(args[++i]);
            else if (args[i]=="--workers") workers=Int32.Parse(args[++i]);
            else if (args[i] == "--edges") edgeExport = new StreamWriter(args[++i]);
            else if (args[i] == "--relays") relayFile = args[++i];
            else limit = int.Parse(args[i]);
        }
        LoadObstructions(relayFile);
        RunEnumeration(limit);
    }
    static void LoadObstructions(string relayFile)
    {
        dataDirectory=Path.GetDirectoryName(Path.GetFullPath(relayFile));
        foreach (Match match in Regex.Matches(File.ReadAllText(relayFile), "\"([-+0]{6}(?:/[-+0]{6}){5})\""))
        {
            templates.Add(match.Groups[1].Value);
            templateKinds.Add(4);
        }
        if (templates.Count != patterns.Length + 41) throw new Exception("relay template count");
        foreach (string file in new[] {"new-obstructions.tsv","new-obstructions-fast.tsv","terminal-obstructions.tsv"}) {
            string[] additions=File.ReadAllLines(Path.Combine(dataDirectory,file));
            if (additions[0]!="name\tpattern") throw new Exception("new obstruction table header");
            for (int i=1; i<additions.Length; ++i) {
                string[] fields=additions[i].Split('\t');
                if (fields.Length!=2 || !Regex.IsMatch(fields[1],"^[-+0]{6}(/[-+0]{6}){5}$"))
                    throw new Exception("malformed new obstruction");
                templates.Add(fields[1]);
                templateKinds.Add(file=="new-obstructions.tsv" ? 16 : 32);
            }
        }
    }
    static void RunEnumeration(int limit)
    {
        if (limit < 1 || limit > 6) throw new ArgumentOutOfRangeException("size");
        for (int i = 1; i < 64; ++i) pop[i] = pop[i >> 1] + (i & 1);
        for (int i = 0; i < 6; ++i) log[1 << i] = i;
        for (int m=1; m<PrefixLimit; ++m) prefixSigns[m]=3*prefixSigns[m>>1]+(m&1);
        var previous = new HashSet<ulong> { 0 };
        Console.WriteLine("n\tlargest_scc\tlong_cycle\tcertificate_mask\tlabelled\tunlabelled");
        if (export != null) export.WriteLine("n\tsupport_hex\tnegative_hex\tcertificate_mask");
        if (edgeExport!=null) edgeExport.WriteLine("n\tarcs\tall_labelled\tall_classes\tpositive_labelled\tpositive_classes\tobstruction_labelled\tobstruction_classes\tunresolved_labelled\tunresolved_classes");
        for (n = 1; n <= limit; ++n) {
            allPermutations.Clear();
            BuildPermutations(0, 0, 0, new int[n]);
            BuildPositiveTemplates();
            BuildMotifs();
            cycles.Clear();
            for (int i = 0; i < n; ++i) ExtendCycle(i, i, 1 << i, 0);
            cycles.Sort((a, b) => a.Size.CompareTo(b.Size));
            if (n==5) fiveCycles.AddRange(cycles);
            var current = new HashSet<ulong>();
            int extra = n - 1, subsets = 1 << extra;
            ulong[] incoming = new ulong[subsets];
            for (int s = 1; s < subsets; ++s)
                incoming[s] = incoming[s & (s - 1)] | Arc(log[s & -s], extra);
            foreach (ulong smaller in previous)
                for (int i = 0; i < subsets; ++i)
                    for (int j = 0; j < subsets; ++j) {
                        ulong g = smaller | incoming[i] | ((ulong)j << (Stride * extra));
                        // Any graph can lose a maximum-degree-key vertex, and its
                        // remaining induced subgraph occurs in the preceding census.
                        if (!Prepare(g, true)) continue;
                        canonical = ulong.MaxValue;
                        PermuteTies(0, 0, 0, false);
                        current.Add(canonical);
                    }
            if (current.Count != unsignedTotals[n]) throw new Exception("unsigned support count");
            Array.Clear(labelled, 0, labelled.Length);
            Array.Clear(unlabelled, 0, unlabelled.Length);
            Array.Clear(edgeLabelled,0,edgeLabelled.Length);
            Array.Clear(edgeClasses,0,edgeClasses.Length);
            foreach (ulong g in current) Analyze(g);
            if (n==6) FinishAnchors();
            if (edgeExport!=null && n==limit) WriteEdgeCounts();
            for (int s = 1; s <= n; ++s)
                for (int l = 0; l <= 1; ++l)
                    for (int k = 0; k < fixedSums.Length; ++k)
                        if (labelled[s,l,k] != 0)
                            Console.WriteLine("{0}\t{1}\t{2}\t{3}\t{4}\t{5}", n,s,l,k,
                                              labelled[s,l,k],unlabelled[s,l,k]);
            previous = current;
        }
        if (export != null) export.Close();
        if (edgeExport != null) edgeExport.Close();
    }
}

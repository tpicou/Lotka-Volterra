// Independent labelled and unlabelled counts. This algorithm orders the positive subgraph
// rather than generating unsigned digraphs or using graph automorphisms.
using System;
using System.Collections.Generic;

class CycleCheck
{
    struct Cycle { public int Forward, Backward; public bool MultipleBackward; }
    static int n, components, pairs;
    static readonly int[] factorial = { 1, 1, 2, 6, 24, 120, 720 };
    static int[,] edge = new int[6,6];
    static int[] source = new int[15], target = new int[15];
    static int[] pop = new int[1 << 15], log = new int[1 << 15];
    static readonly List<Cycle> cycles = new List<Cycle>();

    static void Paths(int first, int last, int visited, int forward, int backward, int backwardSteps)
    {
        if (last != first && edge[last,first] != 0)
            cycles.Add(new Cycle { Forward = forward, Backward = backward | edge[last,first],
                                   MultipleBackward = backwardSteps != 0 });
        for (int j = first + 1; j < n; ++j)
            if ((visited & (1 << j)) == 0 && edge[last,j] != 0) {
                int bit = edge[last,j];
                Paths(first, j, visited | (1 << j),
                      forward | (last < j ? bit : 0), backward | (last > j ? bit : 0), backwardSteps + (last > j ? 1 : 0));
            }
    }
    static int LinearOrders(int support, int[] incoming, int[] dp)
    {
        Array.Clear(incoming, 0, components);
        for (int s = support; s != 0; s &= s - 1) {
            int e = log[s & -s];
            incoming[target[e]] |= 1 << source[e];
        }
        dp[0] = 1;
        for (int set = 1; set < (1 << components); ++set) {
            int sum = 0;
            for (int s = set; s != 0; s &= s - 1) {
                int bit = s & -s;
                if ((set & incoming[log[bit]]) == 0) sum += dp[set ^ bit];
            }
            dp[set] = sum;
        }
        return dp[(1 << components) - 1];
    }
    static void Compress(int used, int[] table, ref int next)
    {
        for (int s = 1; s < table.Length; ++s) {
            int bit = s & -s;
            if (bit == s && (used & bit) != 0) { table[s] = next; next <<= 1; }
            else table[s] = table[s ^ bit] | ((used & bit) == 0 ? 0 : table[bit]);
        }
    }
    static long[] CountOrder(int[] sizes)
    {
        // These blocks are vertex orbits of a fixed permutation, presented in
        // one topological order of the positive quotient. Within a block every
        // nonempty monochromatic edge orbit would itself contain a forbidden
        // all-positive or all-negative directed cycle. Such arcs must be zero.
        components = sizes.Length;
        var permutation = new int[n];
        var block = new int[n];
        int offset = 0;
        for (int b = 0; b < components; ++b) {
            for (int j = 0; j < sizes[b]; ++j) {
                block[offset+j] = b;
                permutation[offset+j] = offset + (j+1) % sizes[b];
            }
            offset += sizes[b];
        }
        pairs = 0;
        Array.Clear(edge, 0, edge.Length);
        for (int i = 0; i < n; ++i)
            for (int j = i+1; j < n; ++j) {
                if (block[i] == block[j] || edge[i,j] != 0) continue;
                int a = i, b = j, bit = 1 << pairs;
                do {
                    edge[a,b] = edge[b,a] = bit;
                    a = permutation[a];
                    b = permutation[b];
                } while (a != i || b != j);
                source[pairs] = block[i];
                target[pairs++] = block[j];
            }
        cycles.Clear();
        for (int i = 0; i < n; ++i) Paths(i, i, 1 << i, 0, 0, 0);
        int limit = 1 << pairs, all = limit-1;
        var orders = new int[limit];
        var incoming = new int[components];
        var dp = new int[1 << components];
        for (int f = 0; f < limit; ++f) orders[f] = LinearOrders(f, incoming, dp);
        var byOrders = new long[orders[0]+1];
        var forbidden = new int[cycles.Count];
        var single = new int[pairs];
        var low = new int[256];
        var high = new int[128];
        var counts = new int[limit];
        var excluded = new int[limit];
        for (int forward = 0; forward < limit; ++forward) {
            Array.Clear(single, 0, pairs);
            int interacting = 0, numForbidden = 0;
            foreach (var cycle in cycles) {
                if ((forward & cycle.Forward) != cycle.Forward) continue;
                // All backward arcs are negative. Two such arcs on a cycle
                // forbid their joint occurrence independently of forward signs.
                if (cycle.MultipleBackward) {
                    interacting |= cycle.Backward;
                    forbidden[numForbidden++] = cycle.Backward;
                } else {
                    // Exactly one backward arc: its forward path must be positive
                    // on every individual edge to avoid a second negative.
                    for (int s = cycle.Forward; s != 0; s &= s-1)
                        single[log[s & -s]] |= cycle.Backward;
                }
            }
            int length = 1;
            Compress(interacting & 255, low, ref length);
            Compress(interacting >> 8, high, ref length);
            Array.Clear(counts, 0, length);
            for (int i = 0; i < numForbidden; ++i) {
                int s = forbidden[i];
                counts[low[s & 255] | high[s >> 8]] = 1;
            }
            // Upward closure marks every backward set containing a forbidden set.
            for (int bit = 1; bit < length; bit <<= 1)
                for (int b = 0; b < length; b += 2*bit)
                    for (int j = b; j < b+bit; ++j) counts[j+bit] |= counts[j];
            for (int j = 0; j < length; ++j) counts[j] = 1-counts[j];
            // Zeta transform: counts[allow] = number of allowable subsets of allow.
            for (int bit = 1; bit < length; bit <<= 1)
                for (int b = 0; b < length; b += 2*bit)
                    for (int j = b; j < b+bit; ++j) counts[j+bit] += counts[j];
            int negative = 0;
            do {
                if (negative != 0)
                    excluded[negative] = excluded[negative & (negative-1)] | single[log[negative & -negative]];
                int allow = all ^ excluded[negative];
                int index = low[allow & 255] | high[allow >> 8];
                byOrders[orders[forward ^ negative]] += (long)counts[index] << pop[allow & ~interacting];
                // Ascending submasks. Removing the lowest bit refers to an earlier entry.
                negative = (negative-forward) & forward;
            } while (negative != 0);
        }
        return byOrders;
    }

    class FixedType
    {
        public long[] byOrders = new long[721];
        public int permutationsOfType;
    }
    static Dictionary<string,FixedType> types = new Dictionary<string,FixedType>();
    static void Compositions(List<int> order, int remaining)
    {
        if (remaining != 0) {
            for (int s = 1; s <= remaining; ++s) {
                order.Add(s);
                Compositions(order, remaining-s);
                order.RemoveAt(order.Count-1);
            }
            return;
        }
        int[] sizes = order.ToArray();
        int[] repetitions = new int[n+1];
        foreach (int size in sizes) ++repetitions[size];
        string signature = String.Join(",", repetitions);
        int multiplicity = 1, symmetry = 1;
        for (int size = 1; size <= n; ++size) {
            multiplicity *= factorial[repetitions[size]];
            for (int j = 0; j < repetitions[size]; ++j) symmetry *= size;
        }
        FixedType type;
        if (!types.TryGetValue(signature, out type)) {
            type = new FixedType { permutationsOfType = factorial[n] / (multiplicity*symmetry) };
            types[signature] = type;
        }
        // Distinguishing equal-sized blocks gives this many topological orders
        // for each sequence of block sizes. Each fixed graph will be counted
        // once for each linear extension of its positive quotient.
        long[] counts = CountOrder(sizes);
        for (int l = 1; l < counts.Length; ++l)
            type.byOrders[l] += multiplicity * counts[l];
    }
    public static void Main()
    {
        for (int i = 1; i < pop.Length; ++i) pop[i] = pop[i >> 1] + (i & 1);
        for (int i = 0; i < 15; ++i) log[1 << i] = i;
        Console.WriteLine("n\tlabelled\tunlabelled");
        for (n = 1; n <= 6; ++n) {
            types.Clear();
            Compositions(new List<int>(), n);
            var identityType = new int[n+1];
            identityType[1] = n;
            string identity = String.Join(",", identityType);
            long fixedSum = 0, labelled = 0;
            foreach (var entry in types) {
                long count = 0;
                for (int l = 1; l < entry.Value.byOrders.Length; ++l) {
                    long weighted = entry.Value.byOrders[l];
                    if (weighted % l != 0) throw new Exception("nonintegral order correction");
                    count += weighted / l;
                }
                if (entry.Key == identity) labelled = count;
                fixedSum += count * entry.Value.permutationsOfType;
            }
            if (fixedSum % factorial[n] != 0) throw new Exception("Burnside divisibility");
            Console.WriteLine("{0}\t{1}\t{2}", n, labelled, fixedSum / factorial[n]);
        }
    }
}

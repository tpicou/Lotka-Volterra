// Compute maximal admissible strongly connected graphs avoiding the listed
// obstructions. Input: TSV emitted by census.cs --strong. Output: signed matrices.
using System;
using System.IO;
using System.Collections.Generic;

partial class Frontier
{
    readonly int n;
    readonly int[,] arcs = new int[6,6];
    readonly int[] signature = new int[6], sorted = new int[6], order = new int[6];
    ulong least;

    Frontier(int size) { n = size; }

    void PermuteTies(int index, int used)
    {
        if (index == n) {
            ulong code = 0;
            for (int j = 0; j < n; j++)
                for (int k = 0; k < n; k++)
                    if (k != j) code = (code << 2) | (uint)arcs[order[j], order[k]];
            least = Math.Min(least, code);
            return;
        }
        for (int v = 0; v < n; v++) {
            int bit = 1 << v;
            if ((used & bit) != 0 || signature[v] != sorted[index]) continue;
            order[index] = v;
            PermuteTies(index + 1, used | bit);
        }
    }

    ulong Canonical()
    {
        Array.Copy(signature, sorted, n);
        Array.Sort(sorted, 0, n);
        least = ulong.MaxValue;
        PermuteTies(0, 0);
        return least;
    }

    // The four base-six digits count positive/negative outgoing/incoming arcs.
    void Change(int i, int j, int sign, int delta)
    {
        signature[i] += delta * (sign == 1 ? 1 : 6);
        signature[j] += delta * (sign == 1 ? 36 : 216);
        arcs[i,j] = delta > 0 ? sign : 0;
    }

    string Pattern(ulong code)
    {
        var rows = new char[n][];
        for (int i = 0; i < n; i++) {
            rows[i] = new char[n];
            rows[i][i] = '-';
        }
        for (int i = n-1; i >= 0; i--)
            for (int j = n-1; j >= 0; j--) {
                if (i == j) continue;
                rows[j][i] = "0+-"[(int)(code & 3)];
                code >>= 2;
            }
        return String.Join("/", Array.ConvertAll(rows, row => new string(row)));
    }

    void Run(string input, int obstructionBits)
    {
        var signed = new HashSet<ulong>();
        var children = new HashSet<ulong>();
        string prefix = n.ToString() + "\t";
        foreach (string line in File.ReadLines(input)) {
            if (!line.StartsWith(prefix)) continue;
            string[] fields = line.Split('\t');
            if ((Int32.Parse(fields[3]) & obstructionBits) != 0) continue;
            ulong graph = Convert.ToUInt64(fields[1], 16);
            ulong negative = Convert.ToUInt64(fields[2], 16);
            Array.Clear(arcs, 0, arcs.Length);
            Array.Clear(signature, 0, n);
            for (int i = 0; i < n; i++)
                for (int j = 0; j < n; j++) {
                    ulong bit = 1UL << (6*i+j);
                    if ((graph & bit) != 0) Change(i,j,(negative & bit) == 0 ? 1 : 2,1);
                }
            if (!signed.Add(Canonical())) throw new Exception("Duplicate signed representative");
            for (int i = 0; i < n; i++)
                for (int j = 0; j < n; j++) {
                    int sign = arcs[i,j];
                    if (sign == 0) continue;
                    int outDegree = signature[i] % 6 + (signature[i] / 6) % 6;
                    int inDegree = (signature[j] / 36) % 6 + signature[j] / 216;
                    if (outDegree == 1 || inDegree == 1) continue;
                    Change(i,j,sign,-1);
                    children.Add(Canonical());
                    Change(i,j,sign,1);
                }
        }
        var maximal = new List<string>();
        foreach (ulong key in signed)
            if (!children.Contains(key)) maximal.Add(Pattern(key));
        maximal.Sort(StringComparer.Ordinal);
        foreach (string pattern in maximal) Console.WriteLine(pattern);
    }

    public static void Main(string[] args)
    {
        if (args.Length < 2 || args.Length > 3 ||
            (args.Length == 3 && args[2] != "--relay-baseline"))
            throw new ArgumentException("Usage: frontier STRONG.tsv SIZE [--relay-baseline]");
        int n = Int32.Parse(args[1]);
        if (n < 2 || n > 6) throw new ArgumentOutOfRangeException("SIZE");
        // The optional baseline excludes only the four original motifs and relays.
        new Frontier(n).Run(args[0], args.Length==3 ? 7 : 55);
    }
}

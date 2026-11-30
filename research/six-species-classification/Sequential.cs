// Growth-sign and matching certificate on a single admissible strong component.
// Vertex i -> vertex j uses bit 6*i+j, consistently with census.cs.
using System;

public sealed class Sequential
{
    readonly int n, full;
    readonly ulong support, negative;
    readonly int[,] plus, minus;
    readonly int[] need, unharmed, gain, count;
    readonly bool[] terminal;
    readonly ulong[] containing, contexts;
    readonly int[] memo;
    readonly int[,] incomingPlus,incomingMinus;
    readonly ulong[,] excluding;
    readonly int[] negativeKnown,assumedNonpositive,activeBasis;
    readonly ulong[] blockers;
    ulong certain;
    readonly Func<ulong,ulong,bool> certifiedStrongFive;

    public static bool Certifies(int n, ulong support, ulong negative,
                                 Func<ulong,ulong,bool> certifiedStrongFive=null)
    {
        if (n < 1 || n > 6) throw new ArgumentOutOfRangeException("n");
        if (n <= 4) return true; // Admissibility is a precondition.
        return new Sequential(n, support, negative, certifiedStrongFive).Verify();
    }

    Sequential(int n, ulong support, ulong negative, Func<ulong,ulong,bool> certifiedStrongFive)
    {
        this.n = n;
        this.support = support;
        this.negative = negative;
        this.certifiedStrongFive = certifiedStrongFive;
        full = (1 << n) - 1;
        plus = new int[full + 1, n];
        minus = new int[full + 1, n];
        need = new int[full + 1];
        unharmed = new int[full + 1];
        gain = new int[full + 1];
        count = new int[full + 1];
        terminal = new bool[full + 1];
        containing = new ulong[full + 1];
        contexts = new ulong[n];
        memo = new int[full + 1];
        incomingPlus=new int[full+1,n]; incomingMinus=new int[full+1,n];
        excluding=new ulong[full+1,n];
        negativeKnown=new int[full+1]; assumedNonpositive=new int[full+1];
        activeBasis=new int[n]; blockers=new ulong[n];
        for (int i = 0; i < n; ++i) Paths(i, i, 1 << i, false);
        // A path through I also occurs in every larger allowed interior set.
        for (int i = 0; i < n; ++i)
            for (int s = 0; s <= full; ++s) {
                int bit = 1 << i;
                if ((s & bit) == 0) continue;
                for (int j = 0; j < n; ++j) {
                    plus[s, j] |= plus[s ^ bit, j];
                    minus[s, j] |= minus[s ^ bit, j];
                }
            }
        for (int s = 0; s <= full; ++s) {
            if (s > 0) count[s] = count[s >> 1] + (s & 1);
            int pos = 0, neg = 0;
            for (int i = 0; i < n; ++i)
                if ((s & (1 << i)) != 0) {
                    pos |= plus[0, i];
                    neg |= minus[0, i];
                }
            need[s] = s & ~pos;
            negativeKnown[s]=full&~(s|pos);
            for (int i=0;i<n;++i) for(int j=0;j<n;++j) {
                if ((plus[s,i] & (1<<j))!=0) incomingPlus[s,j]|=1<<i;
                if ((minus[s,i] & (1<<j))!=0) incomingMinus[s,j]|=1<<i;
            }
            unharmed[s] = full & ~s & ~neg;
            for (int i = 0; i < n; ++i) {
                int bit = 1 << i;
                if ((s & bit) != 0) continue;
                bool bad = false;
                for (int k = 0; k < n && !bad; ++k)
                    if (k != i && (s & (1 << k)) == 0)
                        bad = (plus[s, k] & bit) != 0;
                if (!bad) gain[s] |= bit;
            }
            for (int t = s; t <= full; t = (t + 1) | s)
                containing[s] |= 1UL << t;
            terminal[s] = Terminal(s, n - count[s]);
        }
    }

    void Paths(int start, int from, int seen, bool neg)
    {
        for (int j = 0; j < n; ++j) {
            int bit = 1 << j;
            ulong edge = 1UL << (6 * from + j);
            if ((seen & bit) != 0 || (support & edge) == 0) continue;
            bool sign = neg ^ ((negative & edge) != 0);
            int interior = seen ^ (1 << start);
            if (sign) minus[interior, start] |= bit;
            else plus[interior, start] |= bit;
            Paths(start, j, seen | bit, sign);
        }
    }

    bool BadCycle(int prefix, int start, int from, int seen, int minNeg, int maxNeg)
    {
        for (int j = start; j < n; ++j) {
            int bit = 1 << j;
            if ((prefix & bit) != 0) continue;
            bool pos = (plus[prefix, from] & bit) != 0;
            bool neg = (minus[prefix, from] & bit) != 0;
            if (!pos && !neg) continue;
            int lo = minNeg + (pos ? 0 : 1), hi = maxNeg + (neg ? 1 : 0);
            if (j == start && from != start && (lo != 1 || hi != 1)) return true;
            if ((seen & bit) == 0 && BadCycle(prefix, start, j, seen | bit, lo, hi))
                return true;
        }
        return false;
    }

    bool Terminal(int prefix, int size)
    {
        if (size <= 2) return true;
        if (size > 5 || (size==5 && (prefix==0 || certifiedStrongFive==null))) return false;
        if (size == 3) {
            int rem = full ^ prefix;
            bool triangle = false;
            for (int i = 0; i < n; ++i)
                if ((rem & (1 << i)) != 0)
                    for (int j = 0; j < n; ++j)
                        if (j != i && (rem & minus[prefix, i] & (1 << j)) != 0)
                            for (int k = 0; k < n; ++k)
                                if (k != i && k != j && (rem & minus[prefix, j] & (1 << k)) != 0 &&
                                    (minus[prefix, k] & (1 << i)) != 0) triangle = true;
            if (!triangle) return true;
        }
        for (int i = 0; i < n; ++i)
            if ((prefix & (1 << i)) == 0 && BadCycle(prefix, i, i, 1 << i, 0, 0))
                return false;
        if (size!=5) return true;
        // A single vertex of a strongly connected six-graph was eliminated.
        // Its residual graph is strong: paths compress through the eliminated
        // vertex, and the above cycle test forbids ambiguous signs on any arc.
        ulong g=0, signs=0;
        int source=0;
        for (int i=0; i<n; ++i) if ((prefix & (1<<i))==0) {
            int target=0;
            for (int j=0; j<n; ++j) if ((prefix & (1<<j))==0) {
                int bit=1<<j;
                if (i!=j && ((plus[prefix,i]|minus[prefix,i])&bit)!=0) {
                    if ((plus[prefix,i]&minus[prefix,i]&bit)!=0) return false;
                    ulong arc=1UL<<(6*source+target);
                    g|=arc;
                    if ((minus[prefix,i]&bit)!=0) signs|=arc;
                }
                ++target;
            }
            ++source;
        }
        return certifiedStrongFive(g,signs);
    }

    // If both S and T are feasible, i in T\S has positive invasion at S when
    // every term in lambda_i(S)-lambda_i(T) is nonnegative; the diagonal
    // contribution is strictly positive. Precompute conflicts on demand.
    ulong IncompatibleSupports(int s,int i)
    {
        ulong known=excluding[s,i];
        if (known!=0) return known;
        int bit=1<<i;
        for (int t=0; t<=full; ++t) {
            if ((t & bit)==0) continue;
            int h=s&t;
            if (((t & ~s) & incomingPlus[h,i])==0 && ((s & ~t) & incomingMinus[h,i])==0)
                known |= 1UL<<t;
        }
        excluding[s,i]=known;
        return known;
    }
    bool CanBlockAll(int choices,int prefix,ulong selected,ulong excluded,int level)
    {
        if (choices==0) return true;
        int chosen=-1, smallest=65;
        ulong candidates=0;
        for (int v=0; v<n; ++v) {
            if ((choices & (1<<v))==0) continue;
            ulong viable=blockers[v] & containing[prefix] & ~excluded;
            int size=0;
            for (ulong w=viable; w!=0 && size<smallest; w&=w-1) ++size;
            if (size==0) return false;
            if (size<smallest) { smallest=size; candidates=viable; chosen=v; }
        }
        int bit=1<<chosen;
        for (int s=0; s<full; ++s) {
            ulong current=1UL<<s;
            if ((candidates&current)==0) continue;
            ulong rejects=IncompatibleSupports(s,chosen);
            if ((selected & rejects)!=0) continue;
            int old=assumedNonpositive[s];
            assumedNonpositive[s]|=bit;
            bool conflict=false;
            for (int j=0; j<level && !conflict; ++j) {
                int t=activeBasis[j];
                if (s!=t && ((s & ~t) & ~assumedNonpositive[t])==0 &&
                    ((t & ~s) & ~assumedNonpositive[s])==0) conflict=true;
            }
            activeBasis[level]=s;
            bool possible=!conflict && CanBlockAll(choices^bit,prefix,selected|current,
                                                    excluded|rejects,level+1);
            assumedNonpositive[s]=old;
            if (possible) return true;
        }
        return false;
    }
    bool Verify()
    {
        for (int growers = 1; growers <= full; ++growers) {
            if ((need[full] & ~growers) != 0) continue;
            Array.Clear(contexts, 0, contexts.Length);
            Array.Clear(blockers,0,blockers.Length);
            Array.Clear(memo, 0, memo.Length);
            certain=1UL | (1UL<<full);
            for (int i=0;i<n;++i)
                if ((growers&(1<<i))!=0) certain |= 1UL<<(1<<i);
            for (int s = 0; s < full; ++s) {
                assumedNonpositive[s]=negativeKnown[s]&~growers;
                if ((need[s] & ~growers) != 0) continue;
                int missing = full & ~(s | gain[s] | (growers & unharmed[s]));
                for (int i = 0; i < n; ++i)
                    if ((missing & (1 << i)) != 0) {
                        contexts[i] |= 1UL << (s | (1 << i));
                        blockers[i] |= 1UL << s;
                    }
            }
            if (!CanFinish(0)) return false;
        }
        return true;
    }

    bool CanFinish(int prefix)
    {
        if (terminal[prefix]) return true;
        if (memo[prefix] != 0) return memo[prefix] > 0;
        int choices = 0;
        for (int i = 0; i < n; ++i) {
            int bit = 1 << i;
            if ((prefix & bit) != 0 || !CanFinish(prefix | bit)) continue;
            if ((contexts[i] & containing[prefix]) == 0) {
                memo[prefix] = 1;
                return true;
            }
            choices |= bit;
        }
        // Hall's theorem. A deficit forces one candidate to have no actual blocker.
        for (int subset = choices; subset > 0; subset = (subset - 1) & choices) {
            ulong union = 0;
            for (int i = 0; i < n; ++i)
                if ((subset & (1 << i)) != 0) union |= contexts[i];
            union &= containing[prefix];
            for (int k = 0; k < count[subset]; ++k) {
                if (union == 0) {
                    memo[prefix] = 1;
                    return true;
                }
                union &= union - 1;
            }
        }
        bool blocked=CanBlockAll(choices,prefix,certain,0,0);
        memo[prefix] = blocked ? -1 : 1;
        return !blocked;
    }
}

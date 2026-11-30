"""Linear comparison constraints shared by a positive gain and all its scaled differences."""
from itertools import combinations


def add_log_scales(rows, nodes, vertices, barycenter, x, scaled, term, lines):
    def require(expression):
        lines.append(term("assert",expression))

    def variable(name):
        lines.append(term("declare-const",name,"Real"))
        return name

    def absolute(name, difference):
        lines.append(term("define-fun",name,"()","Real",
                          term("ite",term(">=",difference,"0"),difference,term("-",difference))))
        return name

    def comparisons(entries, shifted):
        # (value,log) pairs admit the indicated actual logarithms. At zero a
        # difference has no log witness, and comparisons involving it are omitted.
        for (u,lu),(v,lv) in combinations(entries,2):
            for step in ((-1,0,1) if shifted else (0,)):
                left = term("*","2",u) if step == 1 else u
                right = term("*","2",v) if step == -1 else v
                logleft = term("+",lu,"1") if step == 1 else lu
                logright = term("+",lv,"1") if step == -1 else lv
                for op in ("<",">"):
                    comparison = term("=",term(op,left,right),term(op,logleft,logright))
                    if not shifted:
                        comparison = term("=>",term("and",term(">",u,"0"),term(">",v,"0")),comparison)
                    require(comparison)

    logx = {(j,s):variable(f"e{j}_{s}") for j in range(6) for s in nodes if x[j,s] != "0"}
    gains = {(i,j):("0" if i == j else variable(f"k{i}_{j}"))
             for i,row in enumerate(rows) for j,sign in enumerate(row) if sign != "0"}
    for s in nodes:
        for i,row in enumerate(rows):
            entries = [(scaled[i,j,s],term("+",logx[j,s],gains[i,j]))
                       for j,sign in enumerate(row) if sign != "0" and (j,s) in logx]
            comparisons(entries,True)
        comparisons([(x[j,s],logx[j,s]) for j in range(6) if (j,s) in logx],True)
    for j in range(6):
        comparisons([(x[j,s],logx[j,s]) for s in nodes if (j,s) in logx],True)

    pairs = list(combinations((*vertices,barycenter),2))
    distances, logdiff = {}, {}
    for s,t in pairs:
        live = [j for j in range(6) if x[j,s] != x[j,t]]
        for j in live:
            distances[j,s,t] = absolute(f"d{j}_{s}_{t}",term("-",x[j,s],x[j,t]))
            if x[j,t] == "0":
                logdiff[j,s,t] = logx[j,s]
            elif x[j,s] == "0":
                logdiff[j,s,t] = logx[j,t]
            else:
                logdiff[j,s,t] = variable(f"ld{j}_{s}_{t}")
        for i,row in enumerate(rows):
            entries = []
            for j in live:
                if row[j] == "0":
                    continue
                value = distances[j,s,t] if i == j else absolute(
                    f"du{i}_{j}_{s}_{t}",term("-",scaled[i,j,s],scaled[i,j,t]))
                entries.append((value,term("+",logdiff[j,s,t],gains[i,j])))
            comparisons(entries,False)
        comparisons([(distances[j,s,t],logdiff[j,s,t]) for j in live],False)
    for j in range(6):
        coordinates = [(x[j,s],logx[j,s]) for s in (*vertices,barycenter) if (j,s) in logx]
        differences = [(distances[j,s,t],logdiff[j,s,t]) for s,t in pairs if (j,s,t) in distances]
        comparisons([*coordinates,*differences],False)

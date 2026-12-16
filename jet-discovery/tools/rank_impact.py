"""Regenerate current reports from measured bounds, independently of the signed publication."""
from collections import Counter, defaultdict
from decimal import Decimal as D
from io import StringIO
from measure_impact import DATA, OUT, read, require
from pathlib import Path
from statistics import median
import argparse
import csv
import hashlib
import json
import re

REPORT = DATA.parent
EXP = DATA/"corpus-expansion"
CAP = 4000050
SCOPE = {"full_spend_condition":"native_full_spend", "full_bounded_verifier":"native_full_verifier",
         "arithmetic_or_hash_kernel":"kernel", "protocol_component":"protocol_component"}
BLS = ["followup-bls12381-fp2-multiply", "followup-bls12381-miller-double-step",
       "followup-eip2537-bls12381-g1add"]
EXTRA = {
    "bip340-batch-verification-4": ("native_full_verifier", EXP/"bip340-batch-smoke.txt"),
    "rsa-pss-2048-full": ("native_full_verifier", EXP/"rsa-pss-2048-measure.txt"),
    "falcon-512-verify-core": ("protocol_component", EXP/"falcon-512-core-smoke.txt"),
    "app-bolt3-shachain-justice-client": ("client", EXP/"bolt3-justice-smoke.txt"),
    "followup-frost-secp256k1-transcript": ("native_full_verifier", DATA/"followup-frost-transcript.txt"),
}
BN = {op:"followup-eip196-bn254-"+op for op in ("ecadd","ecmul")}


def budget(p, w):
    sizes = ((int(p)+7)//8, (int(w)+7)//8, 32, 33)
    return min(CAP, 51+sum(n+(1 if n<253 else 3 if n<=65535 else 5) for n in sizes))


def inputs():
    """Bind each source program to its scope, counting unit, and independent controls."""
    programs = {}

    def add(i, source, scope, cost=None, group=None, bits=None, role="score"):
        require(i not in programs, i)
        fixed = budget(*bits) if bits and scope not in ("client","observed_port") else None
        programs[i] = dict(source=source, scope=scope, group=group or i, role=role,
                           control=int(cost) if cost is not None else None, budget=fixed)

    classes = json.loads((DATA/"corpus-classification.json").read_text())
    for r in read(DATA/"corpus-results.tsv"):
        i = r["id"]
        c = classes[i]
        scope = "client" if c.get("execution_context")=="client_mode" else SCOPE[c["kind"]]
        # Align the old plain Fp control with the cheapest bare field routes below.
        add(i,"original",scope,r["cost_mwu"],c["count_group"],(r["program_bits"],r["witness_bits"]),
            "probe" if i=="eprint-bn254-fp-multiply" else "score")
    observed = read(DATA/"observed-simf-measure.tsv")
    catalogue = read(DATA/"observed-simf-inventory.tsv")
    def port(r):
        return "simf/"+r["repo"]+"/"+r["path"]
    require({port(r) for r in catalogue if r["status"]=="compiled" and not r["dup_of"]} ==
            {port(r) for r in observed}, "observed CMR coverage")
    for r in observed:
        require(r["cmr_ok"].startswith("True"), port(r))
        add(port(r),"SimplicityHL","observed_port",r["bitcoin_mwu"])
    for i,(scope,path) in EXTRA.items():
        text = path.read_text()
        cost = re.search(r"^(?:batch |program )?cost_mwu=(\d+)", text,re.M)[1]
        bits = re.search(r"^(?:batch |program )?program_bits=(\d+) witness_bits=(\d+)",text,re.M).groups()
        add(i,"crypto/client",scope,cost,bits=bits)
    for op,i in BN.items():
        file = "ecadd" if op=="ecadd" else "ecmul-shard0"
        m = re.search(i+r" cost_mwu=(\d+) program_bits=(\d+) witness_bits=(\d+)",
                      (DATA/f"followup-bn254-{file}.txt").read_text())
        add(i,"BN254","protocol_component",m[1],bits=m.groups()[1:])
        cost = re.search("plain-"+op+r" cost_mwu=(\d+)",(DATA/"followup-bn254-plain-whatif.txt").read_text())[1]
        add("plain-"+op,"BN254","protocol_component",cost,i)
    pairs = (DATA/"followup-bn254-pairing-vectors-results.txt").read_text()
    for count,name in [(0,"empty_data"),(1,"one_point"),(2,"jeff1"),(3,"jeff4"),(10,"ten_point_match_1")]:
        cost = re.search("^"+name+r" .*?cost_mwu=(\d+)",pairs,re.M)[1]
        add(f"bn254-pairing-{count}","BN254","native_full_verifier",cost,"bn254-pairing",
            role="score" if count==1 else "scale")
    for name,cost in re.findall(r"^(unit-\w+) +OK .*exact_cost_mwu=(\d+)",
                                (DATA/"followup-bn254-pairing-units.txt").read_text(),re.M):
        add(name,"BN254","kernel",cost,role="probe")
    text = (DATA/"followup-zk-kernels.txt").read_text()
    for i,cost,p,w in re.findall(r"^(\S+) cost_mwu=(\d+) program_bits=(\d+) witness_bits=(\d+)",text,re.M):
        scope = "protocol_component" if i in BLS[1:] else "kernel"
        add(i,"field",scope,cost,bits=(p,w),
            role="score" if i in BLS else "probe")
        if i in BLS:
            for variant in ("Param","Specific"):
                add(i+"-"+variant,"field",scope,group=i)
    routes = read(DATA/"followup-zk-routes.tsv")
    for kernel,form in sorted({(r["kernel"],r["form"]) for r in routes}):
        costs = [r["mwu"] for r in routes if (r["kernel"],r["form"],r["route"])==(kernel,form,"existing")]
        role = "probe" if kernel in ("bls-fp2-mul","bls-miller-double-step","bls-g1add-eip2537") else "score"
        add("bare/"+kernel+"/"+form,"field","kernel",costs[0] if costs else None,kernel,role=role)
    # The smoke tests subtract an empty witness wrapper. The extra comp
    # charges 100 mWU plus twice the input width and the output width. Measure the bare arrow here.
    for file in ("gf-kernels","bech32-kernel"):
        for name,cost in re.findall(r"^((?:gf|bech32)\w+) cost_mwu=(\d+)",(EXP/(file+"-smoke.txt")).read_text(),re.M):
            width = 32 if name.startswith("bech32") else 8 if name.startswith("gf256") else 4
            add(name,"crypto/client","kernel",int(cost)-100-(7 if "_acc" in name else 5)*width,name.removesuffix("_table"))
    for n in (1024,2048):
        m = re.search(f"modmul_{n}_mwu\\s+(\\d+)",(DATA/"followup-vts-modmul-cost.tsv").read_text())
        add("vts-modmul-"+str(n),"RSA/VTS","kernel",m[1])
    hinted = re.search(r"one_hinted_modmul cost_mwu=(\d+)",(EXP/"rsa-pss-2048-measure.txt").read_text())
    add("rsa-hinted-modmul","RSA/VTS","kernel",hinted[1])
    return programs


def load():
    policy = json.loads((OUT/"policy.json").read_text())
    rule = policy["candidates"]
    prices = {r["candidate"]:int(r["mwu"]) for r in read(OUT/"prices.tsv")}
    programs = inputs()
    rows = read(OUT/"measurements.tsv")
    require(len(rows)==len(programs)==305 and {r["program"] for r in rows}==set(programs), "coverage")
    require(set(rule)==set(prices)==set(list(rows[0])[4:]) and len(rule)==40, "candidate coverage")
    archived = {(r["program"],r["candidate"]):r for r in read(DATA/"candidate-impact.tsv")}
    old = {r["candidate"]:int(r["cost_mwu_estimate"]) for r in read(DATA/"candidate-prices.tsv")}
    require(len(old)==23 and set(old)<=set(prices), "missing original candidate")
    control = {r["id"]:r for r in read(DATA/"corpus-results.tsv")}
    screen = {r["program"]:r for r in read(OUT/"screen.tsv")}
    require(len(archived)==157*23, "incomplete original matrix")
    cells = {}
    for row in rows:
        i = row["program"]
        p = programs[i]
        base = int(row["native_mwu"])
        require(p["control"] in (None,base), f"{i}: {base} != {p['control']}")
        p.update(base=base,combined=int(row["combined_mwu"]),measurement=row["source"])
        if row["source"]=="checkpoint":
            require(i in screen and not screen[i]["affected_hits"] and i in control,i)
            require(p["combined"]==int(control[i]["whatif_mwu"]),i)
            require(all(row[n]=="-" for n in prices if n not in old or old[n]!=prices[n]),i)
        else:
            require(row["source"]=="overlay",i)
        for n in rule:
            cost,hits,sites = (base,0,0) if row[n]=="-" else map(int,row[n].split(","))
            require(cost>0 and hits>=0 and sites>=0 and (sites or (base==cost and not hits)),(i,n))
            cells[i,n] = (cost,hits,sites)
            if p["source"]=="original" and n in old:
                r = archived[i,n]
                require(base==int(r["current_mwu"]) and (hits,sites)==(int(r["occurrences"]),int(r["matched_dag_nodes"])),(i,n))
                if p["budget"] is not None:
                    require(p["budget"]==int(r["effective_budget_wu"]),i)
                if prices[n]==old[n]:
                    require(cost==int(r["isolated_mwu_estimate"]),(i,n,cost))
            if p["source"]=="original" and i in screen and sites:
                require(n in screen[i]["native_cmr_hits"].split(","), (i,n,"missing CMR"))
    require(sum(int(r["vectors_ok"]) for r in control.values())==2698 and
            all(r["vectors_ok"]==r["vectors_total"] for r in control.values()), "original vectors")
    for r in read(DATA/"followup-zk-routes.tsv"):
        n = r["route_candidates"]
        if n and "," not in n:
            i = "bare/"+r["kernel"]+"/"+r["form"]
            require(cells[i,n][0]==int(r["mwu"]), (i,n))
    return policy, programs, cells, prices


def rank(policy, programs, cells, mode="main"):
    weights = {k:D(str(v)) for k,v in policy["context_weights"].items()}
    fronts = defaultdict(list)
    for n,rule in policy["candidates"].items():
        fronts[rule["family"]].append(n)
    groups = defaultdict(list)
    for i,p in programs.items():
        if mode=="original":
            if p["source"]!="original": continue
        elif p["role"]!="score": continue
        if mode=="one_p256" and i=="xchain-p256-ecdsa": continue
        if mode=="no_ports" and p["scope"]=="observed_port": continue
        if mode=="no_pairing" and p["group"]=="bn254-pairing": continue
        if mode=="native" and not p["scope"].startswith("native_"): continue
        if mode=="ten_pairs" and i=="bn254-pairing-1": i="bn254-pairing-10"
        groups[p["group"]].append(i)
    results,selected = [],[]
    for family,ns in fronts.items():
        generality = policy["candidates"][ns[0]]["generality"]
        gains = Counter()
        matches = 0
        picks = []
        for g,ids in groups.items():
            options = [(i,n) for i in ids for n in ns if cells[i,n][2]]
            if not options: continue
            matches += 1
            # Original groups can be related but different predicates. Keep
            # their published envelope. New equivalent forms share a baseline.
            equivalent = programs[ids[0]]["source"]!="original" and mode!="envelope"
            best = min(ids,key=lambda i: programs[i]["base"])
            def benefit(pair):
                i,n = pair
                return programs[best if equivalent else i]["base"] - cells[i,n][0]
            i,n = max(options,key=benefit)
            gain = benefit((i,n))
            if gain <= 0: continue
            ref = best if equivalent else i
            p = programs[ref]
            scope = p["scope"]
            gains[scope] += gain
            cost,hits,sites = cells[i,n]
            fixed = p["budget"]
            picks.append(dict(family=family,group=g,scope=scope,reference=ref,program=i,candidate=n,
                              native_mwu=p["base"],isolated_mwu=cost,saving_mwu=gain,occurrences=hits,
                              matched_nodes=sites,weighted_wu=weights[scope]*gain/1000,
                              budget_wu=fixed,fit_change=bool(fixed and cost<=fixed*1000<p["base"])))
        picks.sort(key=lambda p:-p["weighted_wu"])
        selected.extend(picks)
        total = sum((p["weighted_wu"] for p in picks),D(0))
        results.append(dict(family=family,generality=generality,matched=matches,saving=len(picks),
                            native_mwu=gains["native_full_spend"]+gains["native_full_verifier"],
                            client_mwu=gains["client"],observed_mwu=gains["observed_port"],
                            component_mwu=gains["kernel"]+gains["protocol_component"],
                            crossings=sum(p["fit_change"] for p in picks),weighted_wu=total,
                            score=total*(1 if mode=="flat" else generality),
                            largest=picks[0]["group"] if picks else "",
                            share=picks[0]["weighted_wu"]/total if total else D(0)))
    results.sort(key=lambda r:(-r["score"],r["family"]))
    for j,r in enumerate(results,1): r["rank"]=j
    return results,selected,groups


def table(header, rows):
    return "\n".join("| " + " | ".join(map(str,row)) + " |" for row in
                     [header,["---"]*len(header),*rows])


def tsv(rows):
    buf = StringIO()
    writer = csv.DictWriter(buf, fieldnames=list(rows[0]), delimiter="\t", lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)
    return buf.getvalue()


def encode(obj):
    return json.dumps(obj,indent=2,default=str)+"\n"


def wu(value):
    return f"{D(value)/1000:,.3f}"


def fit(cost,budget):
    return "—" if not budget else "yes" if cost<=1000*budget else "no"


def project_coverage(compiled, detail):
    """Attribute each measured port to all repositories with the same CMR."""
    owners = defaultdict(set)
    canonical = {}
    for row in compiled:
        owners[row["cmr"]].add(row["repo"])
        if not row["dup_of"]:
            canonical["simf/"+row["repo"]+"/"+row["path"]] = row["cmr"]
    require(set(canonical.values()) == set(owners), "missing canonical port")
    projects = defaultdict(set)
    for row in detail:
        if row["scope"] == "observed_port" and row["matched_nodes"]:
            projects[row["family"]].update(owners[canonical[row["program"]]])
    return projects


def render():
    policy, programs, cells, prices = load()
    results,picks,groups = rank(policy,programs,cells)
    outputs = {}
    pages = REPORT/"impact"
    rules = policy["candidates"]
    require(len(results)==39 and len(cells)==12200, "incomplete analysis")
    require(all(set(v)=={"family","generality"} and v["generality"] in (2,3)
                for v in rules.values()), "unexpected scoring parameter")
    all_modes = {m:rank(policy,programs,cells,m)[0] for m in
                 ["original","no_pairing","ten_pairs","one_p256","no_ports","native","flat","envelope"]}
    bench = {r["candidate"]:int(r["bench_mwu"]) for r in read(DATA/"candidate-bench-prices.tsv")}
    adjusted = {(i,n):(cost+hits*(bench.get(n,prices[n])-prices[n]),hits,sites)
                for (i,n),(cost,hits,sites) in cells.items()}
    all_modes["bench"] = rank(policy,programs,adjusted)[0]
    variants = {k:{r["family"]:r for r in v} for k,v in all_modes.items()}
    # Published weighted savings give an independent historical control. Only
    # the program coverage and prices differ from the original-only scenario.
    previous = json.loads((DATA/"candidate-ranking.json").read_text())
    previous.sort(key=lambda r:(-D(r["weighted_saving_wu"])*r["generality"],r["family"]))
    old = {r["family"]:j for j,r in enumerate(previous,1)}
    checks = {}
    for r in previous:
        name = r["family"]
        checks[name] = D(r["weighted_saving_wu"])*r["generality"]
        require(r["generality"]==variants["original"][name]["generality"],name)
    original_prices = {r["candidate"]:int(r["cost_mwu_estimate"]) for r in read(DATA/"candidate-prices.tsv")}
    frozen = dict(cells)
    for r in read(DATA/"candidate-impact.tsv"):
        frozen[r["program"],r["candidate"]] = tuple(int(r[k]) for k in
            ("isolated_mwu_estimate","occurrences","matched_dag_nodes"))
    for r in rank(policy,programs,frozen,"original")[0]:
        if r["family"] in checks:
            require(r["score"]==checks[r["family"]],f"historical control {r['family']}")
    outputs[OUT/"ranking.json"] = encode(results)
    outputs[OUT/"ranking.tsv"] = tsv(results)
    outputs[OUT/"selected.tsv"] = tsv(picks)
    outputs[OUT/"sensitivity.tsv"] = tsv([dict(scenario=m,**r) for m,rows in all_modes.items() for r in rows])
    selected = {(r["program"],r["candidate"]) for r in picks}
    detail,summary = [],[]
    for i,p in programs.items():
        base,combined,fixed = p["base"],p["combined"],p["budget"]
        summary.append(dict(program=i,**p,combined_saving_mwu=base-combined,
                            fit_before=fit(base,fixed),fit_combined=fit(combined,fixed)))
        for n in rules:
            cost,hits,sites = cells[i,n]
            detail.append(dict(program=i,scope=p["scope"],group=p["group"],role=p["role"],
                               family=rules[n]["family"],candidate=n,native_mwu=base,
                               isolated_mwu=cost,saving_mwu=base-cost,occurrences=hits,matched_nodes=sites,
                               budget_wu=fixed,fit_before=fit(base,fixed),fit_after=fit(cost,fixed),
                               selected=(i,n) in selected))
    outputs[OUT/"candidate-impact.tsv"] = tsv(detail)
    outputs[OUT/"programs.tsv"] = tsv(summary)
    by_family = defaultdict(list)
    for pick in picks: by_family[pick["family"]].append(pick)
    crossings = [p for p in picks if p["fit_change"]]
    ports = [r for r in summary if r["scope"]=="observed_port"]
    matched_ports = {r["program"] for r in detail if r["matched_nodes"] and r["scope"]=="observed_port"}
    grouped = Counter(programs[ids[0]]["scope"] for ids in groups.values())
    compiled = [r for r in read(DATA/"observed-simf-inventory.tsv") if r["status"]=="compiled"]
    repos = Counter(r["repo"] for r in compiled)
    require(not project_coverage(compiled, detail), "review external project coverage")
    original_ids = {i for i, p in programs.items() if p["source"] == "original"}
    original_matches = defaultdict(set)
    original_savings = defaultdict(set)
    entry_savings = defaultdict(set)
    for cell in detail:
        i = cell["program"]
        if cell["saving_mwu"] > 0:
            entry_savings[cell["family"]].add(i)
        if i in original_ids and cell["matched_nodes"]:
            original_matches[cell["family"]].add(i)
            if cell["saving_mwu"] > 0:
                original_savings[cell["family"]].add(i)
    require(original_matches == original_savings, "review original program savings")
    coverage = []
    for r in results:
        family = r["family"]
        savings = [D(p["saving_mwu"])/1000 for p in by_family[family]]
        require(len(savings)==r["saving"] and all(x>0 for x in savings), family)
        total = sum(savings, D(0))
        coverage.append(dict(rank=r["rank"],family=family,
                             programs_benefiting=len(savings), programs_total=len(groups),
                             average_wu_saved=total/len(savings) if savings else None,
                             median_wu_saved=median(savings) if savings else None,
                             baseline_rank=old.get(family),
                             entries_saving=len(entry_savings[family]), original_saving=len(original_savings[family]),
                             matched_groups=r["matched"],saving_groups=r["saving"],
                             unweighted_wu=total,weighted_wu=r["weighted_wu"],impact_score=r["score"]))
    outputs[OUT/"projects.tsv"] = tsv(coverage)
    def program_table(rows):
        def rounded(value):
            return "—" if value is None else f"{value:,.0f}"
        return table(
            ["Rank", "Candidate family", f"Programs benefiting / {len(groups)}", "Average WU saved", "Median WU saved"],
            [(r["rank"], f"`{r['family']}`", r["programs_benefiting"],
              rounded(r["average_wu_saved"]), rounded(r["median_wu_saved"])) for r in rows])

    # Editorial break only. All families remain in the ranking and data.
    limit = 16
    drop = 1 - results[limit]["score"]/results[limit-1]["score"]
    def reach(n):
        families = {r["family"] for r in results[:n]}
        affected = [p for p in picks if p["family"] in families]
        return len({p["group"] for p in affected}), len({p["group"] for p in affected if p["fit_change"]})

    short_count, short_fits = reach(limit)
    all_count, all_fits = reach(len(results))
    coverage_note = (
        f"Programs count distinct workloads once, including kernels and clients. "
        "Average and median are unweighted estimates in weight units (WU) across benefiting programs only. "
        "Rank uses weighted savings and expected reuse.")
    outputs[pages/"projects.md"] = "\n\n".join([
        "# Program coverage",
        "[Ranking](../RANKING-IMPACT-ONLY.md) · [Full data](../data/impact/projects.tsv) · [Source inventory](../data/observed-simf-inventory.tsv)",
        table(["Population","Total","Benefiting from at least one jet"],
              [("Original programs", len(original_ids), len(set().union(*original_savings.values()))),
               ("All measured entries",len(programs),len(set().union(*entry_savings.values()))),
               ("Distinct programs used for ranking",len(groups),all_count)]),
        "These populations overlap. The first two rows compare each implementation with its own baseline. "
        "The ranking excludes probes and scale tests, then counts variants once.",
        "## All candidate families",
        coverage_note,
        program_table(coverage),
        "## Repositories",
        f"None of the {len(ports)} distinct Bitcoin ports from {len(repos)} SimplicityHL repositories matched a proposed jet. "
        "Shared programs appear under their first recorded copy. The sole program in `hello_simplicity` also appears in `smplx`.",
        table(["Repository","Compiled","Distinct after deduplication"],
              [(repo,count,sum(r["repo"]==repo and not r["dup_of"] for r in compiled)) for repo,count in sorted(repos.items())])
    ])+"\n"
    family_page = ["# Evidence by candidate family",
        "[Ranking](../RANKING-IMPACT-ONLY.md) · [Every isolated cell](../data/impact/candidate-impact.tsv) · [Group ledger](../data/impact/selected.tsv)",
        "Each row shows one program with one proposed jet. Before, after and savings use WU. "
        "Fit holds program and witness sizes fixed. A dash means no budget applies."]
    for r in results:
        family = r["family"]
        selected_rows = by_family[family]
        family_page.append(f"## {r['rank']}. `{family}`")
        family_page.append(f"{r['saving']} of {r['matched']} matches save WU. "
                           f"{r['crossings']} programs newly fit their budget. "
                           f"[Score](../METHOD.md#impact-score) = {r['generality']} × {r['weighted_wu']:,f} = {r['score']:,f}.")
        if not selected_rows:
            family_page.append("No positive isolated saving against the scored references. See the separate route comparisons for combinations.")
            continue
        family_page.append(table(["Reference → implementation when different","Frontend","Scope","Sites","Calls","Before","After","Saved","Weighted","Fit"],
             [(f"`{p['reference']}`"+(f" → `{p['program']}`" if p["reference"]!=p["program"] else ""),
               p["candidate"],p["scope"],p["matched_nodes"],p["occurrences"],wu(p["native_mwu"]),
               wu(p["isolated_mwu"]),wu(p["saving_mwu"]),f"{p['weighted_wu']:,.3f}",
               fit(p["native_mwu"],p["budget_wu"])+" → "+fit(p["isolated_mwu"],p["budget_wu"]))
              for p in selected_rows]))
    outputs[pages/"families.md"] = "\n\n".join(family_page)+"\n"
    program_page = ["# Program costs and combined overlay",
        "[Ranking](../RANKING-IMPACT-ONLY.md) · [Program data](../data/impact/programs.tsv) · [Isolated bounds](../data/impact/candidate-impact.tsv)",
        "Combined applies all matching candidates together. Costs and savings are estimated worst-case WU. "
        "Fit holds stack sizes fixed. A dash means no budget applies. Only score rows enter the ranking.",
        table(["Context","Counting groups"],sorted(grouped.items()))]
    for source in sorted({p["source"] for p in summary}):
        items = [p for p in summary if p["source"]==source]
        program_page.append(f"## {source} ({len(items)})")
        program_page.append(table(["Program","Scope","Role","Existing","Combined","Saved","Budget","Fit before → after"],
            [(f"`{p['program']}`",p["scope"],p["role"],wu(p["base"]),wu(p["combined"]),
              wu(p["combined_saving_mwu"]),p["budget"] or "—",p["fit_before"]+" → "+p["fit_combined"])
             for p in items]))
    outputs[pages/"programs.md"] = "\n\n".join(program_page)+"\n"
    def pos(mode,f):
        v = variants[mode][f]
        return v["rank"] if v["score"] else "—"
    sens = ["# How assumptions change the ranking",
        "[Ranking](../RANKING-IMPACT-ONLY.md) · [Scores for all scenarios](../data/impact/sensitivity.tsv)",
        "Each column changes one assumption. A dash indicates zero savings. "
        "The [method](../METHOD.md#sensitivity) defines each scenario.",
        table(["Family","Main","Original","No pairing","Ten pairs","One P-256","No ports","Native","Flat","Largest delta","C prices"],
              [(f"`{r['family']}`",r["rank"],*(pos(mode,r["family"]) for mode in all_modes)) for r in results]),
        "## BN254 pairing size",
        "Each size is an independently measured program. The combined overlay crosses the study's 4,000,050 WU execution ceiling between one and two pairs. Transaction feasibility also depends on witness and serialization constraints.",
        table(["Pairs","Existing WU","Add 256 alone","Multiply 256 alone","Combined WU","Combined under ceiling"],
              [(k,wu(programs[i]["base"]),wu(cells[i,"full_add_256"][0]),wu(cells[i,"multiply_256"][0]),
                wu(programs[i]["combined"]),fit(programs[i]["combined"],CAP))
               for k in (0,1,2,3,10) for i in [f"bn254-pairing-{k}"]]),
        "## Fixed-stack crossings",
        f"{len(crossings)} individual candidate results bring {all_fits} distinct programs within budget. "
        "The same program can benefit from several alternatives.",
        table(["Group","Candidate","Existing WU","Isolated WU","Budget WU"],
              [(p["group"],p["candidate"],wu(p["native_mwu"]),wu(p["isolated_mwu"]),p["budget_wu"]) for p in crossings])]
    outputs[pages/"sensitivity.md"] = "\n\n".join(sens)+"\n"
    projection_lines = (DATA/"followup-bls12381-zk-estimate.tsv").read_text().splitlines()
    projections = list(csv.DictReader((line for line in projection_lines if not line.startswith("#")),delimiter="\t"))
    estimates = read(EXP/"estimates.tsv")
    def span(r):
        lo,hi = r["low_wu"],r["high_wu"]
        if not hi or r.get("kind")=="lower_bound": return f"≥ {int(lo):,}"
        return f"{int(lo):,}–{int(hi):,}"
    outputs[pages/"models.md"] = "\n\n".join([
        "# Projections outside the measured ranking",
        "[Ranking](../RANKING-IMPACT-ONLY.md) · [Field routes](../ZK-FIELD-ROUTES.md) · [Expansion](../CORPUS-EXPANSION.md)",
        "These estimates combine operations. A lower bound below budget leaves feasibility open. Client rows have no on-chain budget.",
        "## BLS12-381",
        "Groth16 and KZG use the relations-at-z projection. The tower rows cover a single Miller loop only. Read against the separate 400 kWU policy reference.",
        table(["Workload","Route","Estimate WU","Against 400 kWU"],
              [(r["verifier"],r["route"],span(r),r["fits_400kwu"]) for r in projections]),
        "## Other projections",
        "[Assumptions and formulas](../data/corpus-expansion/estimates.tsv)",
        table(["Workload","Estimated WU","Against 4,000,050 WU"],
              [(r["program"],span(r),"—" if r["program"].startswith("app-") else
                "open" if r["kind"]=="lower_bound" and r["fits"]=="yes" else r["fits"]) for r in estimates])])+"\n"
    lookup = {r["family"]:r for r in results}
    first = results[0]
    keccak = lookup["keccak_f1600"]
    require(not matched_ports and len(ports)==76, "review port findings")
    require(len(projections)==21 and len(estimates)==22, "review models")
    require(drop > D("0.6"), "review the shortlist boundary")
    require(first["saving"] == max(r["saving"] for r in results), "review reach leader")
    require(keccak["crossings"] == max(r["crossings"] for r in results), "review budget leader")
    largest_savings = sorted((p["saving_mwu"] for p in by_family[first["family"]]), reverse=True)
    top_three_share = D(sum(largest_savings[:3]))/sum(largest_savings)
    bip_rows = [r for r in read(DATA/"source-cost-coverage.tsv") if r["source_set"]=="open-bip"]
    represented = sum(bool(r["programs"].strip()) for r in bip_rows)
    require((len(bip_rows), represented)==(24,16), "review BIP scope")
    # Check individual programs directly. SLH-DSA can win the shared WOTS
    # group even when the stateless SHRINCS variant also crosses its budget.
    for program, candidate in [("pq-shrincs-stateless","sha256_wots_chain_16_fixed"),
                               ("stark-fibonacci-full","qm31_mul")]:
        budget_mwu = programs[program]["budget"]*1000
        require(cells[program,candidate][0] <= budget_mwu < programs[program]["base"], program)
    measured = sum(p["measurement"]=="overlay" for p in summary)
    controls = sum(p["control"] is not None for p in summary)
    heading = [
        "# Simplicity jet candidates",
        f"Across {len(results)} candidate families, **{all_count} of {len(groups)} programs** could cost less "
        f"and **{all_fits}** could come within their estimated budgets.",
        f"The study covers computations from {represented} of {len(bip_rows)} [open soft-fork BIPs](BIP-INVENTORY.md), "
        "both SHRINCS verification paths, a [Fibonacci STARK verifier](FIBONACCI-STARK.md) and examples drawn from "
        "[ePrint](eprint-scan.md) and [Ethereum and Solana contracts](contract-inventory.md).",
        f"## Top {limit}",
        f"The [impact score](METHOD.md#impact-score) drops {drop:.0%} after #{limit}. "
        f"The shortlist covers {short_count} distinct programs, including {short_fits} that could move within budget.",
        program_table(coverage[:limit]),
        coverage_note + " [Method](METHOD.md) · [Share in Slack](impact/summary.md)",
        "## Reading the results",
        f"- **Reach.** `{first['family']}` helps {first['saving']} programs. "
        f"Three account for {top_three_share:.0%} of its unweighted savings. "
        "That explains the gap between average and median.\n"
        f"- **Budget.** `keccak_f1600` brings {keccak['crossings']} of the {keccak['saving']} programs it helps within their fixed budgets. "
        "Both P-256 programs remain over budget despite large savings.\n"
        "- **Proofs and signatures.** `qm31_mul` could bring the Fibonacci STARK verifier within budget. "
        "The fixed-prefix variant of the WOTS family at #15 could do the same for stateless SHRINCS.\n"
        "- **Sensitivity.** Without the BN254 pairing check, `p256_fe_multiply` ranks first. "
        "Savings overlap across jets and cannot be added.",
        f"## Remaining {len(results)-limit} families",
        program_table(coverage[limit:]),
        "[Coverage](impact/projects.md) · [Family results](impact/families.md) · [Combined costs](impact/programs.md) · "
        "[Sensitivity and budgets](impact/sensitivity.md) · [Projections](impact/models.md) · [Data](data/impact/projects.tsv)"]
    outputs[REPORT/"RANKING-IMPACT-ONLY.md"] = "\n\n".join(heading)+"\n"
    message = (
        "Hey folks! I took gmax’s suggestion and used AI to build and test Simplicity programs "
        f"to find missing Bitcoin jets. I reviewed {len(bip_rows)} open soft-fork BIPs, modeled computations "
        f"from {represented} of them, and drew on ePrint and popular Ethereum and Solana contracts.\n\n"
        f"I compared {len(results)} candidate jet families across {len(groups)} distinct workloads. "
        f"Here are the top {limit} by weighted savings and reuse. The average and median show "
        "estimated weight units saved per program that benefits.\n\n"
        f"`{first['family']}` helps the most programs ({first['saving']}). "
        f"`keccak_f1600` could bring {keccak['crossings']} of the {keccak['saving']} programs it helps within budget. "
        "Two more could do the same for the Fibonacci STARK verifier (`qm31_mul`) and stateless SHRINCS "
        "(fixed-prefix WOTS, #15).\n\n"
        "I’d love to hear which use cases I missed!")
    # Slack preserves monospaced columns in a code block.
    lines = [f"{'#':>2}  {'Candidate':<20} {'N':>3} {'Avg WU':>10} {'Median WU':>10}"]
    for row in coverage[:limit]:
        lines.append(f"{row['rank']:>2}  {row['family']:<20} {row['programs_benefiting']:>3} "
                     f"{row['average_wu_saved']:>10,.0f} {row['median_wu_saved']:>10,.0f}")
    outputs[pages/"summary.md"] = (message + "\n\n```\n" + "\n".join(lines) +
        f"\nN = programs benefiting out of {len(groups)}.\n```\n")
    sources = [OUT/f for f in ("policy.json","prices.tsv","measurements.tsv","screen.tsv")]
    sources += [DATA/f for f in ("candidate-prices.tsv","candidate-impact.tsv","candidate-bench-prices.tsv",
                "candidate-ranking.json","corpus-classification.json","corpus-results.tsv",
                "observed-simf-measure.tsv","observed-simf-inventory.tsv","source-cost-coverage.tsv","isolated-final-157-lf/manifest.json")]
    sources += [*DATA.glob("followup-*"),*EXP.glob("*"),*Path("followup/src").rglob("*.hs"),
                *(Path("tools")/f for f in ["MeasureImpact.hs","bench_prices.py","test_rank_impact.py","measure_impact.py","rank_impact.py","ZkRoutes.hs"])]
    manifest = dict(shortlist=dict(families=limit, programs=short_count, newly_fit=short_fits),
                    benefiting_programs=all_count, programs_newly_fit=all_fits, program_rows=len(programs),count_groups=len(groups),groups_by_scope=grouped,
                    controls=controls,original_cells_checked=len(original_prices)*157,
                    original_family_scores_checked=len(checks),frontends=len(rules),families=len(results),
                    cells=len(cells),matched_cells=sum(bool(x["matched_nodes"]) for x in detail),
                    scored_contributions=len(picks),fixed_stack_crossings=len(crossings),direct=measured,
                    unchanged=len(programs)-measured,roles=Counter(x["role"] for x in summary),
                    inputs={str(p):hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(sources) if p.is_file()},
                    outputs={str(p):hashlib.sha256(s.encode()).hexdigest() for p,s in outputs.items()})
    outputs[OUT/"manifest.json"] = encode(manifest)
    return outputs


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check",action="store_true")
    args = parser.parse_args()
    files = render()
    for path,text in files.items():
        if args.check:
            require(path.read_bytes()==text.encode(),f"stale output {path}")
        else:
            path.parent.mkdir(parents=True,exist_ok=True)
            path.write_text(text)
    print("Verified" if args.check else "Generated",len(files),"reports and data files")

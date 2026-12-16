import re, sys
out = open(sys.argv[1]).read()
allowed = {"propext", "Classical.choice", "Quot.sound"}
found = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", out)
names = re.findall(r"'([^']+)' does not depend on any axioms", out)
if not found and not names:
    sys.exit("no axiom report found")
bad = False
for name, axs in found:
    s = {a.strip() for a in axs.split(",") if a.strip()}
    extra = s - allowed
    print(f"{name}: {sorted(s)}")
    if extra:
        print(f"  NOT ALLOWED: {sorted(extra)}"); bad = True
if "sorry" in out:
    print("sorry found"); bad = True
sys.exit(1 if bad else 0)

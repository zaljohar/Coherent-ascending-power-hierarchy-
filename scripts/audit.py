from pathlib import Path
import re
root = Path(__file__).resolve().parents[1]
log = (root / "verification/FinalAudit.log").read_text()
allowed = {"propext", "Classical.choice", "Quot.sound"}
names = re.findall(r"^#print axioms (.+)$", (root / "FinalAudit.lean").read_text(), re.M)
for n in names:
    m = re.search(r"'" + re.escape(n) + r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", log)
    assert m, "missing audit " + n
    used = {a.strip() for a in (m[1] or "").split(",") if a.strip()}
    assert used <= allowed, (n, used - allowed)
    print("PASS", n, sorted(used))
for p in root.rglob("*.lean"):
    if ".lake" not in p.parts:
        assert not re.search(r"^\s*(?:axiom|sorry|admit)\b", p.read_text(), re.M), p
for p in (root / "verification").glob("*.log"):
    assert not re.search(r"error:|sorryAx|declaration uses 'sorry'", p.read_text()), p
print("PASS: endpoint axiom allowlist, source and log audit.")

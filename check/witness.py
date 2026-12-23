"""Optional cross-check of Appendix A using Poppler's pdftotext."""
import re
import subprocess
from pathlib import Path
if not __debug__:
    raise RuntimeError("Assertions required")
root = Path(__file__).resolve().parents[1]
pages = subprocess.check_output(["pdftotext", "-layout", str(root/"paper/NeumannTrace.pdf"), "-"]).decode()
page = [p for p in pages.split("\x0c") if p.strip()][-1]
assert "36 values" in page and "zero" in page
actual = [0]*36
for line in page.splitlines():
    m=re.fullmatch(r"\s*(\d+)((?: +\d+){2,8})\s*",line)
    if m:
        assert int(m[1])==len(actual)+1
        actual.extend(map(int,m[2].split()))
expected = list(map(int,(root/"original/trial.txt").read_text().split()))
assert actual==expected and len(actual)==390
print('PASS. All 390 entries in Appendix A of the PDF agree with original/trial.txt.')
source = (root / "formal/DualWitness.lean").read_text()
block = source.split("def entries : List ℕ :=", 1)[1].split("theorem entry_count", 1)[0]
assert re.fullmatch(r"\s*\[\s*\d+(?:,\s*\d+)*\s*\]\s*", block)
assert list(map(int, re.findall(r"\d+", block))) == expected
print("PASS. The Lean witness contains the same 390 integers in order.")

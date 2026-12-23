#!/usr/bin/env bash
# Launch from any directory. No package installation or network access.
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
python - <<'PY'
from hashlib import sha256
from pathlib import Path
import flint,gmpy2,sympy,sys
if not __debug__: raise RuntimeError("Assertions required")
print(sys.version, flint.__version__, gmpy2.version(), gmpy2.mpfr_version(),sympy.__version__)
assert sha256(Path("original/trial.txt").read_bytes()).hexdigest()=="4650fe1b78036d624a075f4bc1fa2021e67c1c0403d99bc8f657486f765a0d0e"
PY
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mkdir "$tmp/more"
cp original/*.{py,txt} "$tmp/more/"
python - "$tmp/more" <<'PY'
from pathlib import Path
import sys
for src,a,b in [('small','384 + 6 * d','576 + 6 * d'),('high','ctx.prec = 320','ctx.prec = 416'),('ceiling','ctx.prec=112','ctx.prec=176')]:
    f=Path(sys.argv[1])/(src+'.py')
    text=f.read_text()
    assert text.count(a)==1
    f.write_text(text.replace(a,b))
f=Path(sys.argv[1])/"ceiling.py"
assert f.read_text().count('gamma=A(3)/10')==1
(f.parent/"extra.py").write_text(f.read_text().replace('gamma=A(3)/10','gamma=A(33)/100'))
PY
for s in small high ceiling; do
    echo "Arb $s"
    python "original/$s.py" > "$tmp/$s.log"
    diff -u "logs/$s.log" "$tmp/$s.log"
    echo "Arb at higher precision $s"
    python "$tmp/more/$s.py" > "$tmp/$s.more"
    diff -u "logs/$s.more" "$tmp/$s.more"
done
python "$tmp/more/extra.py" > "$tmp/extra.log"
diff -u logs/extra.log "$tmp/extra.log"
for item in normalization:0:mass finite:768:finite infinite:384:infinite dual:176:dual; do
    IFS=: read -r script bits stem <<< "$item"
    echo "Second implementation $stem"
    CHECK_BITS=$bits python "check/$script.py" > "$tmp/ind_$stem.log"
    diff -u "logs/ind_$stem.log" "$tmp/ind_$stem.log"
done
cat "$tmp/ind_dual.log"
echo 'PASS. Two arithmetic implementations and the higher precision replay agree with archived outputs.'

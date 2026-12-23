"""Emit a Lean audit of the named theorems and probability instances in this project."""
import re
from pathlib import Path
decl=[]
for f in sorted((Path(__file__).resolve().parents[1] / 'formal').glob('*.lean')):
 s=f.read_text()
 names=re.findall(r'^(?:theorem|instance)\s+(\S+)\s',s,re.M)
 if names:
  ns,=set(re.findall(r'^namespace (\S+)',s,re.M))
  decl.extend(ns+'.'+n for n in names)
assert decl and len(decl) == len(set(decl))
print('''import Audit
import Lean.Util.CollectAxioms
open Lean
set_option maxHeartbeats 0
run_cmd do
  let env ← getEnv
  let names : List Name := ['''+',\n    '.join('``'+name for name in decl)+''']
  let (_, state) := ((names.forM Lean.CollectAxioms.collect).run env).run {}
  logInfo m!"Checked {names.length} declarations. Joint dependencies: {state.axioms}"
  for ax in state.axioms do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError m!"Unexpected axiom {ax}"
''', end='')

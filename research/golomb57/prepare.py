#!/usr/bin/env python3
"""Reuse pinned, Apache-2.0 licensed checker soundness, with explicit modifications."""
from pathlib import Path
import hashlib, shutil, sys
donor, out = map(lambda x: Path(x).resolve(), sys.argv[1:])
here=Path(__file__).resolve().parent
dst=out/'DisjointGolombRulersRefutation'
dst.mkdir(parents=True,exist_ok=True)
src=donor/'DisjointGolombRulersRefutation'
pins={
'Core.lean':'c4d8268fa041302885fb29d1c4ac7771c37e9aea8b9816e7692036cd4c46110b',
'Defs.lean':'a6bca1442a73214e35ba933096ba87a9dc861e03f76a400e049844747b0ecaa8',
'Refute110.lean':'faa5fd9ba8e6be1994be568f9984db6f6d3ccd04a45ba7e979ea2310d0972bc0',
}
for name,sha in pins.items():
 if hashlib.sha256((src/name).read_bytes()).hexdigest()!=sha:
  raise SystemExit('donor SHA mismatch '+name)
shutil.copyfile(donor/'LICENSE',out/'DONOR-LICENSE')
shutil.copyfile(src/'Defs.lean',dst/'Defs.lean')
s=(src/'Core.lean').read_text()
s=s.replace('  else false\n\n@[simp] lemma isForb10_zero','  else if 10 ≤ mode then (x + (mode - 10) == 2 || x + (mode - 10) == 3 || x + (mode - 10) == 59 || x + (mode - 10) == 60)\n  else false\n\n@[simp] lemma isForb10_zero')
s=s.replace('Authors: Tyler B. Hughes','Authors: Tyler B. Hughes\nModified: add normalized forbidden marks for the 57-element witness.')
(dst/'Core.lean').write_text(s)
s=(src/'Refute110.lean').read_text()
sound=s.split('/-- Reflection of a 10-mark sequence')[0]
sound=sound.replace('public import DisjointGolombRulersRefutation.Certs.All110\n','').replace('open DisjointGolombRulersRefutation.Certs\n','')
i=sound.index('/-!')
j=sound.index('-/',i)+2
sound=sound[:i]+'/-! Reused outside-in 10-mark checker soundness; no certificate assumptions. -/'+sound[j:]
(dst/'Sound10.lean').write_text(sound+'\nend DisjointGolombRulersRefutation\n')
a=s.index('/-- Reflection of a 10-mark sequence')
b=s.index('/-- No 10-mark Sidon sequence fits')
reflect='/- Copyright (c) 2026 Tyler B. Hughes. Reused under Apache-2.0. -/\nimport DisjointGolombRulersRefutation.Sound10\nnamespace DisjointGolombRulersRefutation\nopen Finset Core\n'+s[a:b]+'\nend DisjointGolombRulersRefutation\n'
(dst/'Reflection.lean').write_text(reflect)
verified={'Core.lean':'9f86d3cba6b6fa9700dd1a19a7b8d06a14b1b676bef916636e487091af097715',
'Defs.lean':pins['Defs.lean'],'Sound10.lean':'eed53d01c2f5ab5e9bbf1ea36753d2b518d57be3f7ccca080059d399011ca5de','Reflection.lean':'1345c43102a66fd05773454777c2a17a303b7e5a5c7beb201df25b9af90ce909'}
for name,sha in verified.items():
 if hashlib.sha256((dst/name).read_bytes()).hexdigest()!=sha: raise SystemExit('modified source mismatch '+name)
for f in (here/'DisjointGolombRulersRefutation').glob('*.lean'):
 shutil.copyfile(f,dst/f.name)
for name in ['generate_packets.py','Final57.lean','Control.lean']:
 shutil.copyfile(here/name,out/name)

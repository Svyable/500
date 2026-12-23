from pathlib import Path
import itertools
import sys
root=Path(sys.argv[1]) if len(sys.argv)>1 else Path('..')
assign={k:int(v) for k,v in (line.split() for line in Path('rank-assignments.txt').read_text().splitlines())}
templates=[line.split()[1:] for line in Path('rank-templates-multi.txt').read_text().splitlines()]
cuts=Path("cuts.txt").read_text().splitlines()
hard=iter(map(int,Path("hard-keys.txt").read_text().split()))
for p,i in assign.items():
 if i<0:assign[p]=len(templates)+next(hard)
assert next(hard,None)==None
def entry(i):
 if i>=len(templates):return 'some (.inr '+cuts[i-len(templates)]+')'
 xs=[tuple(map(int,x.split(':'))) for x in templates[i]]
 return 'some (.inl ('+str(sum(c for m,c in xs))+',['+','.join('(%d,%d)'%(m,3*c) for m,c in xs)+']))'
def perms(xs):
 if not xs: return [()]
 a,*rest=xs
 return [t[:i]+(a,)+t[i:] for t in perms(rest) for i in range(len(t)+1)]
def terms(xs):return '['+','.join('('+x.replace(':',',')+')' for x in xs)+']'
def generate_shard(f,a,b,c):
 prefix=(a,b,c);p=''.join(map(str,prefix))
 rows=[assign.get(''.join(map(str,prefix+t)),-1) for t in perms([i for i in range(9) if i not in prefix])]
 assert len(rows)==720
 ids=sorted(set(rows)-{-1}); d={k:i+1 for i,k in enumerate(ids)}
 f.write(f'def dict{p} : Array Packet := #[none,\n'+',\n'.join(entry(i) for i in ids)+']\n')
 f.write(f'def keys{p} : List Nat := ['+','.join(str(d.get(i,0)) for i in rows)+']\n')
 f.write(f'def packets{p} : List Packet := keys{p}.map (fun i => (dict{p}[i]?).getD none)\n')
 f.write(f'theorem shard{p}_len : keys{p}.length = (shard {a} {b} {c}).length := by decide\n')
 f.write(f'theorem shard{p}_good : dict{p}.toList.all good = true := by decide\n')
 f.write(f'theorem shard{p}_check : ((shard {a} {b} {c}).zip packets{p}).all (fun r => accepts r.1 r.2) = true := by decide\n')
 f.write(f'theorem shard{p}_sound : ∀ p ∈ shard {a} {b} {c}, ∃ t, OK p t :=\n  shardProof {a} {b} {c} dict{p} keys{p} shard{p}_len shard{p}_good shard{p}_check\n')
pairs=list(itertools.permutations(range(9),2))
for j in range(0,len(pairs),2):
 with (root/f'SharpGroup{j//2:02d}.lean').open('w') as f:
  f.write('module\npublic import SharpCover\n@[expose] public section\nnamespace NinePiles.Sharp\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n')
  for a,b in pairs[j:j+2]:
   for c in range(9):
    if c not in (a,b): generate_shard(f,a,b,c)
   f.write(f'theorem group{a}{b}_sound (c : Rank) (h1 : ({a}:Rank) ≠ c) (h2 : ({b}:Rank) ≠ c) : ∀ p ∈ shard {a} {b} c, ∃ t, OK p t := by\n  fin_cases c\n')
   for c in range(9):
    f.write(f'  · exact '+('(h1 rfl).elim' if c==a else '(h2 rfl).elim' if c==b else f'shard{a}{b}{c}_sound')+'\n')
   f.write(f'#print axioms group{a}{b}_sound\n')
  f.write('end NinePiles.Sharp\n')
with (root/'NineSharp.lean').open('w') as f:
 f.write('module\n')
 for i in range(36):f.write(f'public import SharpGroup{i:02d}\n')
 f.write('''@[expose] public section
namespace NinePiles.Sharp
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem all_shards : ∀ a b c : Rank, a ≠ b → a ≠ c → b ≠ c →
      ∀ p ∈ shard a b c, ∃ t, OK p t := by
  intro a b c hab hac hbc
  fin_cases a
''')
 for a in range(9):
  f.write('  · fin_cases b\n')
  for b in range(9): f.write('    · exact '+('(hab rfl).elim' if a==b else f'group{a}{b}_sound c hac hbc')+'\n')

 f.write('''theorem coverage : Complete := all_shards

theorem exact_from66 (N : ℤ) (hn : 66 ≤ N) :
    IsLeast (payout N) (predicted N) := exactTotal coverage N hn

theorem uniform_threshold (B : ℤ) :
    (∀ N : ℤ, 9*B ≤ N → IsLeast (payout N) (predicted N)) ↔ 8 ≤ B :=
  sharpThreshold coverage B

theorem exact_start (M : ℤ) :
    (∀ N : ℤ, M ≤ N → IsLeast (payout N) (predicted N)) ↔ 66 ≤ M := by
  constructor
  · intro H
    by_contra! bad
    exact predicted65_false (H 65 (by omega))
  · exact fun h N hn => exact_from66 N (h.trans hn)

#print axioms coverage
#print axioms exact_from66
#print axioms uniform_threshold
#print axioms exact_start
end NinePiles.Sharp
''')

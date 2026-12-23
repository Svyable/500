from pathlib import Path
import itertools
import sys
root=Path(sys.argv[1]) if len(sys.argv)>1 else Path('..')
assign={k:int(v) for k,v in (line.split() for line in Path('rank-assignments.txt').read_text().splitlines())}
templates=[line.split()[1:] for line in Path('rank-templates-multi.txt').read_text().splitlines()]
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
 f.write(f'def dict{p} : Array (Option Terms) := #[none,\n'+',\n'.join('some '+terms(templates[i]) for i in ids)+']\n')
 f.write(f'def keys{p} : List Nat := ['+','.join(str(d.get(i,0)) for i in rows)+']\n')
 f.write(f'def packets{p} : List (Option Terms) := keys{p}.map (fun i => (dict{p}[i]?).getD none)\n')
 f.write(f'theorem shard{p}_len : keys{p}.length = (shard {a} {b} {c}).length := by decide\n')
 f.write(f'theorem shard{p}_good : dict{p}.toList.all packetGood = true := by decide\n')
 f.write(f'theorem shard{p}_check : ((shard {a} {b} {c}).zip packets{p}).all (fun r => rowChainCheck r.1 r.2) = true := by decide\n')
 f.write(f'theorem shard{p}_sound : ∀ p ∈ shard {a} {b} {c}, ∃ t, rowOK p t :=\n  shard_fast_dict_sound {a} {b} {c} dict{p} keys{p} shard{p}_len shard{p}_good shard{p}_check\n')
pairs=list(itertools.permutations(range(9),2))
for j in range(0,len(pairs),2):
 with (root/f'NineRankGroup{j//2:02d}.lean').open('w') as f:
  f.write('module\npublic import NineRankCoverageCore\n@[expose] public section\nnamespace NinePiles\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n')
  for a,b in pairs[j:j+2]:
   for c in range(9):
    if c not in (a,b): generate_shard(f,a,b,c)
   f.write(f'theorem group{a}{b}_sound (c : Rank) (h1 : ({a}:Rank) ≠ c) (h2 : ({b}:Rank) ≠ c) : ∀ p ∈ shard {a} {b} c, ∃ t, rowOK p t := by\n  fin_cases c\n')
   for c in range(9):
    f.write(f'  · exact '+('(h1 rfl).elim' if c==a else '(h2 rfl).elim' if c==b else f'shard{a}{b}{c}_sound')+'\n')
   f.write(f'#print axioms group{a}{b}_sound\n')
  f.write('end NinePiles\n')
with (root/'NineRankComplete.lean').open('w') as f:
 f.write('module\n')
 for i in range(36):f.write(f'public import NineRankGroup{i:02d}\n')
 f.write('''@[expose] public section
namespace NinePiles
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem all_shards : ∀ a b c : Rank, a ≠ b → a ≠ c → b ≠ c →
      ∀ p ∈ shard a b c, ∃ t, rowOK p t := by
  intro a b c hab hac hbc
  fin_cases a
''')
 for a in range(9):
  f.write('  · fin_cases b\n')
  for b in range(9): f.write('    · exact '+('(hab rfl).elim' if a==b else f'group{a}{b}_sound c hac hbc')+'\n')
 f.write('''theorem allRankCoverage : rankCoverage := coverage_from_shard_sound all_shards

theorem exact19 (B : ℤ) (r : ℕ) (hb : 19 ≤ B) (hr : r < 9) :
    IsLeast (payout (9*B+r)) (predicted (9*B+r)) := exact19_of_coverage allRankCoverage B r hb hr

theorem exact_from171 (N : ℤ) (hn : 171 ≤ N) :
    IsLeast (payout N) (predicted N) := by
  let B := N / 9
  let r := (N % 9).toNat
  have hb : 19 ≤ B := by dsimp [B]; omega
  have hr : r < 9 := by dsimp [r]; omega
  have he : 9*B+(r:ℤ) = N := by dsimp [B,r]; omega
  simpa only [he] using exact19 B r hb hr

#print axioms allRankCoverage
#print axioms exact19
#print axioms exact_from171
end NinePiles
''')
print('generated',len(pairs), 'pair groups and 36 compile shards')

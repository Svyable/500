from pathlib import Path
import sys
root=Path(sys.argv[1]) if len(sys.argv)>1 else Path('..')
def terms(xs):
    return '['+','.join('('+x.replace(':',',')+')' for x in xs)+']'
rows=[]
for line in Path('rank-templates-multi.txt').read_text().splitlines():
    bits,*xs=line.split()
    rows.append((f'({terms(xs)}, {bits})', 'rankRowOK t.1 t.2'))
weak=[]
neg=[]
for line in Path('weak-templates.txt').read_text().splitlines():
    gap,bits,*xs=line.split()
    if xs[0].startswith('!'):
        neg.append(f'({xs[0][1:]}, {gap}, {bits})')
    else:
        weak.append(f'({terms(xs)}, {gap}, {bits})')
print(len(rows),len(weak),len(neg))
f=root/'NineNumericData.lean'
with f.open('w') as out:
    out.write('module\npublic import NineNumeric\n@[expose] public section\nnamespace NinePiles\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n')
    for prefix,typ,data,expr in [('rank','Terms × ℕ',[r[0] for r in rows],'rankRowOK t.1 t.2'),('weak','Terms × ℕ × ℕ',weak,'weakRowOK t.1 t.2.1 t.2.2'),('neg','ℕ × ℕ × ℕ',neg,'negRowOK t.1 t.2.1 t.2.2')]:
        for i in range(0,len(data),32):
            name=f'{prefix}Batch{i//32}'
            out.write(f'def {name} : List ({typ}) := [\n'+',\n'.join(data[i:i+32])+']\n')
            out.write(f'theorem {name}_ok : ({name}.all (fun t => decide ({expr}))) = true := by decide\n')
    out.write('end NinePiles\n')

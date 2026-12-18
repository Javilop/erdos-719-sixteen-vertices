#!/usr/bin/env python3
"""Translate the six JSON certificates to Lean terms at twice the price scale.

The kernel checks the resulting arrays on their full domains. No assertion
about file I/O or about this translation is used as a proof in Lean.
"""
import json
from pathlib import Path
import sys
import itertools

JOBS=[('Dense','dense')]+[(f'A{i}',f'a{i}') for i in range(12,17)]
VARS='ijkl'

def table(row, d, p=0):
    if not row:
        return '0'
    if p == d:
        return str(row[()])
    r=''
    for i in sorted(set(k[0] for k in row)):
        z=table({k[1:]:v for k,v in row.items() if k[0]==i}, d,p+1)
        if z != '0':
            r+=f'if {VARS[p]} = {i} then '+(z if ' ' not in z else '('+z+')')+' else '
    return r+'0'

def show(row,d):
    t=table(row,d)
    return ('fun '+' '.join(k if ('if '+k+' =') in t else '_'+k for k in VARS[:d])+' => '+t) if d else t

def render(typ,stem,root):
    r=json.loads((root/'data'/(stem+'.json')).read_text())
    w=r['weights']
    out=['import Tests16','','/- Prices generated from data/'+stem+'.json. -/','set_option autoImplicit false',
         'namespace Sauer.Links.Order16', '',f'def row{typ} : Prices where']
    for fld,k,dim in [('block','F',0),('twin','ctwin',0),('cross','cross',0),
        ('step','cons',2),('arm','degree',2),('star','stars',3),('pair','pair',4),
        ('present','pairG',1),('absent','pairX',1),('moment','S',0),('face','C',1)]:
        row={}
        for key,v in w.items():
            n,*args=key.split(':')
            if n==k:
                x=tuple(map(int,args))
                assert len(x)==dim
                row[x]=v if fld in ('twin','star') else 2*v
                if fld=='star':
                    a,i,j=x
                    row[a,j,i]=v
        out.append(f'  {fld} := '+show(row,dim))
    row={(c,t):2*sum(w.get(f'spread:{c}:{j}',0) for j in range(t,13-c))
         for c,t in itertools.product(range(1,14),range(14))}
    out.append('  spread := '+show(row,2))
    for k in 'GVP':
        row={(int(v[1:]),):2*num for v,num in r['minima'].items() if v.startswith(k)}
        out.append('  '+k.lower()+' := '+show(row,1))
    for k in 'TF':
        out.append('  '+k.lower()+' := '+str(2*r['minima'][k]))
    out+=['','end Sauer.Links.Order16','']
    return '\n'.join(out)

def run(root,folder,write):
    for typ,stem in JOBS:
        path=folder/('Price'+typ+'.lean')
        s=render(typ,stem,root)
        if write:path.write_text(s)
        if path.read_text()!=s:
            raise ValueError(f'price table mismatch for {stem}')
        print(f'{typ} rates match')

if __name__=='__main__':
    base=Path(__file__).resolve().parents[1]
    run(base,base/'formal','--write' in sys.argv)

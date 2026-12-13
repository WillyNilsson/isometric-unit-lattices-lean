"""Match the tables in the TeX source, the finite verifier and the Lean files.
Inspect the specific source syntax of this version. All proofs are independent
of these consistency checks. ChatGPT/Codex. Directed by Willy Nilsson.
"""
import ast
import re
from pathlib import Path
import verify as v
from contextlib import redirect_stdout
import io

def read(p):
    return Path(p).read_text(encoding="utf-8")

def check(tex, data, tables):
    if not __debug__:
        raise RuntimeError("Run without -O")
    f = re.findall(r'(?m)^ +(\d+)&(\d+)&([0-9^*&]+)(?:\\\\)?$', tex)
    assert len(f) == 4
    for (p,x,vals),(p0,x0) in zip(f,[(43,8),(71,4),(97,41),(113,79)]):
        p,x=int(p),int(x)
        assert (p,x) == (p0,x0)
        expected = []
        sq = {a*a%p for a in range(p)}
        for d in v.D[:2]:
            for a in v.radicands(x,p):
                z = d*a%p
                expected.append(str(z)+('^*' if z not in sq else ''))
        assert [x.strip() for x in vals.split("&")] == expected
    print("PASS four local rows and 24 square flags")
    nd=r'\(-?\d+,-?\d+,-?\d+\)'
    u=re.findall(r'(?m)^(\d*) *& \$('+nd+r')\$ & \$('+nd+r')\$ & \$(-?1)\$\\\\',tex)
    # The leading column of the last two rows of each block is blank.
    assert len(u)==9
    for j,(d,a,b,n) in enumerate(u):
        assert d==(str(v.D[j//3]) if j%3==0 else '')
        assert [ast.literal_eval(a),ast.literal_eval(b),int(n)] == v.units[j]
    lean = re.findall(r'(?m)^ +\| [0-7_] => (\(\(.*\)\))$',data)
    assert [ast.literal_eval(u) for u in lean] == [(a,c) for a,c,n in v.units]
    print("PASS nine coefficient pairs and TeX norm signs")
    record = r'(\d+)&(\d+)&(\d+)&(\d+)&(\d+)&\\texttt\{([01]{11})\}'
    f = re.findall(r'(?m)^'+record+' & '+record+r'\\\\$',tex)
    l = re.findall(r'⟨(\d+), by norm_num, (\d+), (\d+), (\d+), (\d+), 0b([01]{11}), by decide \+kernel⟩',tables)
    assert len(f)==11 and len(l)==22
    def ints(a): return (*map(int,a[:5]),a[5])
    pivots=[]
    for j,e in enumerate([1,-1]):
        block = v.rows[e]
        assert [ints(row[j*6:j*6+6]) for row in f]==block
        assert [ints(row) for row in l[j*11:(j+1)*11]]==block
        piv={}
        for *_,bits in block:
            y=int(bits,2)
            while y and y.bit_length()-1 in piv:
                y^=piv[y.bit_length()-1]
            assert y
            piv[y.bit_length()-1]=y
        assert len(piv)==11 and ','.join(map(str,piv)) in tex
        pivots.append(list(piv))
    print("PASS 22 full rows in three representations and both pivot sequences",pivots)
    mix=re.findall(r'(?m)^ +\| (true|false), [\d_]+ => (\[[\d ,]+\])$',data)
    assert len(mix)==22
    for j,(b,S) in enumerate(mix):
        assert b==('true' if j<11 else 'false')
        for i,(*_,row) in enumerate(v.rows[1 if b=='true' else -1]):
            assert sum(int(row[k]) for k in ast.literal_eval(S))%2 == (i==j%11)
    print("PASS both binary inverses used by Lean")

if __name__=="__main__":
    src=read("paper.tex")
    a,b=read("Twin/Data.lean"),read("Twin/Tables.lean")
    check(src,a,b)
    for old,new in (('39^*','39'),('2378','2379'),('11011101011','01011101011')):
        assert old in src
        try:
            with redirect_stdout(io.StringIO()):
                check(src.replace(old,new,1),a,b)
        except AssertionError: pass
        else: raise SystemExit("Undetected mutation")
    print("PASS three single-entry transcription errors detected")

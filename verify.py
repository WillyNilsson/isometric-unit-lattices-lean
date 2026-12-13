"""Degree-12 counterexample. Python 3.10+ and the standard library.
Technical work by ChatGPT/Codex. Directed by Willy Nilsson.
Verify the finite certificate, independently of PARI or a search database.
Run with 'python3 -B verify.py'. All tests are exact, with no numerical logs.
"""
D = (3, 29, 87)
B = (12, 7, 1)
N = 533
H = 87
units = [
[(2378,3372,-4236),(172,256,-316),1],
[(73390,-18132,-32664),(8664,-2140,-3856),1],
[(788,1224,-312),(34,-2,-68),1],
[(451,1238,498),(5,15,8),-1],
[(6164,8836,-11044),(150,214,-268),-1],
[(59181,-14614,-26338),(2247,-555,-1000),1],
[(209266,89088,-206016),(3928,1000,-3328),1],
[(2469635884,-5080494108,-3579703392),(97334002,9651846,-24625352),1],
[(2945950585336,8255867178024,3674371304448),(22193396010,62217327478,27692919564),1],
]

rows = {
  1: [
    (97, 41, 2, 44, 21, '11011101011'),
    (113, 9, 23, 39, 91, '01111100101'),
    (197, 158, 41, 25, 61, '01010111000'),
    (337, 143, 87, 152, 223, '10010000110'),
    (421, 116, 198, 96, 295, '11010100001'),
    (433, 425, 199, 38, 179, '01010111001'),
    (461, 434, 29, 131, 343, '10010011010'),
    (617, 346, 154, 43, 235, '10000110011'),
    (701, 388, 245, 231, 463, '00000001010'),
    (757, 294, 319, 337, 358, '11001100100'),
    (797, 100, 261, 292, 491, '01010001010'),
  ],
 -1: [
    (97, 41, 2, 27, 45, '11011010100'),
    (113, 79, 35, 45, 91, '11110101101'),
    (197, 95, 51, 25, 22, '10101111001'),
    (281, 47, 25, 132, 117, '11110001010'),
    (337, 143, 87, 25, 237, '10010100010'),
    (421, 116, 198, 161, 53, '11010011111'),
    (433, 425, 199, 12, 206, '01010010100'),
    (461, 266, 63, 108, 118, '01110010010'),
    (617, 16, 67, 62, 235, '01000001011'),
    (701, 485, 93, 231, 172, '00100001100'),
    (769, 594, 104, 194, 90, '11000010100'),
  ]
}

from math import gcd, isqrt, prod

def prime(p):
    return p >= 2 and all(p % i for i in range(2, isqrt(p)+1))

def at(v,x):
    return v[0] + x*(v[1]+x*v[2])

def f(x):
    return x**3+x**2-2*x-1

def times(u,v):
    a,b,c = u
    d,e,g = v
    return (a*d+b*g+c*(e-g),
            a*e+b*(d+2*g)+c*(2*e-g),
            a*g+b*(e-g)+c*(d-e+3*g))

def times_scalar(t,v):
    return tuple(t*x for x in v)

def add(*args):
    return tuple(map(sum,zip(*args)))

one = (1,0,0)
theta = (0,1,0)

def poly(v,x):
    return add(times_scalar(v[0],one),times_scalar(v[1],x),
               times_scalar(v[2],times(x,x)))

def next_root(x):
    return add(times(x,x),(-2,0,0))

def identities():
    roots = [theta,next_root(theta),next_root(next_root(theta))]
    assert next_root(roots[2]) == theta
    for x in roots:
        assert add(times(x,times(x,x)), times(x,x), times_scalar(-2,x),
                   (-1,0,0)) == (0,0,0)
    b = [poly(B,t) for t in roots]
    a = [times(b[i],b[(i+1)%3]) for i in range(3)]
    assert times(b[0],times(b[1],b[2])) == (N,0,0)
    assert times(a[0],times(a[1],a[2])) == (N*N,0,0)
    assert prod(D) == H*H
    assert len(set(D)) == 3 and min(D) > 1
    assert all(d % (i*i) for d in D for i in range(2,isqrt(d)+1))
    assert len(units) == 9
    for k,(A,C,n) in enumerate(units):
        w = times_scalar(D[k//3],a[0])
        assert n in (1,-1)
        assert add(times(A,A),times_scalar(-1,times(w,times(C,C)))) == (4*n,0,0)
    print("B norm",N,"a_0",a[0],"D",D,"H",H)
    print("PASS cubic cycle, square products and 9 exact relative norm identities")

def roots_mod(x,p):
    return (x,(x*x-2)%p,((x*x-2)**2-2)%p)

def radicands(x,p):
    b = [at(B,t)%p for t in roots_mod(x,p)]
    return [b[j]*b[(j+1)%3]%p for j in range(3)]

def bit(x,p):
    z = pow(x,(p-1)//2,p)
    assert z in (1,p-1)
    return int(z != 1)

def row(e,p,x,r,s,t):
    assert e in (1,-1)
    assert prime(p) and p % 4 == 1 and gcd(14*H*N,p)==1
    assert 0 < x < p and f(x)%p == 0 and (3*x*x+2*x-2)%p
    xs = roots_mod(x,p)
    a = radicands(x,p)
    R = (r,s,t)
    assert (r*s*t-H*N)%p == 0
    z = list(xs[:2])
    for j in range(3):
        q = (e*j)%3
        assert 0 < R[j] < p and (R[j]**2-D[j]*a[q])%p == 0
        for A,C,n in units[3*j:3*j+3]:
            v = (at(A,xs[q])+R[j]*at(C,xs[q]))*pow(2,-1,p)%p
            z.append(v)
    assert bit(-1,p)==0 and len(z)==11
    return ''.join(str(bit(v,p)) for v in z)

def select(rows):
    echelon = {}
    chosen = []
    for *data, word in rows:
        mask = int(word,2)
        while mask:
            i = mask.bit_length()
            if i in echelon:
                mask ^= echelon[i]
            else:
                echelon[i] = mask
                chosen.append((*data,word))
                break
        if len(chosen)==11:
            break
    assert len(chosen)==11
    return chosen

def local_checks():
    # Irreducibility of the two quadratic steps. Nonzero nonsquares
    # modulo a prime cannot be squares of p-adic integers.
    for p,x,J in [(43,8,[39,21,41]),(71,4,[4,44,41]),
                  (97,41,[4,93,50]),(113,79,[95,86,104])]:
        assert prime(p) and f(x)%p == 0 and (3*x*x+2*x-2)%p
        a = radicands(x,p)
        assert [D[0]*a[0]%p, D[1]*a[1]%p, D[1]*a[2]%p] == J
        squares = {i*i%p for i in range(p)}
        if p==43:
            assert J[0] not in squares
        if p==71:
            assert J[0]==2**2 and not squares.intersection(J[1:])
        if p==97:
            assert (2**2-J[0])%p == (27**2-J[2])%p == 0
            assert not squares.intersection({D[0]*a[j]%p for j in (1,2)})
        if p==113:
            assert (35**2-J[0])%p == (45**2-J[2])%p == 0
            assert J[1] not in squares
    print("PASS both extension degrees and all three exclusions by direct square sets")

def verify():
    if not __debug__:
        raise RuntimeError("Run without -O so validation is enabled")
    identities()
    local_checks()
    assert f(3)%29 == 0 and (3*3**2+2*3-2)%29 and prime(29)
    assert radicands(3,29) == [9,12,3]
    assert [bit(z,29) for z in radicands(3,29)] == [0,1,1]
    print("PASS distinct square classes from p=29 and cyclic shifts")
    for e in [1,-1]:
        assert len(rows[e]) == 11
        for p,x,r,s,t,word in rows[e]:
            assert row(e,p,x,r,s,t) == word
        assert select(rows[e]) == rows[e]
        # Independent check of invertibility, by all nonempty column products.
        for j in range(1,1<<11):
            assert any((j & int(q[-1],2)).bit_count()%2 for q in rows[e])
        # Each possible cyclic shift of theta fails for the opposite field.
        for i in range(3):
            assert any(bit(D[j]*radicands(x,p)[(i-e*j)%3],p)
                       for p,x,*_ in rows[e] for j in range(2))
        print("PASS orientation %+d. 11 exact rows, rank 11, 2047 nonempty products, 3 shifts."%e)

if __name__ == "__main__":
    verify()

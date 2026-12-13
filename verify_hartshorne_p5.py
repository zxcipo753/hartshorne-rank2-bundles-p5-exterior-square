"""Exact checks for exterior squares, cohomology and extension in dimensions four and five.

The two arithmetic methods use a quadratic trace and a Todd integral.
Controls mutate a single certificate field and check its individual diagnostic.
Only the Python standard library is needed.
"""

from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, factorial, gcd


def require(ok, diagnostic):
    if not ok:
        raise RuntimeError(diagnostic)


def binomial(n, k):
    v = 1
    for j in range(k):
        v = v * (n - j) // (j + 1)
    return v


def multiply(a, b, n):
    return tuple(sum(a[j] * b[i-j] for j in range(i+1)) for i in range(n+1))


def todd(n):
    # Reciprocal series of (1-exp(-H)) divided by H.
    g = tuple(Q((-1)**i, factorial(i+1)) for i in range(n+1))
    inv = [Q(1)]
    for i in range(1, n+1):
        inv.append(-sum(g[j] * inv[i-j] for j in range(1, i+1)))
    out = (1,) + (0,) * n
    for unused in range(n+1):
        out = multiply(out, inv, n)
    for t in range(-n-2, n+3):
        require(sum(out[n-j]*Q(t**j, factorial(j)) for j in range(n+1))
                == binomial(t+n, n), "Todd pairing disagrees on a line")
    return out


def trace_products(c, b, start, step, n):
    a, d = 1, 0
    result = [2]
    for i in range(n):
        v = start + i*step
        a, d = a*v-b*d, a+(v+c)*d
        result.append(2*a+c*d)
    return result


def chi(n, c, b, t):
    return Q(trace_products(c, b, t+1, 1, n)[n], factorial(n))


def valid(n, c, b):
    return all(a % factorial(i) == 0 for i, a in
               enumerate(trace_products(c, b, 0, -1, n)))


def period(n, c):
    m = factorial(n)
    flags = tuple(valid(n, c, b) for b in range(m))
    d = next(t for t in range(1, m+1) if m % t == 0
             and all(flags[i] == flags[i % t] for i in range(m)))
    return d, tuple(i for i in range(d) if flags[i])


def projection(row, modulus):
    d, residues = row
    return tuple(i for i in range(modulus)
                 if any((i-j) % gcd(d, modulus) == 0 for j in residues))


def rr4(c, b):
    if c == 0:
        return (b*(b+1), b*(b-11), b*b-35*b+24)
    return (b*(b+2), b*(b-4), b*b-22*b+12)


def sym_index(n, c, b, t, m):
    # Independent trace over the weights i*alpha+(m-i)*beta.
    a_sum = d_sum = 0
    for i in range(m+1):
        a, d = 1, 0
        v = 2*i-m
        for j in range(1, n+1):
            u = (m-i)*c+t+j
            a, d = u*a-b*v*d, v*a+(u+c*v)*d
        d_sum += d
        a_sum += a
    require(d_sum == 0, "unpaired symmetric weights")
    return Q(a_sum, factorial(n))


def moment_sweep(f):
    for n in range(4, 8):
        f["td"+str(n)] = todd(n)
        for c in (0, -1):
            f["res"+str(n)+str(-c)] = period(n, c)
    for n, c in product((5, 6), (0, -1)):
        f["positive"+str(n)+str(-c)] = tuple(b for b in range(1, 81)
                                               if valid(n, c, b))
        for d in (12, 24, 60):
            row = f["res"+str(n)+str(-c)]
            g = gcd(d, row[0])
            projected = projection(row, d)
            direct = tuple(sorted({i % d for i in range(d*row[0]//g)
                                   if valid(n, c, i)}))
            require(projected == direct, "residue projection inconsistency")
    f["trace0"] = tuple(trace_products(0, 3, 0, -1, 7))
    f["trace1"] = tuple(trace_products(-1, 4, 0, -1, 7))
    f["hm6"] = chi(6, -1, 4, -6)
    f["hm5"] = tuple(chi(5, -1, 4, i) for i in range(-5, 2))
    f["hm4"] = tuple(chi(4, -1, 4, i) for i in range(-4, 2))
    f["ad0"] = tuple(chi(5, 0, 15, t)+binomial(t+5, 5) for t in range(-3, 2))
    f["sym3"] = tuple(sym_index(5, -1, 4, t, 3) for t in range(-3, 2))
    count = 0
    for c, b in product((0, -1), range(-48, 97)):
        require(tuple(12*chi(4, c, b, t) for t in (-2, -1, 0))
                == rr4(c, b), "four-plane Euler evaluation")
        for n in range(4, 8):
            numerator = trace_products(c, b, 0, -1, n)
            co = tuple(Q(x, factorial(i)) for i, x in enumerate(numerator))
            for t in range(-9, 7):
                value = sum(x*binomial(t+n, n-i) for i, x in enumerate(co))
                require(value == chi(n, c, b, t), "Newton transform")
                require(value-chi(n, c, b, t-1) == chi(n-1, c, b, t),
                        "restriction difference")
                require(value == (-1)**n*chi(n, c, b, -t-n-1-c),
                        "reflection sign")
                count += 1
    f["indices"] = count
    count = 0
    for n, c, b in product(range(4, 8), (0, -1), range(-24, 81)):
        if not valid(n, c, b):
            continue
        co = tuple(v//factorial(i) for i, v in
                   enumerate(trace_products(c, b, 0, -1, n)))
        det = tuple(binomial(c, i) for i in range(n+1))
        old, cur = (1,) + (0,)*n, co
        for m in range(13):
            row = old if not m else cur
            for t in (-9, -3, -1, 0, 4):
                value = sum(x*binomial(t+n, n-i) for i, x in enumerate(row))
                require(value == sym_index(n, c, b, t, m),
                        "binary recurrence and weight sum differ")
                count += 1
            if m:
                # Adams substitution in the integral coordinate w = exp(H)-1.
                step = tuple([0] + [binomial(m, j) for j in range(1, n+1)])
                power = (1,) + (0,)*n
                adams = (0,)*(n+1)
                for coefficient in co:
                    adams = tuple(x+coefficient*y for x, y in zip(adams, power))
                    power = multiply(power, step, n)
                for t in (-9, -3, -1, 0, 4):
                    lifted = sum(x*binomial(t+n, n-i) for i, x in enumerate(adams))
                    require(lifted == chi(n, m*c, m*m*b, t), "Adams index substitution")
                new = tuple(x-y for x, y in
                            zip(multiply(cur, co, n), multiply(old, det, n)))
                old, cur = cur, new
    f["symmetric"] = count


def profiles(n, low=(1, 1)):
    if n == 0:
        yield ()
        return
    for a in range(1, n//2+1):
        for b in range(a, n-a+1):
            if (a, b) >= low and a+b >= 3:
                for tail in profiles(n-a-b, (a, b)):
                    yield ((a, b),) + tail


def block_defect(central, blocks):
    labels = [(central, central)] if central else []
    for a, b in blocks:
        labels.extend(((a, b), (b, a)))
    inside = mixed = 0
    for i, (a, b) in enumerate(labels):
        inside += max(0, 10*comb(a, 2)-5*a*b+comb(b, 2))
        for u, v in labels[:i]:
            mixed += max(0, 10*a*u-5*(a*v+b*u)+b*v)
    return inside, mixed


def slack(p):
    return 14*p - (5*comb(2*p+1, 2)-comb(2*p, 2)
                   -10*comb(p, 2)-5*comb(p+1, 2))


def distribution_checks(f):
    for p in range(1, 256):
        require(slack(p) == p*(11-p)//2, "square-zero identity expansion")
        require(6*p > slack(p), "cross Tor must dominate the complement")
    f["slacks"] = tuple(slack(p) for p in range(1, 13))
    f["inside"] = block_defect(0, ((2, 3),))
    f["mixed"] = block_defect(0, ((3, 4),))
    f["three"] = block_defect(3, ((1, 2),))
    counts, survivors, rejected = [], [], []
    for p in range(4, 12):
        brackets = []
        for k in (0, *range(3, p)):
            for parts in profiles(p-k):
                b = sum(block_defect(k, parts))
                brackets.append(b)
                if b <= slack(p):
                    survivors.append((p, k, parts, b))
        counts.append(len(brackets))
        rejected.append(min(b for b in brackets if b > slack(p)))
    f["lists"] = tuple(counts)
    f["survivors"] = tuple(survivors)
    f["cutoffs"] = tuple(rejected)
    f["gaps"] = tuple(comb(p+1, 2)+b-slack(p) for p, k, parts, b in survivors)
    # For the remaining pair an inactive z restricts the image to two endomorphism blocks.
    p, _, ((u, v),), _ = survivors[0]
    require(u*v < 5, "no inactive letter forced on the fixed hyperplane")
    source, target = u*v*(5-1), u*u+v*v
    cap = slack(p)-comb(p+1, 2)
    f["fixed_hyperplane"] = (source, target, source-target, cap)
    central = []
    lifted = []
    adjacent = []
    gap2 = []
    for b in range(-96, 97):
        x, y, z = (chi(4, 0, b, t) for t in (-2, -1, 0))
        if x.denominator == 1 and x > 0 and -y >= x:
            central.append((b, int(x)))
        if x.denominator == 1 and 4 <= x <= 11 and -y >= 0:
            lifted.append((b, int(x), int(x+y)))
        if x <= 0:
            gap2.append((b, int(z)))
        x, y, z = (chi(4, -1, b, t) for t in (-2, -1, 0))
        for p, k, parts, defect in survivors:
            for a in sorted(set(parts[0])):
                if x == 2*a and p-a-y >= 0:
                    adjacent.append((p, a, b, int(p-a-y)))
    f["central"] = tuple(central)
    f["lifted"] = tuple(lifted)
    # Retain both index candidates above, then impose Switzer's condition at c = 0.
    require(tuple((b, p) for b, p, a in lifted if b*b*(b+1) % 24 == 0) == ((8, 6),),
            "single-degree candidates after Switzer divisibility")
    require(tuple(b*b*(b+1) % 24 for b in (3, 8, 11)) == (12, 0, 12),
            "even first Chern class divisibility residues")
    f["boundintervals"] = tuple((p+a, sum(2+i for i in range(p)))
                                  for b, p, a in lifted)
    for p in range(4, 12):
        for a in range(1, p):
            for width in range(2, 41):
                high = 7
                generators = [high-width]*a+[high]*(p-a)
                require(sum(high+2+i-t for i, t in enumerate(generators))
                        == p*(p+3)//2+a*width, "two-degree length identity")
    f["adjacent"] = tuple(adjacent)
    f["smallerblock"] = (5*2*2-comb(2, 2)-10*comb(2, 2),
                         (2-chi(4, -1, 6, -1))*(1-chi(4, -1, 6, 0)))
    f["gap2"] = tuple(gap2)
    f["mixedfloor"] = 5*2*3-comb(3, 2)-10*comb(2, 2)
    f["productcap"] = (3-chi(4, -1, 6, -1))*(1-chi(4, -1, 6, 0))
    f["plane"] = tuple(chi(4, 0, b, 0) for b in (-1, 0))
    for b in (-1, 0):
        for t in range(-2, 8):
            z = binomial(t+4, 4)+binomial(t+6, 4)-chi(4, 0, b, t+1)
            require(z == (b+1)*binomial(t+4, 2),
                    "zero locus constant")
            value = lambda i: binomial(i+4, 4)+binomial(i+6, 4)-chi(4, 0, b, i+1)
            require(value(t+2)-2*value(t+1)+value(t) == b+1, "section degree")
    f["squaretest"] = tuple(24*a+1 for a in range(1, 5))


def shifted_moment(m, w):
    d = (m, m-w, m-2*w, m-2*w, m-2*w)
    g = (-sum(d)-w, -sum(d)+w)
    u = tuple(2*i*w-m-w for i in (0, 1, 1, 2, 2))

    def power(j):
        return sum(t**j - sum((t+2*i)**j for i in d)
                   + sum((t+2*i+2*k)**j for i, k in combinations(d, 2))
                   for t in g)-2*sum(t**j for t in u)

    return Q(2*power(4)-power(2)**2, 32)


def triangle(v):
    return tuple(sorted(a+b for a, b in combinations_with_replacement(v, 2)))


def ci_checks(f):
    f["triangles"] = tuple(comb(i+1, 2) for i in range(1, 6))
    f["twoequal"] = triangle((0, 0, 1, 1, 2))
    f["missingmom"] = tuple(shifted_moment(i, 1) for i in range(5))
    f["radicand"] = 12**2+4
    # A grid of more than four points per variable identifies degree-four polynomials.
    for m, w in product(range(-3, 5), repeat=2):
        require(shifted_moment(m, w) == 3*m*m*w*w+6*m*w**3-Q(99*w**4, 4),
                "centered fourth moment")
    for w in range(1, 101):
        require(shifted_moment(1+2*w, w) == Q(3*w*w*(148-(w-12)**2), 4) != 0,
                "complete intersection surviving shape")
    candidates = []
    for t in range(1, 25):
        for a, b in combinations_with_replacement(range(1, 25), 2):
            rhs = sorted(i+j for i in (0, t, 2*t) for j in (0, 0, 0, a, b))
            # Recover the sorted five nonnegative addends by deleting pair sums.
            values = [0]
            rhs.remove(0)
            while rhs and len(values) < 5:
                x = rhs[0]
                if any(rhs.count(y) < (values+[x]).count(y-x)
                       for y in [x+u for u in values+[x]]):
                    break
                values.append(x)
                for y in values:
                    rhs.remove(x+y)
            if not rhs:
                candidates.append((t, a, b, tuple(values)))
    require(all((a, b, v) == (t, 2*t, (0, 0, t, t, 2*t))
                for t, a, b, v in candidates), "pair-sum reconstruction")
    f["cihits"] = len(candidates)
    f["ciends"] = (candidates[0], candidates[-1])
    f["midrank"] = 2*(comb(5, 2)-comb(5, 1)+1)
    f["syzygy"] = tuple(comb(5, i) for i in range(6))
    f["minrank"] = next(i for i in range(10) if comb(i+1, 2) == 15)
    f["cross"] = tuple(6*i-slack(i) for i in (1, 2, 3, 10))
    f["curvilinear"] = tuple(h for h in range(1, 100) if -2+h == 0)


def increment(v, j, x):
    v[j] = v.get(j, 0)+x
    if not v[j]:
        del v[j]


def integer_rank(columns):
    # Fraction-free sparse elimination. Normalize content after each elimination.
    pivots = {}
    for column in columns:
        v = dict(column)
        while v:
            i = min(v)
            if i not in pivots:
                pivots[i] = v
                break
            w = pivots[i]
            a, b = v[i], w[i]
            v = {j: b*t for j, t in v.items()}
            for j, t in w.items():
                increment(v, j, -a*t)
            g = 0
            for t in v.values():
                g = gcd(g, t)
            if g > 1:
                v = {j: t//g for j, t in v.items()}
    return len(pivots)


def tor_sample(p, edges):
    actions = []
    for terms in edges:
        a = {}
        for i, j in terms:
            require(0 <= i < j < p, "invalid skew pair")
            a.setdefault(i, []).append((j+p, 1))
            a.setdefault(j, []).append((i+p, -1))
        actions.append(a)
    actions += [{} for unused in range(5-len(actions))]

    def differential(d, x, y, letters):
        result = {}
        for pos, h in enumerate(letters):
            remaining = letters[:pos]+letters[pos+1:]
            for toggle, (u, v) in enumerate(((x, y), (y, x))):
                for z, sign in actions[h].get(u, ()):
                    if d == 1 and z == v:
                        continue
                    target = (min(z, v), max(z, v), remaining)
                    parity = pos+toggle*(d-1)+(d == 1 and z > v)
                    increment(result, target, sign*(-1)**parity)
        return result

    one, tt, tb = {}, [], []
    for x, y in combinations_with_replacement(range(2*p), 2):
        for h in range(5):
            one[x, y, (h,)] = differential(1, x, y, (h,))
    for x, y in combinations(range(2*p), 2):
        for letters in combinations(range(5), 2):
            col = differential(2, x, y, letters)
            square = {}
            for dest, a in col.items():
                for pos, b in one[dest].items():
                    increment(square, pos, a*b)
            require(not square, "diagonal Koszul square")
            if y < p:
                tt.append(col)
            elif x < p:
                tb.append(col)
            else:
                require(not col, "bottom pair boundary")
    r1, rtt, rtb = integer_rank(one.values()), integer_rank(tt), integer_rank(tb)
    q = comb(2*p, 2)-r1
    v = len(one)-r1-rtt-rtb
    require(v-q == 14*p-slack(p) + 10*comb(p, 2)-rtt+5*comb(p+1, 2)-rtb,
            "Tor dimensions disagree with block counts")
    return q, v, r1, rtt, rtb


def projected_pencil_rank(first, second):
    # Coefficients of the actions 01, 02, 12, with images in columns.
    def skew(a, b, c):
        return ((0, -a, -b), (a, 0, -c), (b, c, 0))

    basis = tuple(product(range(3), repeat=2))
    identity = tuple(int(u == b) for u, b in basis)
    matrix = []
    # The e_1 and e_2 blocks are the upper triangles of the symmetrizations
    # of -A_2 X and A_1 X. Each column takes X to be one matrix unit.
    for sign, action in ((-1, skew(*second)), (1, skew(*first))):
        for i, j in combinations_with_replacement(range(3), 2):
            matrix.append([sign*(action[i][u]*(j == b) + action[j][u]*(i == b))
                           for u, b in basis])
    require(len(matrix) == 12 and all(len(row) == 9 for row in matrix),
            "projected pencil matrix dimensions")
    require(all(sum(a*t for a, t in zip(row, identity)) == 0 for row in matrix),
            "identity tensor outside the projected pencil kernel")
    rank = integer_rank({i: a for i, a in enumerate(col) if a} for col in zip(*matrix))
    require(rank <= 8, "projected pencil rank exceeds eight")
    return rank


def pencil_checks(f):
    coordinate = projected_pencil_rank((1, 0, 0), (0, 1, 0))
    dt = comb(3, 2)*comb(5-2, 2)
    db = 2*comb(4, 2)-coordinate
    require(dt == 30-f["pencil"][3] == 9 and db == 30-f["pencil"][4] == 4,
            "coordinate pencil losses versus full differentials")
    require(dt+db == 13 > slack(3) == 12, "length-six pencil contradiction")
    ranks = []
    for a, b in combinations(product((-1, 0, 1), repeat=3), 2):
        if any(a[i]*b[j] != a[j]*b[i] for i, j in combinations(range(3), 2)):
            ranks.append(projected_pencil_rank(a, b))
    f["pencil_projection"] = (coordinate, len(ranks), min(ranks), max(ranks))


def tor_sweep(f):
    f["onepair"] = tor_sample(1, [])
    f["twopairs"] = tor_sample(2, [])
    f["chain"] = tor_sample(2, [[(0, 1)]])
    f["pencil"] = tor_sample(3, [[(0, 1)], [(0, 2)]])
    pencil_checks(f)
    f["fullthree"] = tor_sample(3, [[(0, 1)], [(0, 2)], [(1, 2)]])
    f["star"] = tor_sample(4, [[(0, 1)], [(0, 2)], [(0, 3)]])
    f["hyper"] = tor_sample(4, [[(0, 2)], [(1, 3)], [(0, 3), (1, 2)]])
    f["four"] = tor_sample(4, [[(0, 2)], [(1, 3)], [(0, 3)], [(1, 2)]])
    require(10*comb(4, 2)-f["four"][3] >= f["fixed_hyperplane"][2] > f["fixed_hyperplane"][3],
            "full cross action versus fixed-hyperplane bound")
    histogram = {}
    for n in range(2, 5):
        allowed = bad = 0
        for j in range(1, min(5, comb(n, 2))+1):
            for entries in combinations(combinations(range(n), 2), j):
                q, v, r1, rtt, rtb = tor_sample(n, [[e] for e in entries])
                if v <= q+14*n:
                    allowed += 1
                else:
                    bad += 1
        histogram[n] = (allowed, bad)
    f["graphrows"] = tuple(histogram.values())


def compositions(n):
    if n == 0:
        yield ()
        return
    for i in range(1, n+1):
        for tail in compositions(n-i):
            yield (i,) + tail


def spectrum_sweep(f):
    for c in (0, -1):
        census = []
        for b in range(1, 25):
            if not valid(5, c, b):
                continue
            values = []
            for r in (range((b+1)//2) if c == 0 else (b//2,)):
                for counts in compositions(r):
                    pos = [i+1+c for i, v in enumerate(counts) for j in range(v)]
                    table = sorted(pos + [c-j for j in pos] + [0]*(b-2*r))
                    require(len(table) == b and all(a+d == c for a, d in
                            zip(table, reversed(table))), "spectrum reflection")
                    require(all(0 <= y-x <= 1 for x, y in zip(table, table[1:])),
                            "spectrum support disconnected")
                    values.append(sum(max(0, j+1) for j in table))
            census.append((b, len(values), min(values), max(values)))
        f["spec"+str(-c)] = tuple(census)


def matrix_product(a, b):
    return tuple(tuple(sum(i*j for i, j in zip(row, col)) for col in zip(*b))
                 for row in a)


def monads(f):
    count = symmetric_bad = skew_good = triangular = 0
    unit = tuple(int(i == 0 or i == 3) for i in range(6))
    symmetric_value = sum(unit[i]*unit[(i+3)%6] for i in range(6))
    for entries in product((-1, 0, 1), repeat=9):
        a = tuple(entries[3*i:3*i+3] for i in range(3))
        tr = tuple(zip(*a))
        # D=diag(A,A^t). Check both off-diagonal blocks of J D.
        upper = tr
        lower = tuple(tuple(-v for v in row) for row in a)
        require(all(upper[i][j]+lower[j][i] == 0
                    for i, j in product(range(3), repeat=2)), "skew composite")
        da = matrix_product(tr, tr)
        db = matrix_product(a, a)
        require(da == tuple(zip(*db)), "quadratic self pairing")
        skew_good += 1
        if all(a[i][j] == 0 for j, i in combinations(range(3), 2)):
            triangular += 1
            require((a[0][0], a[1][0], a[2][0]) == (a[0][0], 0, 0),
                    "coordinate eigenvector")
        # Symmetric hyperbolic form, coefficient of u_0*v_0 in the first diagonal.
        symmetric_bad += (symmetric_value != 0)
        count += 1
    f["linear"] = (count, skew_good, symmetric_bad, triangular)
    inv = (1, 0, 1, 0, 1)
    power = (1, 0, 0, 0, 0)
    coeffs = []
    for r in range(1, 65):
        power = multiply(power, inv, 4)
        require(power[4] == comb(r+1, 2), "split monad virtual fourth class")
        if r in (1, 2, 3, 9, 64):
            coeffs.append(power[4])
    f["splitc4"] = tuple(coeffs)
    failures = []
    for r, d in product(range(1, 33), range(1, 13)):
        def moment(j):
            return 2*r*(2**j-6)-2*(10*r-1)*d**j
        failures.append(2*moment(4)-moment(2)**2)
    f["omega"] = (len(failures), max(failures), min(failures),
                  sum(t == 0 for t in failures))
    f["omegaedge"] = tuple(failures[i] for i in (0, 1, 2, 12, 24))
    f["nullrank"] = 6-1-1


EVEN6 = (360, (0, 20, 36, 44, 56, 71, 80, 95, 104, 116, 119, 135, 140,
              144, 164, 176, 180, 191, 200, 215, 216, 224, 236, 239, 260,
              279, 284, 296, 311, 320, 324, 335, 344, 351, 356, 359))
ODD6 = (90, (0, 18, 24, 30, 34, 48, 54, 60, 70, 78, 84, 88))
SURVIVORS = ((4, 0, ((2, 2),), 4), (5, 0, ((2, 3),), 2),
             (6, 0, ((3, 3),), 9), (7, 0, ((3, 4),), 10))
SPECTRUM_EVEN = ((3, 2, 3, 3), (8, 8, 8, 11), (11, 32, 11, 21),
                 (12, 32, 12, 22), (15, 128, 15, 36), (20, 512, 20, 56),
                 (23, 2048, 23, 78), (24, 2048, 24, 79))
SPECTRUM_ODD = ((4, 2, 2, 3), (6, 4, 3, 6), (10, 16, 5, 15),
                (12, 32, 6, 21), (16, 128, 8, 36), (18, 256, 9, 45),
                (22, 1024, 11, 66), (24, 2048, 12, 78))


def certificate(f):
    if f["td4"] != (1, Q(5, 2), Q(35, 12), Q(25, 12), 1):
        raise RuntimeError("four-dimensional Todd coefficients")
    if f["td5"] != (1, 3, Q(17, 4), Q(15, 4), Q(137, 60), 1):
        raise RuntimeError("five-dimensional Todd coefficients")
    if f["td6"] != (1, Q(7, 2), Q(35, 6), Q(49, 8), Q(203, 45), Q(49, 20), 1):
        raise RuntimeError("six-dimensional Todd coefficients")
    if f["td7"] != (1, 4, Q(23, 3), Q(28, 3), Q(967, 120), Q(469, 90), Q(363, 140), 1):
        raise RuntimeError("seven-dimensional Todd coefficients")
    if f["res40"] != (12, (0, 3, 8, 11)):
        raise RuntimeError("even four-plane residue class")
    if f["res41"] != (6, (0, 4)):
        raise RuntimeError("odd four-plane residue class")
    if f["res50"] != f["res40"]:
        raise RuntimeError("even fifth integrality condition")
    if f["res51"] != f["res41"]:
        raise RuntimeError("odd fifth integrality condition")
    if f["res60"] != EVEN6:
        raise RuntimeError("even sixth integrality condition")
    if f["res61"] != ODD6:
        raise RuntimeError("odd sixth integrality condition")
    if f["res70"] != EVEN6:
        raise RuntimeError("even seventh residue period")
    if f["res71"] != ODD6:
        raise RuntimeError("odd seventh residue period")
    if f["positive50"] != tuple(t for t in range(1, 81) if t*(t+1) % 12 == 0):
        raise RuntimeError("even positive five-space list")
    if f["positive51"] != tuple(t for t in range(1, 81) if t % 6 in (0, 4)):
        raise RuntimeError("odd positive five-space list")
    if f["positive60"] != (20, 36, 44, 56, 71, 80):
        raise RuntimeError("even positive six-space list")
    if f["positive61"] != (18, 24, 30, 34, 48, 54, 60, 70, 78):
        raise RuntimeError("odd positive six-space list")
    if f["trace0"] != (2, 0, -6, 18, -48, 120, -168, -1512):
        raise RuntimeError("falling trace at even discriminant")
    if f["trace1"] != (2, -1, -6, 30, -120, 480, -1920, 6720):
        raise RuntimeError("falling trace at odd discriminant")
    if f["hm4"] != (-5, 0, 2, 0, -5, -10):
        raise RuntimeError("four-plane HM polynomial")
    if f["hm5"] != (4, -1, -1, 1, 1, -4, -14):
        raise RuntimeError("five-space HM numerical extension")
    if f["hm6"] != Q(-8, 3):
        raise RuntimeError("six-space HM denominator")
    if f["ad0"] != (0, 20, 25, 3, -52):
        raise RuntimeError("traceless endomorphism Euler indices")
    if f["sym3"] != (-137, -52, 52, 137, 167):
        raise RuntimeError("third symmetric power indices")
    if f["indices"] != 18560 or f["symmetric"] != 12350:
        raise RuntimeError("Euler evaluation coverage")
    if f["slacks"] != (5, 9, 12, 14, 15, 15, 14, 12, 9, 5, 0, -6):
        raise RuntimeError("square-zero dimension cutoff")
    if f["inside"] != (1, 1):
        raise RuntimeError("two by three block losses")
    if f["mixed"] != (3, 7):
        raise RuntimeError("three by four block losses")
    if f["three"] != (0, 18):
        raise RuntimeError("central and off-center cross loss")
    if f["lists"] != (2, 2, 5, 8, 14, 21, 33, 49):
        raise RuntimeError("partition enumeration completeness")
    if f["survivors"] != SURVIVORS:
        raise RuntimeError("noncentral degree survivors")
    if f["cutoffs"] != (15, 40, 18, 16, 16, 21, 25, 32):
        raise RuntimeError("least excluded rank deficits")
    if f["gaps"] != (0, 2, 15, 24):
        raise RuntimeError("separated quotient comparisons")
    if f["fixed_hyperplane"] != (16, 8, 8, 4):
        raise RuntimeError("fixed hyperplane inactive-letter bound")
    if f["central"] != ((3, 1),):
        raise RuntimeError("central Euler constraint")
    if f["lifted"] != ((8, 6, 4), (11, 11, 11)):
        raise RuntimeError("single-degree generator bounds")
    if f["boundintervals"] != ((10, 27), (22, 77)):
        raise RuntimeError("central length intervals")
    if f["smallerblock"] != (9, 8):
        raise RuntimeError("two by two adjacent contradiction")
    if f["adjacent"] != ((4, 2, 6, 1), (5, 2, 6, 2)):
        raise RuntimeError("adjacent Euler constraint")
    if f["gap2"] != ((-1, 5), (0, 2)):
        raise RuntimeError("gap two Euler constraint")
    if f["mixedfloor"] != 17:
        raise RuntimeError("degree minus one Tor lower bound")
    if f["productcap"] != 16:
        raise RuntimeError("degree minus one product upper bound")
    if f["mixedfloor"] <= f["productcap"]:
        raise RuntimeError("adjacent strict contradiction")
    if f["squaretest"] != (25, 49, 73, 97):
        raise RuntimeError("adjacent quadratic discriminants")
    if f["plane"] != (5, 2):
        raise RuntimeError("section count in gap two")
    if f["triangles"] != (1, 3, 6, 10, 15):
        raise RuntimeError("extreme triangular multiplicities")
    if f["twoequal"] != (0,)*3+(1,)*4+(2,)*5+(3,)*2+(4,):
        raise RuntimeError("five-generator pair-sum shape")
    if f["missingmom"] != tuple(Q(t, 4) for t in (-99, -63, -3, 81, 189)):
        raise RuntimeError("complete intersection fourth moment")
    if f["radicand"] != 148 or not 12**2 < f["radicand"] < 13**2:
        raise RuntimeError("complete intersection squared integer")
    if f["cihits"] != 12:
        raise RuntimeError("pair-sum reconstruction count")
    if f["ciends"] != ((1, 1, 2, (0, 0, 1, 1, 2)), (12, 12, 24, (0, 0, 12, 12, 24))):
        raise RuntimeError("pair-sum reconstruction endpoints")
    if f["midrank"] != 12:
        raise RuntimeError("complete intersection middle rank")
    if f["syzygy"] != (1, 5, 10, 10, 5, 1):
        raise RuntimeError("regular sequence resolution")
    if f["minrank"] != 5:
        raise RuntimeError("minimal end rank")
    if f["cross"] != (1, 3, 6, 55):
        raise RuntimeError("cross Tor excess")
    if f["curvilinear"] != (2,):
        raise RuntimeError("cyclic string endpoint")
    if f["onepair"] != (1, 15, 0, 0, 0):
        raise RuntimeError("residue pair Tor")
    if f["twopairs"] != (6, 50, 0, 0, 0):
        raise RuntimeError("two residue pairs Tor")
    if f["chain"] != (2, 30, 4, 4, 12):
        raise RuntimeError("one-direction chain Tor")
    if f["pencil"] != (4, 47, 11, 21, 26):
        raise RuntimeError("three-dimensional skew pencil Tor")
    if f["pencil_projection"] != (8, 312, 8, 8):
        raise RuntimeError("projected skew pencil ranks and coverage")
    if f["fullthree"] != (4, 37, 11, 27, 30):
        raise RuntimeError("full three-dimensional skew action")
    if f["star"] != (7, 77, 21, 42, 40):
        raise RuntimeError("star action Tor")
    if f["hyper"] != (7, 65, 21, 44, 50):
        raise RuntimeError("symmetric cross-block Tor")
    if f["four"] != (7, 58, 21, 51, 50):
        raise RuntimeError("full cross-block Tor")
    if f["graphrows"] != ((1, 0), (1, 6), (21, 41)):
        raise RuntimeError("coordinate skew census")
    if f["spec0"] != SPECTRUM_EVEN:
        raise RuntimeError("even reflected spectrum census")
    if f["spec1"] != SPECTRUM_ODD:
        raise RuntimeError("odd reflected spectrum census")
    if f["linear"] != (19683, 19683, 19683, 729):
        raise RuntimeError("linear monad composite census")
    if f["splitc4"] != (1, 3, 6, 45, 2080):
        raise RuntimeError("linear monad fourth class")
    if f["omega"] != (384, -480, -8490457856, 0):
        raise RuntimeError("exterior Euler monad census")
    if f["omegaedge"] != (-480, -6312, -30432, -2112, -4896):
        raise RuntimeError("exterior Euler rank-two moment")
    if f["nullrank"] != 4:
        raise RuntimeError("null-correlation rank")


def exterior_cases(f):
    # Each row changes one mathematical claim in an otherwise verified certificate.
    return (
        ("Todd4-truncate", "td4", f["td4"][:-1], "four-dimensional Todd coefficients"),
        ("Todd5-middle", "td5", (1, 3, 4, 4, Q(137, 60), 1), "five-dimensional Todd coefficients"),
        ("Todd6-Euler-rank", "td6", f["td5"]+(1,), "six-dimensional Todd coefficients"),
        ("Todd7-reverse", "td7", f["td7"][::-1], "seven-dimensional Todd coefficients"),
        ("P4-even-drop11", "res40", (12, (0, 3, 8)), "even four-plane residue class"),
        ("P4-odd-extra2", "res41", (6, (0, 2, 4)), "odd four-plane residue class"),
        ("P5-even-missing8", "res50", (12, (0, 3, 11)), "even fifth integrality condition"),
        ("P5-odd-exclude-HM", "res51", (6, (0,)), "odd fifth integrality condition"),
        ("P6-even-mod60", "res60", (60, projection(EVEN6, 60)), "even sixth integrality condition"),
        ("P6-odd-mod30", "res61", (30, projection(ODD6, 30)), "odd sixth integrality condition"),
        ("P7-even-overrestrict", "res70", (720, EVEN6[1]), "even seventh residue period"),
        ("P7-odd-overrestrict", "res71", (180, ODD6[1]), "odd seventh residue period"),
        ("P5-even-remove3", "positive50", f["positive50"][1:], "even positive five-space list"),
        ("P5-odd-allow2", "positive51", (2,)+f["positive51"], "odd positive five-space list"),
        ("P6-even-allow12", "positive60", (12,)+f["positive60"], "even positive six-space list"),
        ("P6-odd-remove18", "positive61", f["positive61"][1:], "odd positive six-space list"),
        ("trace-zero-use-powers", "trace0", (2, 0, -6, 0, 18, 0, -54, 0), "falling trace at even discriminant"),
        ("trace-odd-sign", "trace1", (2, 1)+f["trace1"][2:], "falling trace at odd discriminant"),
        ("HM4-middle", "hm4", (-5, 0, 1, 0, -5, -10), "four-plane HM polynomial"),
        ("HM5-reflection", "hm5", (4, -1, 1, 1, 1, -4, -14), "five-space HM numerical extension"),
        ("HM6-rounding", "hm6", -3, "six-space HM denominator"),
        ("adjoint-add-trace", "ad0", (0, 20, 25, 4, -46), "traceless endomorphism Euler indices"),
        ("Sym3-only-roots", "sym3", tuple(chi(5, -3, 36, i) for i in range(-3, 2)), "third symmetric power indices"),
        ("Euler-cut-short", "indices", 4*2*145*15, "Euler evaluation coverage"),
        ("slack-allow12", "slacks", f["slacks"][:-1]+(0,), "square-zero dimension cutoff"),
        ("TT-omit-within", "inside", (0, 1), "two by three block losses"),
        ("TT-omit-mixed", "mixed", (3, 0), "three by four block losses"),
        ("TT-forget-central", "three", (0, 0), "central and off-center cross loss"),
        ("degree-list-skip11", "lists", f["lists"][:-1], "partition enumeration completeness"),
        ("reinstate-balanced8", "survivors", SURVIVORS+((8, 0, ((4, 4),), 16),), "noncentral degree survivors"),
        ("allow-equality8", "cutoffs", (15, 40, 18, 16, 12, 21, 25, 32), "least excluded rank deficits"),
        ("quotient-swap-wedge", "gaps", tuple(v-p for p, v in enumerate(f["gaps"], 4)), "separated quotient comparisons"),
        ("omit-inactive-letter", "fixed_hyperplane", (16, 12, 4, 4), "fixed hyperplane inactive-letter bound"),
        ("radical-drop-length", "lifted", ((8, 6, 2), (11, 11, 0)), "single-degree generator bounds"),
        ("forget-socle-shift", "boundintervals", ((10, 21), (22, 66)), "central length intervals"),
        ("adjacent-small-equality", "smallerblock", (8, 8), "two by two adjacent contradiction"),
        ("central-allow-b8", "central", ((3, 1), (8, 6)), "central Euler constraint"),
        ("adjacent-allow-negative-b", "adjacent", ((5, 2, -8, 2),), "adjacent Euler constraint"),
        ("gap-two-forget-minus-one", "gap2", ((0, 2),), "gap two Euler constraint"),
        ("Tor-mixed-symmetric", "mixedfloor", 30-6-10, "degree minus one Tor lower bound"),
        ("duplicate-degree-product", "productcap", 32, "degree minus one product upper bound"),
        ("adjacent-drop-linear-term", "squaretest", (24, 48, 72, 96), "adjacent quadratic discriminants"),
        ("gap-two-H0-rank", "plane", (4, 2), "section count in gap two"),
        ("extreme-use-wedge", "triangles", (0, 1, 3, 6, 10), "extreme triangular multiplicities"),
        ("CI-wrong-repetitions", "twoequal", triangle((0, 0, 1, 2, 2)), "five-generator pair-sum shape"),
        ("CI-floor-quarter", "missingmom", (-25, -16, -1, 20, 47), "complete intersection fourth moment"),
        ("CI-perfect-square", "radicand", 144, "complete intersection squared integer"),
        ("CI-omit-largest", "cihits", 11, "pair-sum reconstruction count"),
        ("CI-missing-maximum-gap", "ciends", f["ciends"][:1], "pair-sum reconstruction endpoints"),
        ("CI-rank-omit-F0", "midrank", 10, "complete intersection middle rank"),
        ("Koszul-use-six", "syzygy", (1, 6, 15, 20, 15, 6, 1), "regular sequence resolution"),
        ("monad-extra-generator", "minrank", 6, "minimal end rank"),
        ("cross-count-once", "cross", tuple(3*i-slack(i) for i in (1, 2, 3, 10)), "cross Tor excess"),
        ("socle-shift-reversed", "curvilinear", (4,), "cyclic string endpoint"),
        ("residue-swap-sign", "onepair", (3, 5, 0, 0, 0), "residue pair Tor"),
        ("residue-omit-cross-products", "twopairs", (2, 30, 0, 0, 0), "two residue pairs Tor"),
        ("chain-kill-action", "chain", f["twopairs"], "one-direction chain Tor"),
        ("pencil-miss-cokernel", "pencil", (4, 46, 11, 21, 27), "three-dimensional skew pencil Tor"),
        ("pencil-ignore-identity-kernel", "pencil_projection", (9,)+f["pencil_projection"][1:],
         "projected skew pencil ranks and coverage"),
        ("full-three-replace-pencil", "fullthree", f["pencil"], "full three-dimensional skew action"),
        ("star-replace-triangle", "star", f["fullthree"], "star action Tor"),
        ("hyperplane-replace-full", "hyper", f["four"], "symmetric cross-block Tor"),
        ("full-replace-hyperplane", "four", f["hyper"], "full cross-block Tor"),
        ("skew-include-six-letters", "graphrows", ((1, 0), (1, 6), (22, 41)), "coordinate skew census"),
        ("spectrum-even-remove-flat", "spec0", SPECTRUM_EVEN[1:], "even reflected spectrum census"),
        ("spectrum-odd-use-even", "spec1", SPECTRUM_EVEN, "odd reflected spectrum census"),
        ("symmetric-composite-zero", "linear", (19683, 19683, 0, 729), "linear monad composite census"),
        ("split-c4-zero-charge-one", "splitc4", (0, 3, 6, 45, 2080), "linear monad fourth class"),
        ("omega-accept-candidate", "omega", (384, 0, -8490457856, 1), "exterior Euler monad census"),
        ("omega-sign-reverse", "omegaedge", tuple(-x for x in f["omegaedge"]), "exterior Euler rank-two moment"),
        ("null-correlation-wrong-rank", "nullrank", 2, "null-correlation rank"),
    )


def record(key, value, alternative):
    require(key not in answers, "duplicate certificate field")
    require(value != alternative, "mutation equals computed value for " + key)
    answers[key] = value
    alternatives[key] = alternative


def binpoly(t, n):
    a = 1
    for j in range(n):
        a *= t - j
    return Q(a, factorial(n))


def mul(a, b, n):
    out = [0] * (n + 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b[:n + 1 - i]):
            out[i + j] += x * y
    return out


def todd_integral_series(n):
    denominator = [Q((-1) ** i, factorial(i + 1)) for i in range(n + 1)]
    q = [1]
    for i in range(1, n + 1):
        q.append(-sum(q[i-j] * denominator[j] for j in range(1, i + 1)))
    result = [1]
    for _ in range(n + 1):
        result = mul(result, q, n)
    return result


def powers(c, b, n):
    seq = [2, c]
    while len(seq) <= n:
        seq.append(c * seq[-1] - b * seq[-2])
    return seq[:n + 1]


def hrr(n, c, b, t):
    ch = [Q(a, factorial(i)) for i, a in enumerate(powers(c, b, n))]
    twist = [Q(t ** i, factorial(i)) for i in range(n + 1)]
    return mul(mul(ch, twist, n), td[n], n)[n]


def index(n, c, b, t):
    # Use the falling product in the formal root variable, independently of td.
    poly = [1]
    for j in range(1, n + 1):
        poly = [x * (t + j) + y for x, y in zip(poly + [0], [0] + poly)]
    return Q(sum(x * y for x, y in zip(poly, powers(c, b, n))), factorial(n))


def coeffs(c, b):
    if c == 0:
        return (2, 2, 2-b, 2-2*b, 2+Q(b*(b-35), 12), 2+Q(b*(b-15), 4))
    return (2, 1, 1-b, 1-Q(3*b, 2), 1+Q(b*(b-22), 12), 1+Q(5*b*(b-10), 24))


def centered(c, b, t):
    x = Q(2*t+6+c, 2)
    delta = Q(c*c-4*b, 4)
    return Q(x**5 + (10*delta-5)*x**3 + (5*delta**2-15*delta+4)*x, 60)


def passes(n, c, b):
    return all(index(n, c, b, t).denominator == 1 for t in range(-n, 1))


def line(n, t):
    return binpoly(t+n, n)


def omega_index(n, p, k):
    return sum((-1)**i * comb(n+1, p-i) * line(n, k-p+i) for i in range(p+1))


def bott(n, p, k):
    if k > p:
        return 0, comb(k-1, p)*comb(k+n-p, n-p)
    if k == 0:
        return p, 1
    if k < p-n:
        return n, comb(-k-1, n-p)*comb(-k+p, p)
    return None, 0


def symmetric_index(m, c, b, t):
    # Pair i and m-i, subtracting neither of the endpoints.
    total = 0
    for i in range((m+1)//2):
        k = m - 2*i
        total += index(5, k*c, k*k*b, t+i*c)
    if m % 2 == 0:
        total += line(5, t+(m//2)*c)
    return total


def virtual_lines(c, b):
    a = []
    for t in range(6):
        a.append(index(5, c, b, t) - sum(v * line(5, t-i) for i, v in enumerate(a)))
    require(all(v.denominator == 1 for v in a), "nonintegral virtual multiplicity")
    return [int(v) for v in a]


def sym_virtual(a, top):
    data = {(0, 0): 1}
    for i, v in enumerate(a):
        nxt = {}
        for (m, j), value in data.items():
            for k in range(top-m+1):
                key = m+k, j-i*k
                nxt[key] = nxt.get(key, 0) + value*int(binpoly(v+k-1, k))
        data = {k: x for k, x in nxt.items() if x}
    return data


def arithmetic():
    record('todd', tuple(td[5]), tuple(td[4]))
    record('roots', tuple(powers(-1, 4, 5)), (2, -1, -7, 11, 17, -60))
    record('chi_even', index(5, 0, 3, 0), -6)
    record('chi_odd', index(5, -1, 4, 0), -5)
    record('line_negative', line(5, -6), 0)
    for c in (0, -1):
        for b in range(-24, 25):
            for n in range(6):
                require(index(n, c, b, 0) == coeffs(c, b)[n], "lower index table")
                for t in range(-n, 1):
                    r = index(n, c, b, t)
                    require(r == hrr(n, c, b, t), "Todd integral versus root polynomial")
                    require(r == (-1)**n * index(n, c, b, -t-n-1-c), "index duality")
                    if n:
                        require(r-index(n, c, b, t-1) == index(n-1, c, b, t), "index restriction")
                    if n == 5:
                        require(r == centered(c, b, t), "centered expression")
            test = b*(b+1-c) % (12-12*c) == 0
            require(passes(4, c, b) == passes(5, c, b) == test, "Schwarzenberger equivalence")
        for n in (4, 5):
            residues = tuple(b for b in range(12) if passes(n, c, b))
            record('r'+str(n)+str(c), residues, residues[:-1])
    for n in range(1, 7):
        for p in range(n+1):
            for k in range(-12, 13):
                q, dim = bott(n, p, k)
                require(omega_index(n, p, k) == (0 if not dim else (-1)**q*dim), "exterior Euler index")
                dual_q, dual_dim = bott(n, n-p, -k)
                require(dual_dim == dim and (not dim or q+dual_q == n), "Bott dual")
    record('bott_middle', bott(4, 2, 0), (1, 1))
    record('bott_gap', bott(4, 2, 2), (0, 10))
    record('bott_positive', bott(4, 2, 3), (0, 6))
    record('bott_negative', bott(4, 2, -3), (0, 10))
    for c in (0, -1):
        for b in range(13):
            if not passes(5, c, b):
                continue
            a = virtual_lines(c, b)
            series = sym_virtual(a, 6)
            for t in range(-5, 1):
                for m in range(7):
                    direct = symmetric_index(m, c, b, t)
                    lifted = sum(x * line(5, j+t) for (u, j), x in series.items() if u == m)
                    require(direct == lifted and direct.denominator == 1, "symmetric power character")
                exterior = sum(v*w*line(5,t-i-j) for i,v in enumerate(a) for j,w in enumerate(a))
                exterior -= sum(v*line(5,t-2*i) for i,v in enumerate(a))
                require(exterior == 2*line(5,c+t), "determinant test")
                end = sum(v*w*line(5,t-i+j) for i,v in enumerate(a) for j,w in enumerate(a))
                require(end == 2*line(5,t)+index(5,0,4*b-c*c,t), "endomorphism roots")
                for p in range(6):
                    left = sum(v*omega_index(5,p,t-i) for i,v in enumerate(a))
                    right = sum((-1)**i*comb(6,p-i)*index(5,c,b,t-p+i) for i in range(p+1))
                    require(left == right and left.denominator == 1, "differentials test")
    record('sym_two', symmetric_index(2,-1,4,1), -4)
    record('det', line(5, -1), 1)
    record('end', 2+index(5,0,15,0), 3)
    record('omega', sum((-1)**i*comb(6,2-i)*index(5,-1,4,i) for i in range(3)), -4)


def add(a, key, v):
    if v:
        a[key] = a.get(key, 0) + v
        if not a[key]:
            del a[key]


def rank(columns):
    pivots = {}
    for raw in columns:
        a = dict(raw)
        while a:
            key = min(a)
            x = a[key]
            if key not in pivots:
                pivots[key] = {k: Q(v, x) for k,v in a.items()}
                break
            for k, v in pivots[key].items():
                add(a, k, -x*v)
    return len(pivots)


def sign(indices):
    return (-1) ** sum(a > b for a, b in combinations(indices, 2))


def wedge(a, b):
    w = a+b
    if len(set(w)) != len(w):
        return {}
    return {tuple(sorted(w)): sign(w)}


def wedge_map(n, pairs, degree):
    for basis in combinations(range(n), degree):
        column = {}
        for pair in pairs:
            for k, v in wedge(pair, basis).items():
                add(column, k, v)
        yield column


def hm_pair(i, k):
    return (i+k) % 5, (i-k) % 5


def hm_columns(t):
    if t == 0:
        return
    for k in (1, 2):
        for triple in combinations(range(5), 3):
            for monomial in combinations_with_replacement(range(5), t-1):
                col = {}
                for i in range(5):
                    a, b = hm_pair(i, k)
                    if a in triple and b in triple:
                        z = next(j for j in triple if j != a and j != b)
                        add(col, (i, tuple(sorted(monomial+(z,)))), sign((a,b,z)))
                yield col


def quadratic_columns(t, mixed):
    # Pull back the linear presentation of the first cohomology module.
    # Keep four squares fixed and use x_0^2 or x_0^2 + x_1*x_2.
    if t < 2:
        return
    for base in hm_columns(1):
        for monomial in combinations_with_replacement(range(5), t-2):
            column = {}
            for (row, (i,)), coefficient in base.items():
                add(column, (row, tuple(sorted(monomial+(i,i)))), coefficient)
                if mixed and i == 0:
                    add(column, (row, tuple(sorted(monomial+(1,2)))), coefficient)
            yield column


def sym_columns():
    # Column i of the alternating adjoint, multiplied by each basis vector of W.
    for i in range(5):
        for w in range(2):
            col = {}
            for h, orientation in ((0, 1), (1, -1)):
                p = hm_pair(i, 2-h)
                add(col, (tuple(sorted((w,h))), tuple(sorted(p))), sign(p)*orientation)
            yield col


def koszul_tensors(t, total):
    # Section basis of C tensor C at twist t, in total degree 'total'.
    if t+total < 0:
        return
    for i in range(3):
        j = total - i
        if 0 <= j <= 2:
            for a in combinations(range(5), 2-i):
                for b in combinations(range(5), 2-j):
                    for m in combinations_with_replacement(range(5), t+total):
                        yield a, b, m


def differential(key):
    a,b,m = key
    out = {}
    for i, x in enumerate(a):
        add(out, (a[:i]+a[i+1:], b, tuple(sorted(m+(x,)))), (-1)**i)
    for j, x in enumerate(b):
        add(out, (a,b[:j]+b[j+1:], tuple(sorted(m+(x,)))), (-1)**(2-len(a)+j))
    return out


def eigencols(t, degree, eig, apply):
    for key in koszul_tensors(t, degree):
        a,b,m = key
        if b < a:
            continue
        v = {key: 1}
        add(v, (b,a,m), eig*(-1)**((2-len(a))*(2-len(b))))
        if not apply:
            yield v
        else:
            image = {}
            for other, coeff in v.items():
                for k, x in differential(other).items():
                    add(image, k, coeff*x)
            yield image


def eigencohom(t, degree, eig):
    size = sum(bool(col) for col in eigencols(t, degree, eig, False))
    return size-rank(eigencols(t,degree,eig,True))-rank(eigencols(t,degree-1,eig,True))


def middle_terms():
    matches = 0
    for i in range(5):
        for j in range(5):
            a = wedge(hm_pair(i,1), hm_pair(j,2))
            b = wedge(hm_pair(i,2), hm_pair(j,1))
            require(a == b, "cyclic composite")
            matches += bool(a)
    record('wedge_diagonal', matches, 0)
    record('adjoint', rank(sym_columns()), 9)
    ranks = tuple(rank(hm_columns(t)) for t in range(5))
    record('hm_ranks', ranks, (0, 20, 65, 173, 350))
    dimensions = tuple(5*comb(4+t,4) for t in range(5))
    record('hm_targets', dimensions, (5, 25, 75, 175, 175))
    h1 = tuple(x-y for x,y in zip(dimensions,ranks))
    record('hm_h1', h1, (2, 0, 0, 0, 0))
    record('hm_h2', tuple((t, 2*bott(4,2,t+2)[1]) for t in range(-8,9)
                          if bott(4,2,t+2)[0] == 2), ((-3,2),))
    record('hm_h3', tuple((-4-t,v) for t,v in enumerate(h1) if v), ((-3,5),))
    record('hm_h0', tuple(index(4,-1,4,t)+v for t,v in enumerate(h1)), (0,0,0,2,35))
    hm_lines = {0:15, 1:-10, 2:2, -1:-5}
    record('hm_ch', tuple(sum(v*j**i for j,v in hm_lines.items()) for i in range(5)), (2,-1,-8,11,17))
    for t in range(-8,9):
        require(2*omega_index(4,2,t+2)-5*line(4,t-1)-5*line(4,t) == index(4,-1,4,t),
                "HM monad index")
    for t, degree in ((0,1),(-1,2),(-1,1),(-2,1)):
        record('flip'+str(t)+str(degree), tuple(eigencohom(t,degree,e) for e in (1,-1)), (1,1))
    record('pure_rank', 2*comb(4,2)-2*5, 1)
    possibilities = tuple((m,a) for m in range(2,41,2) for a in range(3*m-1,4*m+1)
                          if a*(a+1) <= 5*m*(m+1))
    record('monad_bounds', possibilities, ((2,5),(2,6)))
    record('end_diagonal', (comb(2,2)*comb(5,4), 5*2, comb(3,2)*comb(5,3)), (15,10,10))
    return h1


def weights(d):
    v = [1]
    for j in range(1, 6):
        v = mul(v, [1]*d, j*(d-1))
    return v


def pullbacks(h1):
    normalized = []
    for d in range(1,25):
        a = d//2
        c,b = -d+2*a, 4*d*d-d*a+a*a
        require(4*b-c*c == 15*d*d, "discriminant under twisting")
        require(passes(5,c,b) and passes(5,-d,4*d*d), "index of finite pullback")
        normalized.append((c,b))
        v = weights(d)
        require(v == v[::-1] and sum(v) == d**5, "complete intersection Hilbert series")
        for i,x in enumerate(v):
            require(x == sum((-1)**j * comb(5,j) * comb(i-d*j+4,4)
                             for j in range(min(i//d,5)+1)), "inclusion-exclusion coefficient")
        for r in range(d):
            require(sum(v[r::d]) == d**4, "finite degree on a residue summand")
        for t in range(-4,5):
            via = sum(x*index(4,-1,4,(t-i)//d) for i,x in enumerate(v) if (t-i)%d == 0)
            require(via == index(4,-d,4*d*d,t) == index(4,c,b,t-a), "projection formula")
        for k in range(1,d+3):
            directions = 5*sum(x for i,x in enumerate(v) if i+k == d)
            expected = 5*comb(d-k+4,4) if k <= d else 0
            require(directions == expected, "infinitesimal direction count")
        h = {}
        for j,x in enumerate(h1):
            for i,y in enumerate(v):
                add(h, j*d+i, x*y)
        mid = {i-2*d:2*y for i,y in enumerate(v)}
        require(sum(h.values()) == 27*d**5 and (min(h),max(h)) == (0,8*d-5), "first cohomology support")
        require(sum(mid.values()) == 2*d**5 and (min(mid),max(mid)) == (-2*d,3*d-5), "middle support")
        require(all(mid[d-5-i] == y for i,y in mid.items()), "middle reflection")
        if d == 2:
            for t in range(6):
                for mixed in (False, True):
                    require(5*comb(t+4,4)-rank(quadratic_columns(t, mixed)) == h.get(t, 0),
                            "quadratic pullback presentation")
            record('ci', tuple(v), (1,4,6,4,1))
            record('ci_mid', tuple(mid.items()), tuple((i-2,2*x) for i,x in enumerate(v)))
            record('ci_first', tuple(h.get(i,0) for i in range(12)), tuple(h1))
            record('degree', sum(v[::2]), 32)
        if d == 12:
            record('large_mid', (min(mid),max(mid),sum(mid.values())), (-24,31,2*12**4))
            record('large_first', (min(h),max(h),sum(h.values())), (0,91,27*12**4))
            record('lift', tuple(5*v[d-k] if k <= d else 0 for k in (1,d-1,d,d+1)), (5,5,5,5))
    record('normalized', tuple(normalized[:4]), ((-1,4),(0,16),(-1,36),(0,64)))
    record('normalized12', normalized[11], (0,576))
    record('all_pass', len(normalized), 2)


def lists(c,b):
    # Reflect the nonnegative half for odd determinant, the positive half otherwise.
    for a in range(0,b//2+1):
        if c == -1 and 2*a != b:
            continue
        for half in combinations_with_replacement(range(1+c, a+1), a):
            s = tuple(sorted(half + tuple(c-k for k in half) + (0,)*(b-2*a)))
            if s[-1]-s[0]+1 == len(set(s)):
                yield s


def negative(s, t):
    return sum(max(0,k+t+2) for k in s)


def plane_equations():
    # Unknowns are the two entries of each of the three rows N_i.
    matrices = (((1,0),(0,0)),((0,1),(1,0)),((0,0),(0,1)))
    for i,j in combinations(range(3),2):
        for h in range(2):
            v = {}
            for k in range(2):
                add(v,(i,k), matrices[j][k][h])
                add(v,(j,k), -matrices[i][k][h])
            yield v


def spectrum():
    blocks = {}
    for b in range(1,13):
        for c in (0,-1):
            if not passes(5,c,b):
                continue
            cases = tuple(lists(c,b))
            require(len(cases) == len(set(cases)), "duplicate spectral multiset")
            for s in cases:
                require(len(s) == b and tuple(c-k for k in s[::-1]) == s, "spectral reflection")
                for t in range(-b-2,0):
                    require(negative(s,t)-negative(s,t-1) == sum(k >= -1-t for k in s), "spectral difference")
                    if -4-c-t <= -1:
                        require(-negative(s,t)+negative(s,-4-c-t) == index(3,c,b,t), "spectral Euler overlap")
            blocks[(c,b)] = cases
    record('pairs', tuple(blocks), tuple(blocks)[1:])
    record('counts', tuple(map(len,blocks.values())), (2,2,4,8,16,32,32,16))
    for n in (4,5):
        indices = tuple(tuple(index(n,c,b,t) for t in range(-n,1)) for c,b in blocks)
        record('indices'+str(n), indices, indices[::-1])
    frequencies = []
    for spectra in blocks.values():
        grades = [negative(s,-2) for s in spectra]
        frequencies.append(tuple(grades.count(x) for x in range(max(grades)+1)))
    record('frequencies',tuple(frequencies),tuple(frequencies[:-1]))
    record('small_even', blocks[0,3], ((0,0,0),))
    record('small_odd', blocks[-1,4], ((-1,-1,0,0),))
    record('next_odd', tuple(negative(s,-2) for s in blocks[-1,6]), (0,1,3))
    record('next_even', tuple(negative(s,-2) for s in blocks[0,8]), (0,1,2,3,4,5,6))
    for c,b in ((0,3),(-1,4)):
        slots = tuple(tuple(negative(s,t) for t in (-3,-2,-1)) for s in blocks[c,b])
        record('negative'+str(c), slots, ((1,1,3),(0,1,3)))
        candidates = []
        for s in blocks[c,b]:
            u = negative(s,-2)
            for v in range(u+1):
                mid = int(index(4,c,b,-2))+v*(2 if c else 1)
                kernel = u-v
                if c == 0:
                    if (mid-kernel)%2:
                        continue
                    # In dimension two a skew map vanishes on at least a P^3.
                    if mid == 2 and 4-1 > 1 and mid > 1-v:
                        continue
                    candidates.append((u,v,mid))
                else:
                    for m in range(negative(s,-1)+v+1):
                        if m < v or m < kernel or m-kernel > mid:
                            continue
                        # Span of the products of a single vector is isotropic.
                        if v and m and 4-mid//2 > 1:
                            continue
                        if m >= 2:
                            # Rank 2 forces proportionality. Rank <= 1 gives a fixed line.
                            if m-kernel >= 2 and 4-1 > 1:
                                continue
                            if m-kernel <= 1 and 4-m > 1:
                                continue
                        candidates.append((u,v,mid,m))
        record('four'+str(c), tuple(candidates), ())
    record('plane_dimensions', tuple(-index(2,-1,4,t) for t in (-2,-1)), (4,4))
    record('plane_commute', rank(plane_equations()), 5)
    record('skew_pencil', (4-1,4-2,5-2), (2,1,2))
    record('grassmann', (comb(5,2)-1,2*(5-2),comb(5,2)-1-2*(5-2)), (9,6,4))
    record('odd_even_rank', (rank(wedge_map(5,[(0,1)],2)),rank(wedge_map(5,[(0,1),(2,3)],2))), (2,4))
    record('columns_zero', (-index(4,0,3,-1),bott(4,2,3)[1],3), (2,6,3))


def euler_ch(n,p):
    return tuple(sum((-1)**i * comb(n+1,p-i) * (i**j) for i in range(p+1)) for j in range(n+1))


def tail_checks():
    # Plane product inequalities for the two smallest rows, before choosing spectra.
    sizes = []
    for c,b in ((0,3),(-1,4)):
        cap = int(-index(2,c,b,-2))
        possibilities = []
        for e2 in range(cap+1):
            e1 = int(-index(3,c,b,-1)) - (e2 if c == 0 else 0)
            if e2 and e1 < 2:
                continue
            if c == -1 and e2 >= 2:
                require(rank(plane_equations()) == 6, "plane borderline rank")
                continue
            if e2 < 2:
                possibilities.append((e2,e1))
            else:
                raise RuntimeError("nonzero earlier tail still possible")
        sizes.append(tuple(possibilities))
    record('tail', tuple(sizes), (((0,3),(1,3)),((0,2),(1,2))))
    for p in range(1,41):
        for q in range(-40,p+1):
            if q >= 0 or p >= 1-q:
                require(-2*p < q-1, "single degree exterior comparison")
            if p >= 2 and (q >= 0 or p >= 2-q):
                require(-2*p < q-3, "adjacent exterior comparison")
    adjacent = []
    for b in range(1,49):
        if not passes(4,0,b):
            continue
        m = index(4,0,b,-2)
        x = -index(4,0,b,-1)
        y = -index(4,0,b,0)
        require((m,x,y) == (Q(b*(b+1),12),b-m,3*b-m-2), "adjacent degree indices")
        if 6*m-1 <= x+y:
            adjacent.append(b)
    record('adjacent', tuple(adjacent), (3,8))
    record('stable_bounds', (2*index(4,0,8,-2),
                             index(4,-1,6,-2)+2*index(4,-1,6,-1)), (6,4))


def regularity_candidates(n, c, r, stable):
    top = int(index(2,c,0,r-1))
    kept = []
    for s in ((None,) if stable else range(r+c)):
        low = (8 if c == 0 else 6) if stable else 1-s*s+c*s
        for b in range(low,top+1):
            if not passes(5,c,b):
                continue
            for j in range(2,n+1):
                target = 0 if stable else comb(r-1+s+j,j)
                if index(j,c,b,r-1) < target:
                    break
            else:
                kept.append(b if stable else (b,s,b+s*s-c*s))
    return tuple(kept)


def regularity():
    batch = ((4,0,5,8),(4,-1,4,8),(5,0,6,10),(5,-1,6,10))
    for n,c,r,q in batch:
        key = str(n)+str(c)
        stable = regularity_candidates(n,c,r,True)
        unstable = regularity_candidates(n,c,q,False)
        record('stable'+key, stable, (8 if c == 0 else 6,))
        record('unstable'+key, unstable, ((4,0,4),))
        require(all(e < 5 for b,s,e in unstable), "geometric exclusion insufficient")
        require(regularity_candidates(n,c,r+1,True) == ((8,) if c == 0 else (6,)),
                "first open regularity for stable case")
        next_cases = regularity_candidates(n,c,q+1,False)
        target = (((3,0,3),(8,0,8),(0,1,1),(3,1,4),(-1,2,3)) if c == 0 else
                  ((4,0,4),(6,0,6),(0,1,2)))
        require(next_cases == target, "full next nonstable triple list")
        further = tuple(t for t in next_cases if t[2] >= 5)
        require(further == (((8,0,8),) if c == 0 else ((6,0,6),)), "nonstable regularity endpoint")
    record('plane_length', sum(comb(1+i,1) for i in range(3))-2, 3)
    record('sample_regular', (index(2,0,0,4),index(3,0,8,4),index(3,0,11,4),
                              index(4,0,8,4),index(4,0,11,4)), (30,22,4,0,0))


def pair_power(sums, k, repeats):
    total = sum(comb(k,j)*sums[j]*sums[k-j] for j in range(k+1))
    return Q(total+(1 if repeats else -1)*(2**k)*sums[k], 2)


def moment_equations(k, x, y):
    # Normalize r=1 by homogeneity. x[0]=y[0]=5.
    first = sum(2*comb(k,j)*x[j] for j in range(k+1) if (k-j)%2 == 0)
    second = sum(comb(k,j)*(-1)**j*y[j]*sum(h**(k-j) for h in (-2,0,2)) for j in range(k+1))
    return first-pair_power(y,k,False), pair_power(x,k,True)-second


def centered_moments():
    x,y = [5,0],[5,0]
    dets = []
    for k in range(2,6):
        p,q = moment_equations(k,x+[0],y+[0])
        u,w = moment_equations(k,x+[1],y+[0])
        v,z = moment_equations(k,x+[0],y+[1])
        a,b,c,d = u-p,v-p,w-q,z-q
        det = a*d-b*c
        dets.append(det)
        require(det != 0, "singular moment system")
        x.append(Q(b*q-d*p,det))
        y.append(Q(c*p-a*q,det))
        require(moment_equations(k,x,y) == (0,0), "centered moments fail a degree identity")
    record('moment_dets',tuple(dets),(15,3,45,215))
    record('moment_x',tuple(x),(5,0,10,0,30,0))
    record('moment_y',tuple(y),(5,0,10,0,34,1))
    elementary = [1]
    for k in range(1,6):
        elementary.append(Q(sum((-1)**(j-1)*elementary[k-j]*y[j] for j in range(1,k+1)),k))
    record('moment_roots',tuple(elementary),(1,0,-5,0,0,0))
    for root in range(-2,3):
        require(sum((-1)**i * v * root**(5-i) for i,v in enumerate(elementary)) == 0,
                "arithmetic progression root")


def degree_lists():
    # Center g_1 at 0, try every possible generator gap for each degree multiset.
    found = []
    first = zero_gap = 0
    for ds in combinations_with_replacement(range(1,10),5):
        strict = tuple(sorted(sum(p) for p in combinations(ds,2)))
        for gap in range(strict[-1]-strict[0]+1):
            counts = {}
            for b in strict:
                add(counts,b,1)
            us = []
            while counts:
                low = min(counts)
                add(counts,low,-1)
                if low+gap not in counts:
                    break
                add(counts,low+gap,-1)
                us.append(low+gap)
            if len(us) != 5:
                continue
            first += 1
            zero_gap += int(gap == 0)
            require(tuple(sorted(u-g for u in us for g in (0,gap))) == strict, "strict pair sums")
            other = tuple(sorted(a+b for a,b in combinations_with_replacement(us,2)))
            expected = tuple(sorted(g+sum(ds)-d for g in (0,gap,2*gap) for d in ds))
            if other == expected:
                found.append((ds,gap,tuple(us)))
    predicted = []
    for a in range(1,10):
        for step in range(3):
            if a+4*step <= 9:
                predicted.append((tuple(a+i*step for i in range(5)),2*step,
                                  tuple(2*a+(3+i)*step for i in range(5))))
    require(sorted(found) == sorted(predicted), "unpredicted degree progression")
    require((zero_gap, first-zero_gap) == (81, 82), "strict pair sums by generator gap")
    record('degree_scan',(first,len(found),sum(g == 0 for d,g,u in found)),(9,9,9))


def constants_product(left, right):
    out = {}
    for i,a in left.items():
        for j,b in right.items():
            for index,v in wedge(i,j).items():
                add(out,(index, ''.join(sorted(a+b))),v)
    return out


def alternating_columns():
    low = ({(0,1):''},{(0,2):''},{(0,3):'C',(1,2):'D'},
           {(0,4):'G',(1,3):'H'},{(1,4):'K',(2,3):'L'})
    high = ({(0,3):'A',(1,2):'B'},{(0,4):'E',(1,3):'F'},
            {(1,4):'I',(2,3):'J'},{(2,4):''},{(3,4):''})
    for j in range(5):
        for row, target in ((low[j],j+1),(high[j],j+3)):
            require(set(row) == {p for p in combinations(range(5),2) if sum(p) == target},
                    "constant column weight spaces")
    equations = {}
    for i,j in combinations(range(5),2):
        out = constants_product(low[i],high[j])
        for k,v in constants_product(high[i],low[j]).items():
            add(out,k,-v)
        require(len({k for k,x in out}) <= 1, "mixed exterior weight")
        equations[10*i+j] = {x:v for (k,x),v in out.items()}
    record('boundary_products', (equations[3],equations[4],equations[14]),
           ({'':1,'BG':1},{'':1,'AK':1},{'':1,'EL':-1}))
    record('central_products',(equations[2],equations[12],equations[23],equations[24]),
           ({'J':1,'AD':-1,'BC':-1},{'I':1,'DE':-1},{'C':-1,'GJ':-1},{'D':1,'IL':-1,'JK':-1}))
    require(equations[1] == equations[34] == {} and equations[13] == {'EH':-1,'FG':-1},
            "unused alternating equations")
    # Multiply the last two equations by B and A. Substitute BG=1, AK=-1,
    # I=-ED and EL=1. Unknowns are J, AD and BC in this order.
    h = equations
    mat = ((h[2]['J'],h[2]['AD'],h[2]['BC']),
           (h[23]['GJ']*(-h[3]['BG']),0,h[23]['C']),
           (h[24]['JK']*(-h[4]['AK']),h[24]['D']+h[24]['IL']*(-h[12]['DE']*h[12]['I'])*(-h[14]['EL']),0))
    value = sum(sign(p)*mat[0][p[0]]*mat[1][p[1]]*mat[2][p[2]] for p in permutations(range(3)))
    record('alternating_det',abs(value),0)


def ci_certificate():
    centered_moments()
    degree_lists()
    alternating_columns()
    record('length_cut',tuple(m for m in range(2,81)
                              if 20*comb(m,2) <= (6*m-2)*m),(2,3))
    # Multiplication by the five equations on the two Koszul terms.
    images = []
    joint = []
    for p in combinations(range(5),2):
        block = {}
        for i in range(5):
            out = wedge((i,),p)
            images.append(out)
            for u,v in out.items():
                block[i,u] = v
        joint.append(block)
    record('koszul_actions',(rank(images),rank(joint)),(10,9))
    # Coefficients of p wedge i_f(q), compared with complementary pairs.
    total = 0
    for p in combinations(range(5),3):
        for q in combinations(range(5),3):
            pu = tuple(j for j in range(5) if j not in p)
            qu = tuple(j for j in range(5) if j not in q)
            for i in range(5):
                a = 0
                if i in q:
                    v = q.index(i)
                    a = (-1)**v * sum(wedge(p,q[:v]+q[v+1:]).values())
                b = sign(p+pu)*sign(q+qu)*sum(wedge(pu+qu,(i,)).values())
                require(a == b, "volume identification of the Koszul pairing")
                total += bool(a)
    record('complement_signs',total,0)


def last_monad():
    pairs = [(0,1),(2,3),(4,5)]
    record('wedge_six', tuple(rank(wedge_map(6,pairs[:k],2)) for k in range(4)), (0,6,14,15))
    record('fiber_rank', tuple(rank(wedge_map(5,pairs[:k],2)) for k in range(3)), (0,5,5))
    pair_basis = tuple(a+b for a,b in combinations(pairs,2))
    paired = []
    for x in pairs:
        paired.append([sum(wedge(x,y).get(z,0) for y in pairs) for z in pair_basis])
    det = sum(sign(p)*paired[0][p[0]]*paired[1][p[1]]*paired[2][p[2]]
              for p in permutations(range(3)))
    record('paired_block', abs(det), 1)
    # Dimensions at twists -3 and -1. The first two drops would both have codimension <= 2.
    sizes = []
    for s in range(2):
        for e in range(2):
            a = int(index(5,-1,4,-2))+s
            b = int(index(5,-1,4,-1))+e
            if s and 5-a > 1:
                continue
            if e and 5-a*b > 1:
                continue
            sizes.append((s,e,a,b))
    record('five', tuple(sizes), ((0,0,1,1),(0,1,1,2)))
    table = {(0,1): -int(index(5,-1,4,0)),(-1,2):sizes[0][3],(-2,2):sizes[0][2]}
    table.update({(-5-t,5-q):n for (t,q),n in tuple(table.items())})
    rank_by_degree = {}
    character = [0]*6
    for (p,q),x in table.items():
        add(rank_by_degree,p+q,x*comb(5,-p))
        for i,v in enumerate(euler_ch(5,-p)):
            character[i] += (-1 if (p+q)%2 else 1)*x*v
    for t in range(-5,1):
        require(sum((-1)**i*table.get((t,i),0) for i in range(6)) == index(5,-1,4,t), "Beilinson column")
    record('page', tuple(sorted(table.items())), tuple(sorted(table.items()))[:-1])
    record('totals', tuple(rank_by_degree[i] for i in (-1,0,1)), (9,18,9))
    record('monad_ch', tuple(character), (2,-1,-7,11,17,-60))
    residual = tuple(a-b-4*(i == 0) for i,(a,b) in enumerate(zip(euler_ch(5,3),euler_ch(5,1))))
    record('line_kernel', residual[:3], (1,-5,25))
    record('line_defect', residual[1]**2-residual[2], 0)
    record('curve_degree', tuple(c-2*s-4 for c in (0,-1) for s in (0,1)), (-2,-4,-3,-5))


answers = {}
alternatives = {}
td = [todd_integral_series(n) for n in range(6)]


def calculate_geometric_data():
    arithmetic()
    first = middle_terms()
    pullbacks(first)
    spectrum()
    tail_checks()
    regularity()
    ci_certificate()
    last_monad()


def certify(d):
    # Each comparison is also exercised with one specific incorrect datum.
    if d['todd'] != (1,3,Q(17,4),Q(15,4),Q(137,60),1):
        raise RuntimeError("todd: wrong power of the Todd factor")
    if d['roots'] != (2,-1,-7,11,17,-61):
        raise RuntimeError("roots: fifth Newton sum")
    if d['chi_even'] != -7:
        raise RuntimeError("chi_even: P5 constant for determinant zero")
    if d['chi_odd'] != -4:
        raise RuntimeError("chi_odd: P5 constant for odd determinant")
    if d['line_negative'] != -1:
        raise RuntimeError("line_negative: canonical line index sign")
    if d['r40'] != (0,3,8,11):
        raise RuntimeError("r40: missing even determinant S4 residue")
    if d['r50'] != (0,3,8,11):
        raise RuntimeError("r50: missing even determinant S5 residue")
    if d['r4-1'] != (0,4,6,10):
        raise RuntimeError("r4-1: missing odd determinant S4 residue")
    if d['r5-1'] != (0,4,6,10):
        raise RuntimeError("r5-1: missing odd determinant S5 residue")
    if d['bott_middle'] != (2,1):
        raise RuntimeError("bott_middle: residue field in the wrong row")
    if d['bott_gap'] != (None,0):
        raise RuntimeError("bott_gap: spurious two-form sections at the boundary")
    if d['bott_positive'] != (0,10):
        raise RuntimeError("bott_positive: overlooked Koszul generators")
    if d['bott_negative'] != (4,10):
        raise RuntimeError("bott_negative: top row versus sections")
    if d['sym_two'] != 3:
        raise RuntimeError("sym_two: symmetric square middle weight")
    if d['det'] != 0:
        raise RuntimeError("det: determinant line twist")
    if d['end'] != 4:
        raise RuntimeError("end: missing scalar summand")
    if d['omega'] != 0:
        raise RuntimeError("omega: exterior Euler alternating sum")
    if d['wedge_diagonal'] != 5:
        raise RuntimeError("wedge_diagonal: loss of the five nonzero products")
    if d['adjoint'] != 10:
        raise RuntimeError("adjoint: spurious kernel in the symmetric differential")
    if d['hm_ranks'] != (0,15,65,173,350):
        raise RuntimeError("hm_ranks: failure to remove dependent cyclic columns")
    if d['hm_targets'] != (5,25,75,175,350):
        raise RuntimeError("hm_targets: quartic target dimension")
    if d['hm_h1'] != (5,10,10,2,0):
        raise RuntimeError("hm_h1: missing positive twist cokernels")
    if d['hm_h2'] != ((-2,2),):
        raise RuntimeError("hm_h2: middle twist shifted by one")
    if d['hm_h3'] != ((-4,5),(-5,10),(-6,10),(-7,2)):
        raise RuntimeError("hm_h3: wrong duality center")
    if d['hm_h0'] != (0,0,0,4,35):
        raise RuntimeError("hm_h0: Euler index used as section count")
    if d['hm_ch'] != (2,-1,-7,11,17):
        raise RuntimeError("hm_ch: incorrect second Chern character")
    if d['flip01'] != (0,5):
        raise RuntimeError("flip01: alternating eigenspace in cohomological degree one")
    if d['flip-12'] != (10,0):
        raise RuntimeError("flip-12: symmetric eigenspace in cohomological degree two")
    if d['flip-11'] != (0,0):
        raise RuntimeError("flip-11: unexpected first cohomology at twist minus one")
    if d['flip-21'] != (0,0):
        raise RuntimeError("flip-21: unexpected first cohomology at twist minus two")
    if d['pure_rank'] != 2:
        raise RuntimeError("pure_rank: wrong rank after removing both ends")
    if d['monad_bounds'] != ((2,5),):
        raise RuntimeError("monad_bounds: extra line pair admitted by the exterior bound")
    if d['end_diagonal'] != (5,10,30):
        raise RuntimeError("end_diagonal: incorrect symmetric multiplicities")
    if d['ci'] != (1,5,10,10,5,1):
        raise RuntimeError("ci: only four regular parameters counted")
    if d['ci_mid'] != ((-4,2),(-3,10),(-2,20),(-1,20),(0,10),(1,2)):
        raise RuntimeError("ci_mid: unscaled central twist in quadratic pullback")
    if d['ci_first'] != (5,25,60,100,135,155,152,120,70,30,10,2):
        raise RuntimeError("ci_first: absent quadratic convolution")
    if d['degree'] != 16:
        raise RuntimeError("degree: affine rank confused with projective degree")
    if d['large_mid'] != (-24,31,497664):
        raise RuntimeError("large_mid: wrong total length of middle cohomology")
    if d['large_first'] != (0,91,6718464):
        raise RuntimeError("large_first: wrong total length of first cohomology")
    if d['lift'] != (6825,25,5,0):
        raise RuntimeError("lift: degree cutoff in infinitesimal neighborhoods")
    if d['normalized'] != ((-1,4),(0,15),(-1,34),(0,60)):
        raise RuntimeError("normalized: forgotten twist in second Chern class")
    if d['normalized12'] != (0,540):
        raise RuntimeError("normalized12: untwisted degree twelve class")
    if d['all_pass'] != 24:
        raise RuntimeError("all_pass: false divisibility restriction on pullbacks")
    if d['pairs'] != ((0,3),(-1,4),(-1,6),(0,8),(-1,10),(0,11),(0,12),(-1,12)):
        raise RuntimeError("pairs: smallest positive pair omitted")
    if d['counts'] != (2,2,4,8,16,32,32,32):
        raise RuntimeError("counts: incomplete connected symmetric enumeration")
    if d['indices4'] != ((-2,1,1,-2,-6),(-5,0,2,0,-5),(-7,1,4,1,-7),(-2,6,6,-2,-16),
                          (-9,5,10,5,-9),(0,11,11,0,-20),(1,13,13,1,-21),(-9,8,14,8,-9)):
        raise RuntimeError("indices4: census of four-dimensional Euler vectors")
    if d['indices5'] != ((1,-1,0,1,-1,-7),(4,-1,-1,1,1,-4),(4,-3,-2,2,3,-4),(-4,-6,0,6,4,-12),
                          (-1,-10,-5,5,10,1),(-11,-11,0,11,11,-9),(-14,-13,0,13,14,-7),(-6,-15,-7,7,15,6)):
        raise RuntimeError("indices5: census of five-dimensional Euler vectors")
    largest = (1,1,1,2,2,3,3,3,3,3,3,2,2,1,1,1)
    if d['frequencies'] != ((1,1),(1,1),(1,1,1,1),(1,1,1,2,1,1,1),
                             (1,1,1,2,2,2,2,2,1,1,1),largest,largest,largest):
        raise RuntimeError("frequencies: incomplete table of negative spectrum dimensions")
    if d['small_even'] != ((0,0,0),(-1,0,1)):
        raise RuntimeError("small_even: nonzero endpoint pair omitted")
    if d['small_odd'] != ((-1,-1,0,0),(-2,-1,0,1)):
        raise RuntimeError("small_odd: extreme negative entry omitted")
    if d['next_odd'] != (0,1,2,3):
        raise RuntimeError("next_odd: repeated upper entry omitted")
    if d['next_even'] != (0,1,2,3,3,4,5,6):
        raise RuntimeError("next_even: distinct multisets collapsed by dimension")
    if d['negative0'] != ((0,0,3),(0,1,3)):
        raise RuntimeError("negative0: false tail in even determinant")
    if d['negative-1'] != ((0,0,2),(0,1,3)):
        raise RuntimeError("negative-1: false tail in odd determinant")
    if d['four0'] != ((1,0,1),):
        raise RuntimeError("four0: lost the alternating one-space case")
    if d['four-1'] != ((0,0,2,0),(0,0,2,1),(1,0,2,1)):
        raise RuntimeError("four-1: lost a stable section dimension pattern")
    if d['plane_dimensions'] != (3,4):
        raise RuntimeError("plane_dimensions: plane duality dimensions")
    if d['plane_commute'] != 6:
        raise RuntimeError("plane_commute: nonzero row solution to commutation equations")
    if d['skew_pencil'] != (3,2,3):
        raise RuntimeError("skew_pencil: dimension of hyperplane parameter loci")
    if d['grassmann'] != (9,6,3):
        raise RuntimeError("grassmann: codimension of the decomposable locus")
    if d['odd_even_rank'] != (3,5):
        raise RuntimeError("odd_even_rank: wrong rank of five-space wedge maps")
    if d['columns_zero'] != (2,10,3):
        raise RuntimeError("columns_zero: Euler generators versus fiber rank")
    if d['tail'] != (((0,3),(1,2)),((0,2),(1,2))):
        raise RuntimeError("tail: differences confused with undifferenced cohomology")
    if d['adjacent'] != (3,):
        raise RuntimeError("adjacent: stable generator bound permits a spurious class")
    if d['stable_bounds'] != (12,6):
        raise RuntimeError("stable_bounds: omitted dual middle degrees")
    if d['stable40'] != ():
        raise RuntimeError("stable40: fifth regularity on the even hyperplane")
    if d['stable4-1'] != ():
        raise RuntimeError("stable4-1: fourth regularity on the odd hyperplane")
    if d['stable50'] != ():
        raise RuntimeError("stable50: sixth regularity of the even bundle")
    if d['stable5-1'] != ():
        raise RuntimeError("stable5-1: sixth regularity of the odd bundle")
    if d['unstable40'] != ((3,0,3),(0,1,1),(3,1,4)):
        raise RuntimeError("unstable40: omitted low-degree nonstable hyperplane cases")
    if d['unstable4-1'] != ((4,0,4),(0,1,2)):
        raise RuntimeError("unstable4-1: nonstable hyperplane cutoff")
    if d['unstable50'] != ((3,0,3),(0,1,1),(3,1,4)):
        raise RuntimeError("unstable50: missing section multiples in dimension five")
    if d['unstable5-1'] != ((4,0,4),(0,1,2)):
        raise RuntimeError("unstable5-1: nonstable dimension five cutoff")
    if d['plane_length'] != 4:
        raise RuntimeError("plane_length: missing quadratic piece at a rank-zero point")
    if d['sample_regular'] != (30,22,4,-22,-80):
        raise RuntimeError("sample_regular: even hyperplane fourth index obstruction")
    if d['moment_dets'] != (15,15,-45,-225):
        raise RuntimeError("moment_dets: wrong coefficients of the paired equations")
    if d['moment_x'] != (5,0,10,0,34,0):
        raise RuntimeError("moment_x: quartic moment of generator shifts")
    if d['moment_y'] != (5,0,10,0,34,0):
        raise RuntimeError("moment_y: fifth moment of equation degrees")
    if d['moment_roots'] != (1,0,-5,0,4,0):
        raise RuntimeError("moment_roots: Newton polynomial of the progression")
    if d['degree_scan'] != (163,15,9):
        raise RuntimeError("degree_scan: nonconstant numerical progressions missed")
    if d['boundary_products'] != ({'':1,'BG':-1},{'':1,'AK':1},{'':1,'EL':-1}):
        raise RuntimeError("boundary_products: wrong sign in the leading wedge products")
    if d['central_products'] != ({'J':1,'AD':-1,'BC':-1},{'I':-1,'DE':-1},
                                 {'C':-1,'GJ':-1},{'D':1,'IL':-1,'JK':-1}):
        raise RuntimeError("central_products: sign in the middle column equations")
    if d['alternating_det'] != 5:
        raise RuntimeError("alternating_det: spurious positive step after elimination")
    if d['length_cut'] != (2,):
        raise RuntimeError("length_cut: three or more free summands admitted")
    if d['koszul_actions'] != (10,10):
        raise RuntimeError("koszul_actions: joint kernel on exterior pairs")
    if d['complement_signs'] != 30:
        raise RuntimeError("complement_signs: missing nonzero volume coefficients")
    if d['wedge_six'] != (0,6,10,15):
        raise RuntimeError("wedge_six: incorrect six-space symplectic wedge rank")
    if d['fiber_rank'] != (0,3,5):
        raise RuntimeError("fiber_rank: rank two projection cannot be injective")
    if d['paired_block'] != 2:
        raise RuntimeError("paired_block: paired terms determinant")
    if d['five'] != ((0,0,1,1),):
        raise RuntimeError("five: inadmissible contribution of the minus-one twist")
    if d['page'] != (((-5,4),4),((-4,3),1),((-3,3),1),((-2,2),1),((-1,2),1),((0,1),4)):
        raise RuntimeError("page: incomplete Beilinson dual pair")
    if d['totals'] != (9,20,9):
        raise RuntimeError("totals: wrong total-degree ranks in the last monad")
    if d['monad_ch'] != (2,-1,-7,11,17,-61):
        raise RuntimeError("monad_ch: wrong fifth character of the Beilinson candidate")
    if d['line_kernel'] != (1,-5,1):
        raise RuntimeError("line_kernel: invalid identification of the residual character with a line")
    if d['line_defect'] != 24:
        raise RuntimeError("line_defect: missing quadratic discrepancy")
    if d['curve_degree'] != (-4,-6,-5,-7):
        raise RuntimeError("curve_degree: incorrect adjunction after two cuts")


def check_mutation(data, check, field, invalid, name, names, messages, expected=None):
    require(name not in names and data[field] != invalid, "invalid control " + name)
    names.add(name)
    changed = data.copy()
    changed[field] = invalid
    try:
        check(changed)
    except RuntimeError as error:
        message = str(error)
        require(type(error) is RuntimeError and error.args == (message,),
                "unexpected exception data for " + name)
        if expected is None:
            require(message.startswith(field + ": "), "misrouted control " + name)
        else:
            require(message == expected, "wrong control diagnostic " + name)
        require(message not in messages, "reused control diagnostic " + name)
        messages.add(message)
    else:
        raise RuntimeError("undetected mutation " + name)


def main():
    facts = {}
    for sweep in (moment_sweep, distribution_checks, ci_checks, tor_sweep,
                  spectrum_sweep, monads):
        sweep(facts)
    certificate(facts)
    calculate_geometric_data()
    certify(answers)
    names, messages = set(), set()
    for name, field, wrong, message in exterior_cases(facts):
        check_mutation(facts, certificate, field, wrong, name, names, messages, message)
    require(len(names) == 71, "exterior control count")
    require(len(answers) == len(alternatives) == 96, "geometric control count")
    for field, wrong in alternatives.items():
        check_mutation(answers, certify, field, wrong, field, names, messages)
    require(len(names) == len(messages) == 167, "combined control count")
    print("PASS")


if __name__ == "__main__":
    main()

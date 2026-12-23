"""Check 2 (computer algebra, requires sympy).

(a) Lemma 4: for an arbitrary series F (F(0)=1) put
        B = (1-q) F / (1 - q F),   A = q F / (1 - q F)   (so A = q B / (1-q)).
    Then  q(1+th_q)(B-1) - x[ th_q B + ((al+be) th_q + 2 al th_x) A ]
          = - q / (1-qF)^2 * Ric(F),
    where Ric(F) = 2 al x^2 F' + 1 + ((al+be-1) x - 1) F + x F^2,
    th_q = q d/dq, th_x = x d/dx.  Hence B solves the functional equation (E) iff Ric(F)=0.

(b) Lemma 5 (one continued-fraction step): if Ric_{mu,nu}(H) := 2 al x^2 H' + 1 - (1 - mu x) H + nu x H^2
    and H = 1/(1 - c x K) with c = mu + nu, then
        Ric_{mu,nu}(H) = c x / (1 - c x K)^2 * Ric_{2 al - mu, c}(K).

(c) The parameter map (mu,nu) -> (2al-mu, mu+nu) started at (al+be-1, 1) produces
    c_{2j-1} = (2j-1) al + be,  c_{2j} = 2j al + 1.

(d) The S-fraction 1/(1 - c_1 x/(1 - c_2 x/(1 - ...))) agrees with the Riccati recurrence
    coefficients f_n(al,be) as polynomials, up to x^NS.
"""
import sympy as sp

al, be, x, q, mu, nu = sp.symbols('alpha beta x q mu nu')
F = sp.Function('F')(x)
K = sp.Function('K')(x)
th_q = lambda e: q * sp.diff(e, q)
th_x = lambda e: x * sp.diff(e, x)

# (a)
B = (1 - q) * F / (1 - q * F)
A = q * F / (1 - q * F)
assert sp.simplify(A - q * B / (1 - q)) == 0
E_residual = q * (B + th_q(B) - 1) - x * (th_q(B) + (al + be) * th_q(A) + 2 * al * th_x(A))
Ric = 2 * al * x**2 * sp.diff(F, x) + 1 + ((al + be - 1) * x - 1) * F + x * F**2
diff_a = sp.simplify(E_residual + q / (1 - q * F)**2 * Ric)
print("(a) E-residual + q*Ric(F)/(1-qF)^2 simplifies to:", diff_a)
assert diff_a == 0
# also the intermediate identity (1+th_q)(B-1) = (F-1)/(1-qF)^2 used in the paper
assert sp.simplify(B + th_q(B) - 1 - (F - 1) / (1 - q * F)**2) == 0
print("    and (1+th_q)(B-1) = (F-1)/(1-qF)^2:  verified")

# (b)
def RicMN(H, m, n_):
    return 2 * al * x**2 * sp.diff(H, x) + 1 - (1 - m * x) * H + n_ * x * H**2
c = mu + nu
H = 1 / (1 - c * x * K)
diff_b = sp.simplify(RicMN(H, mu, nu) - c * x / (1 - c * x * K)**2 * RicMN(K, 2 * al - mu, c))
print("(b) Ric_{mu,nu}(1/(1-cxK)) - cx/(1-cxK)^2 Ric_{2al-mu,c}(K) simplifies to:", diff_b)
assert diff_b == 0

# (c)
m, n_ = al + be - 1, sp.Integer(1)
cs = []
for j in range(1, 21):
    cs.append(sp.expand(m + n_))
    m, n_ = sp.expand(2 * al - m), sp.expand(m + n_)
for j, cj in enumerate(cs, start=1):
    expected = (j * al + be) if j % 2 == 1 else (j * al + 1)
    assert sp.expand(cj - expected) == 0, (j, cj)
print("(c) c_1..c_20 =", cs[:6], "... match (2j-1)al+be, 2j al+1")

# (d)
NS = 12
def s_fraction(coeffs, N):
    # evaluate bottom-up as truncated series in x
    T = sp.Integer(1)
    for cj in reversed(coeffs[:N + 1]):
        T = sp.series(1 / (1 - cj * x * T), x, 0, N + 1).removeO()
    return sp.expand(T)
SF = s_fraction(cs, NS)
f = [sp.Integer(1)]
for n in range(NS):
    f.append(sp.expand((2 * al * n + al + be - 1) * f[n] + sum(f[i] * f[n - i] for i in range(n + 1))))
for n in range(NS + 1):
    assert sp.expand(SF.coeff(x, n) - f[n]) == 0, n
print(f"(d) S-fraction coefficients == Riccati recurrence coefficients (polynomials in al,be) for n <= {NS}")
# Ric(F) = O(x^(NS+1)) for the truncated solution
Fser = sum(f[n] * x**n for n in range(NS + 1))
R = sp.expand(2 * al * x**2 * sp.diff(Fser, x) + 1 + ((al + be - 1) * x - 1) * Fser + x * Fser**2)
assert all(sp.expand(R.coeff(x, n)) == 0 for n in range(NS + 1))
print("    recurrence <-> Riccati equation translation: verified to order", NS)
print("(e) Bala's case al=1, be=k: first coefficients",
      [sp.factor(f[n].subs({al: 1, be: sp.Symbol('k')})) for n in range(5)])
print("RESULT: all symbolic identities verified")

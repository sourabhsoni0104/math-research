# A counterexample to Sun's Conjecture 5.6(ii)

[Three-page proof](output/pdf/Counterexample-to-Sun-Jacobi-Determinant-Conjecture.pdf) · [LaTeX](output/latex/Counterexample-to-Sun-Jacobi-Determinant-Conjecture.tex) · [Source and priority review](SEARCH.md)

At $n=5469=3\cdot1823=60\cdot91+9$, the truncated determinant $\{5,5\}_n$ is coprime to $n$. The Jacobi symbol is therefore nonzero. This witness refutes the universal statement of [Sun, Conjecture 5.6(ii)](https://arxiv.org/pdf/2405.03626v8#page=23). There is no claim of minimality. [Li and Yan](https://arxiv.org/pdf/2608.08509v2#page=2) cover the two congruences modulo 20. Those results and part (i) are unaffected.

## Check the result

Run the commands from this directory. Lean 4.36.0 and Mathlib v4.36.0 are pinned in `Lab`. A fresh installation needs elan, Git, network access for dependencies, Bash and `sha256sum`. For both supplementary checks use Python 3.8 or newer, without optimization, and a C++17 compiler.

```sh
# Fetch the dependencies and compiled Mathlib cache on a new machine.
(cd Lab && lake exe cache get)

# Check just the formal proof.
./gate.sh

# Or regenerate the certificate, run the proof gate and check the sign.
./reproduce.sh
```

The gate checks the [frozen statement hash](runs/checks/statement.sha256), builds the proof and inspects the dependencies of `Lab.main_theorem : ¬ Lab.Conjecture`. The [result](runs/checks/axioms.txt) lists only `propext`, `Classical.choice` and `Quot.sound`. The supplied gate tries the positive branch first, which produces an unused tactic warning on a disproof. The fresh build also reports a line-length warning for the single hexadecimal certificate. A clean build of all eight local modules used an existing Mathlib dependency cache.

## Source correspondence and proof map

- [Statement.lean](Lab/Lab/Statement.lean) transcribes [equation (5.1)](https://arxiv.org/pdf/2405.03626v8#page=22) at $(c,d)=(5,5)$. Adding 2 to `Fin (n - 3)` gives $2,\ldots,n-2$. The entries use Mathlib's `jacobiSym` over the integers and `Matrix.det` is taken before applying the outer symbol. The three residue conditions in `Conjecture` are exactly the alternatives on page 23.
- [Coordinates.lean](Lab/Lab/Coordinates.lean) represents the prime field at 1823 by zero and the powers of 5. The proof checks the bijection and converts Euler's criterion to signed symbol values. [Main.lean](Lab/Lab/Main.lean) uses multiplicativity in the denominator to match the original entries with local products.
- [Blocks.lean](Lab/Lab/Blocks.lean) treats zero separately and uses exponent differences for nonzero residues. These coordinates encode the same quadratic form after division by a nonzero square. It proves the block inverse and tensor product identities.
- [Certificate.lean](Lab/Lab/Certificate.lean) stores the proposed inverse coefficients. [Convolution.lean](Lab/Lab/Convolution.lean) proves that carry-free integer multiplication computes the cyclic convolution after folding its digits. Lean checks every coefficient, so the proof can be built without running the generator.
- [Reduction.lean](Lab/Lab/Reduction.lean) matches each retained index with its pair of residues and proves that the missing indices are exactly $0,1,-1$. The complementary determinant is $4973$ modulo $5469$. [Minor.lean](Lab/Lab/Minor.lean) proves the block determinant argument over a commutative ring.
- [Main.lean](Lab/Lab/Main.lean) proves `Lab.det_unit`, `Lab.counterexample` and finally the negation of the whole conjecture. The exact sign is a separate check.

## Discovery and independent checks

Every integer in the unresolved progression is divisible by 3. To look for a witness, I considered $n=3p$ with primes $p\equiv23\pmod{60}$, a subfamily with $3p\equiv9\pmod{60}$. Restoring the deleted indices exposes the product structure. I screened for invertibility of the circulant component and survival of the complementary minor modulo both primes. This led to $p=1823$. The formal proof uses no assumption about how that search was conducted.

[certificate.py](certificate.py) regenerates the inverse by polynomial Euclid and the Chinese remainder theorem. It checks the cyclic identities directly and reproduces the packed integer. [direct.cpp](direct.cpp) independently performs modular elimination on the even and odd subspaces of the original matrix. It gives $D_{5469}\equiv 2\pmod 3$ and $D_{5469}\equiv1089=33^2\pmod{1823}$. The product of Legendre symbols is $-1$.

The manuscript is a draft. Its LaTeX source is standalone and can be compiled with `tectonic -o output/pdf output/latex/NAME.tex` using the corresponding filename. See [SEARCH.md](SEARCH.md) for the limitations of the priority search.

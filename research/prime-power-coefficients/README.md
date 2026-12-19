# Unimodality for prime-power zero-divisor graphs

Lean proves Rather’s unimodality assertion on `ZMod (p^e)` for every prime `p` and positive exponent `e`. The theorem `PrimePowerIndependence.prime_power_unimodal` gives a mode, verifies both monotonicity intervals and uses the frozen graph and coefficient definitions. The paper proves the cases with exponents one through three. The proof below extends to every exponent. [Rather, Proposition 2.1 and Conjecture 1](https://arxiv.org/pdf/2606.04789v1)

## Independence coefficients

Let \(n=p^e\) for a prime \(p\) and \(e\ge4\). Write \(h=\lfloor e/2\rfloor\), \(M=p^h\) and \(U=p^{e-1}-M\). Each nonzero zero divisor has valuation between \(1\) and \(e-1\). Two distinct vertices are adjacent exactly when their valuations sum to at least \(e\).

The vertices of valuation below \(\lceil e/2\rceil\) form an independent set of size \(U\). Indeed they are the multiples of \(p\) that are not multiples of \(p^{\lceil e/2\rceil}\). The other vertices form a clique. Their valuation has the form \(e-s\) for \(1\le s\le h\), and there are \(w_s=(p-1)p^{s-1}\) of each such valuation. A chosen clique vertex of valuation \(e-s\) allows precisely the vertices of valuation less than \(s\), whose number is \(B_s=p^{e-1}-p^{e-s}\). Consequently
\[
I(x)=(1+x)^U+x\sum_{s=1}^h w_s (1+x)^{B_s}.
\]
This counts each independent set either in the independent part or by its unique clique vertex and a subset of the permitted low vertices. The total clique size is \(M-1\).

## The large cases

Suppose \(M\ge64\). The integer \(U\) is even because \(p^{e-1}\) and \(M\) have the same parity. Also \(M\le U\le M^2\), since \(h+1\le e-1\le2h\). Write \(m=U/2\). All rows have \(B_s\le U\). If \(e=2h\), the row \(s=h\) has \(B_h=U\). Every remaining shifted row, including all of them when \(e=2h+1\), has \(B_s\le U-M\). Indeed \(e-s\ge h+1\), so its deficit \(U-B_s=p^{e-s}-M\) is at least \((p-1)M\). Call these the minor rows. The row \(s=1\) has \(B_1=0\), and for \(s\ge2\) one has \(B_s\ge B_2=(1-1/p)p^{e-1}\ge U/2\).

Write \(a_k=[x^k]I(x)\). The step from \(a_0\) to \(a_1\) is increasing. For \(k=1\), \(a_2\ge\binom U2\ge2U\ge U+(M-1)=a_1\), since \(U\ge64\). For each step \(2\le k<m\), put \(j=k-1\).

If \(5j<U\), then \(2j+2\le U/2\), using \(U\ge64\). For each shifted row with \(s\ge2\) this gives \(j<\lfloor B_s/2\rfloor\), so its increment from \(j\) to \(j+1\) is nonnegative. The row \(B_1=0\) contributes zero at both indices. The unshifted row increases.

If \(5j\ge U\), ignore positive contributions from minor rows at the next index. The magnitude of their total possible drop is at most
\[
\sum_{\text{minor }s} w_s\binom{B_s}j
\le M(4/5)^M\binom Uj
< \frac1{U+1}\binom Uk .
\]
For the first bound, when raising a binomial row’s upper index from \(b\) to \(b+1\le U\), the ratio \(\binom bj/\binom{b+1}j\), whenever the denominator is positive, is \((b+1-j)/(b+1)\le4/5\). Rows with zero denominator give the same inequality. Iterate over the deficit. For the strict bound use \(\binom Uj\le\binom Uk\), \(U\le M^2\), and \(M(M^2+1)(4/5)^M<1\). The last inequality holds at \(M=64\) and its left side decreases thereafter, as checked in BinomialSuppression.lean.

The increase in the unshifted row is
\[
\binom U{k+1}-\binom Uk
=\binom Uk\frac{U-2k-1}{k+1}
\ge \frac1{U+1}\binom Uk,
\]
because \(k<m\). Any shifted row of size \(U\) also increases in this range. Thus the sequence is nondecreasing through \(a_m\).

For \(k\ge m+1\), every shifted row compares entries at \(k-1\) and \(k\) in a row of length at most \(U\), so it is nonincreasing, including the zero tail. The unshifted row is also nonincreasing. The sole step to decide is from \(a_m\) to \(a_{m+1}\). Choose either \(m\) or \(m+1\) according to its sign.

## The finite cases

For \(e\ge4\) and \(p^h<64\), the pairs \((p,h)\) are
\((2,2),(2,3),(2,4),(2,5),(3,2),(3,3),(5,2),(7,2)\).
Each yields exponents \(2h\) and \(2h+1\). Lean checks every coefficient of all 16 cases using the displayed formula. The three smallest exponents are also proved in Lean and covered in the cited paper.

## Replay

Use Lean 4.35.0 with Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, as pinned in the topic environment. Run from the repository root with the environment built.

```sh
repo_root=$PWD
mathlib_path=$(cd lean/environment && lake env printenv LEAN_PATH)
build_dir=$(mktemp -d)
cp lean/targets/proposition/Target.lean "$build_dir/"
cp research/three-prime-coefficients/ThreePrimeFinite.lean "$build_dir/"
cp research/prime-power-coefficients/*.lean "$build_dir/"
cd "$build_dir"
export LEAN_PATH="$PWD:$mathlib_path"
for module in Target ThreePrimeFinite BinomialSuppression SplitGraphCounts \
  PrimePowerGraph PrimePowerFinite PrimePowerCardinality PrimePowerMode \
  PrimePowerParameters PrimePowerUnimodality; do
  lean +leanprover/lean4:v4.35.0 -t 0 -DwarningAsError=true \
    -o "$module.olean" "$module.lean" || exit
done
cd "$repo_root"
```

Codex developed and checked the formal proof. Original additions are available under CC BY 4.0. [License](https://creativecommons.org/licenses/by/4.0/)

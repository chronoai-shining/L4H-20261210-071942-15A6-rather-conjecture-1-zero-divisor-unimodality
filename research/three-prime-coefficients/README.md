# Independence coefficients for three distinct primes

The theorem `ThreeFieldSupport.three_prime_coefficient` evaluates the independence-set count in the frozen zero-divisor graph of `ZMod (p*q*r)` for every coefficient index `k` and three pairwise distinct primes. Set `a = p - 1`, `b = q - 1`, and `c = r - 1`. Define `D = ab + ac + bc`. The coefficient is

$$
\binom{D}{k}
+\left(\binom{a+ab+ac}{k}-\binom{ab+ac}{k}\right)
+\left(\binom{b+ab+bc}{k}-\binom{ab+bc}{k}\right)
+\left(\binom{c+ac+bc}{k}-\binom{ac+bc}{k}\right).
$$

The Chinese remainder equivalence identifies the vertices by the nonempty proper supports of their three field coordinates. Adjacency is disjointness of the supports. Every set consisting of doubleton supports is independent. If a singleton support occurs, its unique index must be present in every chosen support. This gives the three remaining terms by subtracting the sets that choose no singleton. Lean verifies this partition, the size of each support class, and the transport to the frozen graph. The remaining step in this regime is to prove unimodality of the displayed binomial sum.

A direct enumeration for `n = 30` generated all 2,097,152 subsets of nonzero zero divisors and retained 80,960 independent subsets using the definition of adjacency. The counts at every index agree with the formula. [Rather's conjecture](https://arxiv.org/pdf/2606.04789v1)

## Replay

Use Lean 4.35.0 and Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679` in the topic's pinned environment. Run these commands from this directory with that environment on `LEAN_PATH`.

```sh
export LEAN_PATH="$PWD:$LEAN_PATH"
lean +leanprover/lean4:v4.35.0 --root=../.. --trust=0 -DwarningAsError=true \
  -o Target.olean ../../lean/targets/proposition/Target.lean
for module in ThreeFieldSupport ThreeFieldCount ThreeFieldFibers ThreeFieldExplicit \
  ThreeFieldCRT ThreeFieldResidues RatherThreePrimes; do
  lean +leanprover/lean4:v4.35.0 --trust=0 -DwarningAsError=true \
    -o "$module.olean" "$module.lean" || exit
done
```

Codex developed and checked the proof. Original additions are shared under CC BY 4.0. [License](https://creativecommons.org/licenses/by/4.0/)

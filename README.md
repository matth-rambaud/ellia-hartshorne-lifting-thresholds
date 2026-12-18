# Embedded lifting of smooth space curves over finite Witt rings

Matthieu Rambaud (heavily AI-assisted) · 18 December 2026

[Paper (PDF)](https://github.com/matth-rambaud/ellia-hartshorne-lifting-thresholds/blob/main/pdf/embedded_lift_modp2.pdf) · [LaTeX source](https://github.com/matth-rambaud/ellia-hartshorne-lifting-thresholds/blob/main/pdf/embedded_lift_modp2.tex) · [Lean statements](Challenge.lean) · [Proofs](Solution.lean)

## Corollary 2. Exact lengths over the prime fields

Every smooth closed curve in $\mathbf P^3_{\mathbf F_2}$ lifts smoothly in $\mathbf P^3_{\mathbf Z/4\mathbf Z}$.

Fix a prime $p$. There exists a nonempty smooth geometrically integral curve $C_p\subset\mathbf P^3_{\mathbf F_p}$ such that, for every integer $n\ge 1$,

$$
C_p\text{ admits a flat embedded lift in }\mathbf P^3_{\mathbf Z/p^n\mathbf Z}
\quad\Longleftrightarrow\quad n\le b(p),
\qquad
b(p)=\begin{cases}
1 & p\text{ odd},\\
2 & p=2.
\end{cases}
$$

In particular, the first failure of lifting depends on the prime.

- **For every odd prime $p$**, there exists such a curve over $\mathbf F_p$ with **no flat embedded lift modulo $p^2$**. It has no lift modulo $p^n$ for any $n\ge 2$.
- **Over $\mathbf F_2$**, there exists such a curve that lifts smoothly modulo four and has **no flat embedded lift modulo eight**. It has no lift modulo $2^n$ for any $n\ge 3$.

Here $W_n(\mathbf F_p)=\mathbf Z/p^n\mathbf Z$. Length one is the given embedding. For each prime the same $C_p$ works for all positive lengths.

### The two Lean declarations

- `HartshorneC.smooth_lift_mod_four` proves the first sentence for every closed immersion of a smooth curve of relative dimension one. The lift is smooth of relative dimension one. Disconnected curves and curves contained in a plane are included.
- `HartshorneC.finite_witt_lengths` proves the displayed equivalence. The prime is arbitrary, the curve and embedding may depend on the prime, and the length is quantified after both have been chosen.

In both declarations the special fibre recovers the given closed immersion by a Cartesian square for every indicated reduction map. [Solution.lean](Solution.lean) proves both declarations selected by [comparator.json](comparator.json).

## How this relates to Conjecture C

[Corollary 2 of the companion paper](https://github.com/matth-rambaud/ellia-hartshorne-conjecture-c/blob/78409bd6748f5294c13b2ba642c93fecb261bd3c/pdf/ellia_hartshorne_C.pdf) gives a smooth geometrically integral curve $U_p$ over each prime field with no embedded lift over any characteristic-zero local domain, even after extending the residue field.

**The finite step we reuse.** The companion construction recovers the difference of two divisors from a hypothetical lift. Separating them over a discrete valuation ring of ramification index $e$ takes a lift at length $2e+1$ to lines at length $e+1$. The incidence equations force $p=0$ there, a contradiction. For $e=1$ this excludes lifting modulo $p^3$ and leaves the question modulo $p^2$ open.

**In the other direction.** Failure modulo $p^2$ rules out a lift over $\mathbf Z_p$ by reduction. The same deduction fails for arbitrary ramification. When $e\ge 2$, the quotient by the square of a uniformizer is an $\mathbf F_p$-algebra, so every prime-field example lifts to it. For example, the equation $x^2=p$ has a solution in $\mathbf Z_p[\sqrt p]$ and none modulo $p^2$.

- **At two**, the new universal lifting argument combines with the companion incidence obstruction on the same curve $U_2$. Corollary 7 gives the sharp cutoff $2e$ for truncated ramified bases.
- **At odd primes**, the earlier calculation excludes length three when $e=1$. The length-two obstruction comes from a separate projection and splitting argument on a different curve. The transfer in Lemma 6 recovers a single effective divisor by lifting its defining section over the same ring. This preserves the obstruction at length two. We make no claim about lifting $U_p$ modulo $p^2$. Corollary 8 of the paper combines the constructions to give one curve with both obstructions, strengthening the earlier existence result.

Appendix B.4 passes directly from the ramified obstruction to arbitrary characteristic-zero local domains by Noetherian approximation. This step is needed only for the last conclusion of Corollary 8. The two selected Lean declarations cover Corollary 2. The paper also treats perfect fields in characteristic two and the odd-prime obstruction over the algebraic closure.

## Proof guide

[IncidenceWittZModFinal](HartshorneC/IncidenceWittZModFinal.lean) and [SmoothFour](HartshorneC/SmoothFour.lean) give the characteristic-two lifting result. [PrimeTwo](HartshorneC/PrimeTwo.lean) combines it with the incidence obstruction and proves the ramified bound for the characteristic-two example.

For odd primes, the paper uses a K3 surface and Bragg’s theorem to obtain an obstructed line bundle. Lean obtains its obstructed line bundle from the Frobenius graph on a product of elliptic curves. Both arguments use a projection and a splitting to transfer the obstruction to a space curve. In Lean, [OddPrimeSquare](HartshorneC/OddPrimeSquare.lean) supplies a smooth integral example over the prime field. The geometric integrality argument uses a high-degree smooth containing surface, constructs a smooth geometrically integral representative of a high hyperplane twist, and transfers any lift of that representative back to a lift of the original curve. [GeoPrimeSquare](HartshorneC/GeoPrimeSquare.lean) establishes the resulting obstruction modulo $p^2$.

Base change carries any flat embedded lift to every smaller positive length. The obstructions at length two for odd primes and at length three for $p=2$ therefore yield the exact bounds.

## Reproducing the proof

Install [elan](https://github.com/leanprover/elan) and use the committed Lean toolchain and Lake manifest.

```sh
sha256sum -c sources.sha256
lake build
lake env lean Solution.lean
```

[Challenge.lean](Challenge.lean) states both results using Mathlib alone and contains two deliberate Comparator placeholders. The proof in [Solution.lean](Solution.lean) imports the project library. Its axiom reports cover both declarations. Comparator permits `propext`, `Quot.sound`, and `Classical.choice`.

After building, use `leanexport` and `con-ron` with the pinned toolchain to compare the elaborated statements and replay the proof. Allow several gigabytes for the temporary exports.

```sh
out=$(mktemp -d)
for file in Challenge Solution; do
  lake env leanexport "$file" -- Quot Quot.mk Quot.lift Quot.ind \
    HartshorneC.smooth_lift_mod_four HartshorneC.finite_witt_lengths \
    propext Quot.sound Classical.choice Nat.add Nat.sub Nat.mul Nat.pow \
    Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor \
    Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce \
    Nat String String.mk Char optParam autoParam semiOutParam outParam \
    > "$out/$file.ndjson"
done
lake comparator --config comparator.json \
  --challenge-from-export "$out/Challenge.ndjson" \
  --solution-from-export "$out/Solution.ndjson"
con-ron --verified --jobs=8 "$out/Solution.ndjson"
```

## Authorship and license

Matthieu Rambaud directed the research. OpenAI Codex and delegated agents assisted with the mathematics, formalization, exposition and verification. See [formalization.yaml](formalization.yaml) for sources and review status.

Released under the [Apache License 2.0](LICENSE).

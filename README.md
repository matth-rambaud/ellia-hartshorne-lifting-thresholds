# Embedded lifting thresholds for smooth space curves

The Lean theorem [HartshorneC.embedded_lifting_thresholds](HartshorneC/ThresholdBundle.lean) proves three statements about closed immersions in projective three-space.

* For each odd prime p there exists a nonempty smooth geometrically integral curve over the prime field with no flat embedded lift over ℤ/p²ℤ.
* Every smooth space curve over 𝔽₂ has a smooth embedded lift over ℤ/4ℤ. This clause does not require the curve to be integral.
* Some nonempty smooth geometrically integral space curve over 𝔽₂ has no flat embedded lift over ℤ/8ℤ. The preceding clause applies to this same curve.

Each lift must recover the given embedded curve by base change. These assertions concern the indicated residue rings. They do not by themselves exclude lifts over arbitrarily ramified discrete valuation rings.

## Proof guide

[OddPrimeSquare](HartshorneC/OddPrimeSquare.lean) supplies a smooth integral example over each odd prime field. To obtain geometric integrality, [GeoSurface](HartshorneC/GeoSurface.lean) constructs smooth containing surfaces of arbitrarily high degree over the prime field. [GeoFamily](HartshorneC/GeoFamily.lean) bounds the ranks of the gradients, and [PinchGeoShortening](HartshorneC/PinchGeoShortening.lean) reduces a finite family of forms while controlling the loci where the rank drops. The recursion in [PinchGeoJetRecursion](HartshorneC/PinchGeoJetRecursion.lean) produces one form whose gradient never vanishes at a projective point.

[GeoCombine](HartshorneC/GeoCombine.lean) replaces the original curve by a smooth geometrically integral representative of a high hyperplane twist on the surface. [GeoTransfer](HartshorneC/GeoTransfer.lean) and [GeoRecover](HartshorneC/GeoRecover.lean) transfer any flat embedded lift of that representative back to a lift of the original curve. [GeoPrimeSquare](HartshorneC/GeoPrimeSquare.lean) applies this implication by contradiction.

[SmoothFour](HartshorneC/SmoothFour.lean) gives both results over 𝔽₂, including a single witness that lifts smoothly modulo four and has no flat embedded lift modulo eight.

## Checking the package

Run `sha256sum -c sources.sha256`, then `lake build` with the pinned Lean and dependencies. Run `lake env lean Solution.lean` for the axiom report. [Challenge.lean](Challenge.lean) is the independent Mathlib statement with one intentional comparator placeholder. [Solution.lean](Solution.lean) imports the proof. [comparator.json](comparator.json) selects the theorem and permits only `propext`, `Quot.sound`, and `Classical.choice`.

## Scope and provenance

The comparison addresses the indicated prime-field cases of the project manuscript *The first Witt lifting of smooth space curves*. The stronger claims concerning arbitrary perfect fields of characteristic two and residue-field extensions in odd characteristic lie outside this comparison. The [companion formalization](https://github.com/matth-rambaud/ellia-hartshorne-conjecture-c) treats the characteristic-zero problem of Ellia and Hartshorne. It shares the incidence argument used for the example modulo eight.

Matthieu Rambaud directed this work. OpenAI Codex and delegated agents developed and checked the Lean proofs. A separate agent reviewed the match between the statement and the prime-field claims. See [formalization.yaml](formalization.yaml) for sources, automation and limitations. The repository uses the [Apache 2.0 licence](LICENSE).

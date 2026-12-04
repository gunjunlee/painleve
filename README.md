# Painlevé I in finite characteristic

Lean 4 proofs for the normalized formal branch of Painlevé I at infinity. The branch is the unique series with zero constant term satisfying

$$Z + Z^2 - t + t(50\theta^2 Z - 2Z) = 0, \qquad \theta = t\frac{d}{dt}.$$

- [Formal branch](Painleve/Core.lean) · Existence, uniqueness, coefficient identities, polynomial reduction modulo powers of seven, and the rational identity modulo eleven.
- [Laurent derivative](Painleve/Infinity.lean) · Iteration and vanishing in characteristic $p$.
- [Nodal cubic](Painleve/NodalCoefficient.lean) and [smooth cubic](Painleve/SmoothCoefficient.lean) · Hasse and Cartier coefficient lemmas.
- [Intersection length](Painleve/IntersectionLength.lean) · Evaluation of the weighted Hilbert series identity.

Import `Painleve` to use all the proofs.

```sh
lake exe cache get
lake build
```

# Riemann's current lines in the Nobili experiment

Alexander J. D. Russell · [ORCID](https://orcid.org/0009-0005-1759-4460) · [Paper and archive](https://doi.org/10.5281/zenodo.25677837)

For every allowed geometry, an axisymmetric Green potential and its normalized Stokes stream exist. Each interior off-axis current line is a single smooth graph from the point source to a unique exit on the plate. Its second derivative is strictly negative at every interior point. In particular, none of these lines has an inflection.

[Riemann's 1855 paper](https://doi.org/10.1002/andp.18551710506) suggested at most one inflection. [Question 8 of *Forgotten open questions II*](https://github.com/KokunoYumeto/forgotten-open-questions/blob/567cdc41d105e38dda0eb9f6fa9c0b3f4c2dedcf/volume2/forgotten_open_questions_II.pdf) asks about the interior lines, the strict sign and the surface source.

## What the four theorems say

[Challenge.lean](Challenge.lean) defines the entire model over Mathlib. The source has height $0<a\le h$, where $h$ is the depth and the plate is at $z=0$. A positive $c$ is the radius of an insulating wall. The convention $c=0$ means the infinite slab. The potential is reflected oddly and the stream evenly across the grounded plate. The singular coefficient is one for an interior electrode and two at the surface.

* **`Nobili.all_cylinders`** constructs the potential $u$ and stream $v$ from $a,h,c$ alone. The potential is bounded on each physical strip away from the axis. In the open meridian, $v_r=r u_z$, $v_z=-r u_r$, $0<v<2$ and $v_z>0$. The numerator
  $$K=v_{rr}v_z^2-2v_{rz}v_r v_z+v_{zz}v_r^2$$
  and the downward curvature $K/(v_r^2+v_z^2)^{3/2}$ are positive. Each level $0<s<2$ has exactly one exit radius $R$, strictly inside any wall. Its interior points are precisely $(r,g(r))$ for $0<r<R$, with $g''<0$. The continuous extension satisfies $g(0)=a$ and $g(R)=0$.
* **`Nobili.open_slab`** gives these conclusions without a wall and identifies the potential for every $r>0$ and real $z$ with the alternating image series in the paper's appendix.
* **`Nobili.potential_unique`** identifies any two potentials satisfying the stated Green conditions at every positive radius in the closed reflected layer, including a finite wall. These conditions include smoothness up to the faces away from the axis, a smooth pole remainder in squared radius and a bound on the radial derivative away from the axis.
* **`Nobili.stream_unique`** identifies two normalized streams for the same parameters at all positive radii, even for different input potentials. The normalization includes the exterior value two, a regular axis extension off the source segment and a point-source error bounded by a constant times $r^2$.

The curvature conclusion concerns the open liquid. The graph extends continuously to its endpoints without a curvature assertion there. Values of the total Lean functions at unspecified axis points are immaterial. Uniqueness is in the stated regular classes and leaves those values free.

## How the proof reaches existence

The [slab construction](NobiliProofs/Slab/Solution.lean) checks the reflected charges and the pole. For a finite vessel, a [Fourier expansion](NobiliProofs/Vessel/Fourier.lean) and circular averages supply a [correction with the required symmetries](NobiliProofs/Vessel/Symmetry.lean). Adding it cancels the side flux. [Existence](NobiliProofs/Vessel/Existence.lean) then supplies the Green data in both cases.

[Field](NobiliProofs/Field.lean) constructs the stream by integrating the radial derivative from the observation height to the top. The curvature proof lifts $(2-v)/(2r^2)$ to a harmonic function in five dimensions. A two-point comparison, dilation derivatives and a strong minimum principle give strictness. [Lines](NobiliProofs/Lines.lean) gives the level graphs and endpoints. The [uniqueness proof](NobiliProofs/Vessel/Unique.lean) first uses stream uniqueness to identify vertical derivatives of the potentials and then uses the grounded plate to fix the constant.

The [Lean 4.33.1 release](https://github.com/AlexxRussell/riemann-1855-nobili-streamlines/tree/v1.0.0) includes the original stream, graph and potential implications. The present 76-module Lean 4.37.1 development adds the slab and finite-vessel constructions and potential uniqueness. It proves existence directly for the regular model without assuming a weak solution or formalizing the paper's separate weak-solution regularity argument. No priority claim is made.

## Verification

With Elan, Git and Linux bubblewrap, run these commands from a fresh checkout.

```sh
lake exe cache get
lake build
lake comparator --config comparator.json
```

[Solution.lean](Solution.lean) imports the [proof library](NobiliProofs.lean) and prints the axioms of all four theorems. The four deliberate placeholders in the independent Challenge are the questions for Comparator. No proof imports the Challenge. [comparator.json](comparator.json) permits only `propext`, `Classical.choice` and `Quot.sound`. The [preflight](.github/workflows/palomar.yml) calls Palomar's full workflow on this branch.

See [formalization.yaml](formalization.yaml) for sources, automated assistance, review and limitations. This checkout is licensed under [MIT](LICENSE). The archived paper retains its original licence.

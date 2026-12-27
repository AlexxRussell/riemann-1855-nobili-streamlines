# Riemann's Current Lines in the Nobili Experiment

**Alexander J. D. Russell** · [ORCID 0009-0005-1759-4460](https://orcid.org/0009-0005-1759-4460) · Version 1.0.0 · Zenodo DOI: [10.5281/zenodo.25677837](https://doi.org/10.5281/zenodo.25677837)

[Read the paper (PDF)](paper/nobili.pdf) · [LaTeX source](paper/nobili.tex) · [Lean 4.33.1 formalization](lean/) · [Citation metadata](ZENODO_METADATA.json)

## Main Theorem

In his 1855 paper on Nobili's coloured rings, Bernhard Riemann remarked in passing that the current lines in a horizontal conducting layer have at most one inflection point. Answering Question 8 of *Forgotten Open Questions II*, we prove the stronger strict curvature theorem: every interior off-axis current line is strictly concave down throughout the open liquid, with strictly negative second derivative and zero inflection points all the way from the point electrode to the grounded plate. The result holds for every source height (including a surface electrode) and for every radius of an insulating cylindrical wall (including an unbounded open slab).

## Proof Idea

1. **Five-dimensional harmonic lift:** Reflecting across the grounded plate and setting $r = |x|$ in four horizontal coordinates transforms the stream function into a positive harmonic function $H = (2 - v)/(2r^2)$ on a five-dimensional cylinder with the source segment removed.
2. **Midpoint convexity:** Perturbing $F = H^-0.5$ at midpoints with explicit barrier singularities at the ends of the source segment and comparing scaled translations proves convexity without interior maxima.
3. **Strict curvature:** A dilation argument and strong minimum principle rule out flat Hessian directions, yielding strict negativity of $Z''(r)$ along every interior level curve.

## Formal Verification (Stock Lean 4.33.1)

The core curvature, strict sign, uniqueness, level-graph, and Green-potential implication theorems (`Nobili.riemann_nobili`, `Nobili.no_inflections`, `Nobili.stream_unique`, `Nobili.all_levels`, `Nobili.green_lines`) are formally verified in unmodified stock Lean `4.33.1` across `lean/`, `flow/`, and `potential/` (using only `propext`, `Classical.choice`, and `Quot.sound`), accompanied by exact algebraic and numerical checks in `code/`.

## Acknowledgements and Use of Automated Tools

The author directed the investigation, formalization, and verification and takes full responsibility for the mathematical content. Large language models and automated reasoning tools were used to assist with proof search, literature checks, drafting, and Lean 4 formalization. The unmodified Lean 4.33.1 kernel independently checked the formalized statements.

## License

Dual license: CC-BY-4.0 for the manuscript and explanatory prose; MIT (see [LICENSE-CODE.txt](LICENSE-CODE.txt)) for the Lean formalization and scripts.

# Vendored files

The files `HarmonicEnsemble/Sphere/*.lean` and `HarmonicEnsemble/Sphere/Jacobi/*.lean` were taken from the project `FeketeSphere`, the formalization of J. Marzo
and J. Ortega-Cerdà, *Equidistribution of Fekete points on the sphere* (MR2726443), repository `joaquimortega/MR2726443`, Apache-2.0, by the same
author; some of them come from the formalization of MR2418285 (repository `joaquimortega/MR2418285`). The namespace `FeketeSphere` was renamed to
`HarmonicEnsemble`, and the definition of `jacobiPoly` was moved to `HarmonicEnsemble/Defs.lean`.
The definitions of the sphere, the caps, the surface measure and the spaces of polynomials in `HarmonicEnsemble/Defs.lean` are those of that project.
Only what this project uses is kept: the files `Annulus.lean`, `Doubling.lean`, `TrigPoly.lean` and `Peak.lean` were removed (the lemma
`exists_zonal_mem_polySpace` of the last one is now in `SpherePoly.lean`), and also the unused lemmas of the other files: the averaging and
continuity lemmas on caps (`CapMeasure.lean`), Bernstein's inequality and the products of polynomials (`SpherePoly.lean`), and a few others.

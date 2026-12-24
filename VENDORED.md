# Vendored files

The files `HarmonicEnsemble/Sphere/*.lean` and `HarmonicEnsemble/Sphere/Jacobi/*.lean` were taken from the project `FeketeSphere`, the formalization of J. Marzo
and J. Ortega-Cerdà, *Equidistribution of Fekete points on the sphere* (MR2726443), repository `joaquimortega/MR2726443`, Apache-2.0, by the same
author; some of them come from the formalization of MR2418285 (repository `joaquimortega/MR2418285`). The namespace `FeketeSphere` was renamed to
`HarmonicEnsemble`, and the definition of `jacobiPoly` was moved to `HarmonicEnsemble/Defs.lean`.
The definitions of the sphere, the caps, the surface measure and the spaces of polynomials in `HarmonicEnsemble/Defs.lean` are those of that project.

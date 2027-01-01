/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Air Fable, Claude-assisted)
-/
/-
Parent unit L1 (the related development), J-pullback. Elaborated in the final whole-chain run.
No `sorry`, `admit`, `axiom`, `native_decide` or placeholder, and no hypothesis containing its own
conclusion. Fresh parent-authored text (project review).
Base: final statement A05 (sha256 2cdcd1b9…; FC1 unchanged since 71909cd8). Proposed module
`RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.JPullback`.
-/
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.JPullback
import DifferentialGeometry.Tensor.Alternating.BundleCompSmooth

/-!
# Obligation O1: smoothness of the J-pullback (separate module, P004 layout repair)

* **O3** `canonicalJ_isComplexI`. The canonical structure is multiplication by `i` in the
  canonical identification `Tₓ M = E`. This copies the 10-line production proof of
  `MixedTrace.canonicalJ_apply` (`ComplexMixedTraceVolume.lean` l.247), which avoids that heavy
  import. Ingredients: the public `chartDerivative_canonicalRealTangentJ` and
  `mfderiv_extChartAt_self`.
* **O1** `jPullbackSmooth`. DG `ContMDiff.alternating_bundle_comp`
  (`Tensor/Alternating/BundleCompSmooth.lean` l.73), applied with `T = α` and `A = J`, both
  smooth sections.
* **Algebra.** Evaluation, `0`, `+`, `•`, `-`, degree `0`, casts and wedges, all pointwise.
* **Chart transport** `chartPullback_jPullback`. In a holomorphic chart, `J^*` becomes
  precomposition with `J₀ = i·`. The proof uses `canonicalRealTangentJ_chart_inverse` and
  `IsInvertible.inverse_apply_eq`.
-/

noncomputable section

open Set Filter MeasureTheory Bundle IsManifold ContinuousAlternatingMap
open scoped Manifold ContDiff Topology

namespace ComplexManifold.PotentialCurrent

open DifferentialGeometry
open DifferentialGeometry.DifferentialForm (exteriorDerivative wedge reindex chartTopCoefficient
  chartTopIntegral chartPullback)

universe uE uM

-- (P002 proof-copy repair) Only the binders these lemmas use (`unusedSectionVars`).
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

attribute [local instance] ComplexManifold.realIsManifold
-- (P011 repair) No DG tangent normed local instances here: with them, the per-fiber normed binders
-- of `ContMDiff.alternating_bundle_comp` no longer match the tangent bundle (probes Q001/Q002).

/-! ## O1 -/

/-- **O1.** The J-pullback of a smooth form is a smooth section. -/
theorem jPullbackSmooth : JPullbackSmoothStatement (E := E) (M := M) := by
  intro k α
  change ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) ∞
    (fun x => (⟨x, (α x).compContinuousLinearMap (J x)⟩ : TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin k) E (TangentSpace 𝓘(ℝ, E)) ℝ
        (Bundle.Trivial M ℝ))))
  exact ContMDiff.alternating_bundle_comp (b := id) α.contMDiff (J (E := E) (M := M)).contMDiff

end ComplexManifold.PotentialCurrent

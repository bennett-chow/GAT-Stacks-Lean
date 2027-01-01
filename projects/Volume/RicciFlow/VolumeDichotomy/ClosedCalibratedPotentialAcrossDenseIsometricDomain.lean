/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCalibratedPotentialSpatialLipschitz
import DifferentialGeometry.Geometry.Operator.Pullback

/-! # Ambient distance control for a calibrated potential across the full regular slice -/
noncomputable section
open Set Function TopologicalSpace DifferentialGeometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.VolumeDichotomy

/-- The square root estimate extends to every pair of regular points when the ambient
distance is the intrinsic metric on a dense open domain. No minimizing curve through
the omitted set, or completeness of the regular manifold, is required. -/
theorem calibrated_potential_sqrt_bound_via_dense_isometric_domain
    {E H M X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [MetricSpace X]
    (g : SmoothRiemannianMetric I M) (f : M → ℝ) (sf : ContMDiff I 𝓘(ℝ) ∞ f)
    (gradient : ∀ x, normGradSqFun g f x ≤ f x) (e : M → X) (ce : Continuous e)
    (V : Opens M) (dense : Dense V.carrier)
    (metric : ∀ x y : V, riemannianEDistOf (g.restrictOpen V) x y = edist (e x.val) (e y.val)) :
    ∀ x y : M, edist (Real.sqrt (1 + f x)) (Real.sqrt (1 + f y)) ≤ edist (e x) (e y) := by
  let w := fun x => Real.sqrt (1 + f x)
  have sw : Continuous w := Real.continuous_sqrt.comp (continuous_const.add sf.continuous)
  let C := {q : M × M | edist (w q.1) (w q.2) ≤ edist (e q.1) (e q.2)}
  have closed : IsClosed C := isClosed_le ((sw.comp continuous_fst).edist
    (sw.comp continuous_snd)) ((ce.comp continuous_fst).edist (ce.comp continuous_snd))
  have inside : V.carrier ×ˢ V.carrier ⊆ C := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    let inc := (Subtype.val : V → M)
    have sm := sf.comp (contMDiff_subtype_val (I := I) (U := V))
    have bound (q : V) : normGradSqFun (g.restrictOpen V) (f ∘ inc) q ≤ (f ∘ inc) q := by
      have pull := normGradSqFun_localPull g inc (isLocalDiffeomorph_subtype_val (I := I) V)
        f q (sf.mdifferentiableAt (by simp))
      rw [localPullMetric_subtype_val] at pull
      exact pull.le.trans (gradient q.val)
    let a : V := ⟨x,hx⟩
    let b : V := ⟨y,hy⟩
    exact (calibrated_potential_shifted_sqrt_edist_le (g.restrictOpen V) sm bound a b).trans_eq
      (metric a b)
  exact fun x y => closure_minimal inside closed ((dense.prod dense) (x,y))

end RicciFlow.VolumeDichotomy

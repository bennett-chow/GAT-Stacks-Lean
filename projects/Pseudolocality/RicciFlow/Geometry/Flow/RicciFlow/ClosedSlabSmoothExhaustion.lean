/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.ClosedSlabExhaustionTransport
import RicciFlow.Geometry.Metric.Exhaustion.BoundedCurvature

/-! # One proper smooth exhaustion on a complete closed Ricci-flow slab -/
set_option autoImplicit false
noncomputable section
open Set Bundle DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open RicciFlow.Geometry.Metric
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.Flow
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]

/-- Complete bounded-curvature geometry and a bounded covariant Ricci derivative
produce one proper smooth distance exhaustion with uniform actual gradient,
two-sided Hessian and Laplacian bounds on the entire closed slab. -/
theorem IsRicciFlowOn.exists_smooth_exhaustion_on_closed_slab
    {g : ℝ → SmoothRiemannianMetric I M} {a b B R : ℝ}
    (hg : IsRicciFlowOn g (Icc a b)) (hab : a < b)
    (hcomplete : RiemannianMetricComplete (g a)) (hR : 0 ≤ R)
    (hRm : ∀ t ∈ Icc a b, ∀ x : M, normSq0S (g t) x 4 (metricRm04At (g t) x) ≤ B)
    (hNR : ∀ t ∈ Icc a b, ∀ x : M,
      Real.sqrt (normSq0S (g t) x 3 (metricNablaRic (g t) x)) ≤ R)
    (p : M) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ ρ : M → ℝ,
      ContMDiff I 𝓘(ℝ) ∞ ρ ∧ IsProperMap ρ ∧
      (∀ x, 1 + (riemannianEDistOf (g a) p x).toReal ≤ ρ x ∧
        ρ x ≤ C + (riemannianEDistOf (g a) p x).toReal) ∧
      ∀ t ∈ Icc a b, ∀ x : M,
        Real.sqrt ((g t).inner x (gradientFun (g t) ρ x) (gradientFun (g t) ρ x)) ≤ C ∧
        (∀ v : TangentSpace I x, |hessFun (g t) ρ x v v| ≤ C * (g t).inner x v v) ∧
        |laplacian (LeviCivita (g t)) (g t) ρ x| ≤ C := by
  obtain ⟨C₀, hC₀, ρ, hρ, hproper, hdist, hgrad, hhess⟩ :=
    exists_complete_smooth_distance_exhaustion_bounded_hessian (g a) hcomplete
      (Real.sqrt_nonneg B) (fun x => Real.sqrt_le_sqrt (hRm a ⟨le_rfl, hab.le⟩ x)) p
  obtain ⟨G, H, hG, hH, hb⟩ := hg.uniform_smooth_function_bounds_on_closed_slab hab hR
    hRm hNR hρ (zero_le_one.trans hC₀) hgrad hhess
  let C := max C₀ (max (Real.sqrt G) (max H ((Module.finrank ℝ E : ℝ) * H)))
  have hC₀C : C₀ ≤ C := le_max_left _ _
  have hGC : Real.sqrt G ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hHC : H ≤ C := (le_max_left _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  have hLC : (Module.finrank ℝ E : ℝ) * H ≤ C := (le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C, hC₀.trans hC₀C, ρ, hρ, hproper,
    fun x => ⟨(hdist x).1, (hdist x).2.trans (add_le_add hC₀C le_rfl)⟩, ?_⟩
  intro t ht x
  have hx := hb t ht x
  exact ⟨(Real.sqrt_le_sqrt hx.1).trans hGC,
    fun v => (hx.2.1 v).trans (mul_le_mul_of_nonneg_right hHC
      (metric_inner_self_nonneg (g t) x v)), hx.2.2.trans hLC⟩

end RicciFlow.Geometry.Flow

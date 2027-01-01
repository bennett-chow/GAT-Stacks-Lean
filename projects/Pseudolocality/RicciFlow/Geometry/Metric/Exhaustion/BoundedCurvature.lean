/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Exhaustion.GeodesicAverage
import DifferentialGeometry.Geometry.Comparison.Distance.Continuity
import Mathlib.Topology.Maps.Proper.Basic

/-! # A proper smooth exhaustion with two-sided Hessian control -/
set_option autoImplicit false
noncomputable section
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace
open Set Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Metric
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]

/-- Complete bounded-curvature geometry produces one proper smooth exhaustion
with additive distance comparison, bounded gradient and two-sided Hessian. No
Ricci-flow history, injectivity radius or curvature derivative bound is required. -/
theorem exists_complete_smooth_distance_exhaustion_bounded_hessian
    (g : SmoothRiemannianMetric I M) (hcomplete : RiemannianMetricComplete g)
    {B : ℝ} (hB : 0 ≤ B)
    (hRm : ∀ y : M, Real.sqrt (Tensor0SBundle.normSq0S (I := I) g y 4
      (DifferentialGeometry.Geometry.Curvature.metricRm04At (I := I) g y)) ≤ B)
    (p : M) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ ρ : M → ℝ,
      ContMDiff I 𝓘(ℝ) ∞ ρ ∧ IsProperMap ρ ∧
      (∀ x, 1 + (riemannianEDistOf g p x).toReal ≤ ρ x ∧
        ρ x ≤ C + (riemannianEDistOf g p x).toReal) ∧
      (∀ x, Real.sqrt (g.inner x (gradientFun g ρ x) (gradientFun g ρ x)) ≤ C) ∧
      (∀ x (v : TangentSpace I x), |hessFun g ρ x v v| ≤ C * g.inner x v v) := by
  obtain ⟨C, hC, F, hF, hdist, hderiv⟩ :=
    exists_smooth_distance_average_bounded_hessian g hcomplete hB hRm p
  let ρ : M → ℝ := fun x => 2 + F x
  have hρ : ContMDiff I 𝓘(ℝ) ∞ ρ := contMDiff_const.add hF
  have hlo (x : M) : 1 + (riemannianEDistOf g p x).toReal ≤ ρ x := by
    have h := (abs_le.mp (hdist x)).1
    dsimp only [ρ]
    linarith
  have hhi (x : M) : ρ x ≤ 3 + (riemannianEDistOf g p x).toReal := by
    have h := (abs_le.mp (hdist x)).2
    dsimp only [ρ]
    linarith
  have hproper : IsProperMap ρ := by
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨hρ.continuous, ?_⟩
    intro K hK
    obtain ⟨D, hD⟩ := hK.bddAbove
    refine (hcomplete.closedEBall_isCompact p (D - 1)).of_isClosed_subset
      (hK.isClosed.preimage hρ.continuous) ?_
    intro x hx
    have hd : (riemannianEDistOf g p x).toReal ≤ D - 1 := by
      have hh := hD hx
      linarith [hlo x]
    change riemannianEDistOf g p x ≤ ENNReal.ofReal (D - 1)
    rw [← ENNReal.ofReal_toReal (riemannianEDistOf_ne_top g p x)]
    exact ENNReal.ofReal_le_ofReal hd
  refine ⟨max 3 C, hC.trans (le_max_right _ _), ρ, hρ, hproper,
    fun x => ⟨hlo x, (hhi x).trans (add_le_add (le_max_left _ _) le_rfl)⟩, ?_, ?_⟩
  · intro x
    have he : gradientFun g ρ x = gradientFun g F x := by
      change gradientFun g (fun y => 2 + F y) x = _
      rw [gradientFun_add g (f := fun _ : M => (2 : ℝ)) mdifferentiableAt_const
        (hF.mdifferentiable (by simp) x),
        gradientFun_const, zero_add]
    rw [he]
    let v := gradientFun g F x
    have h := (hderiv x v).1
    rw [← inner_gradientFun g F x v] at h
    have hq := metric_inner_self_nonneg g x v
    rw [abs_of_nonneg hq] at h
    have hs := Real.sqrt_nonneg (g.inner x v v)
    have hs2 := Real.sq_sqrt hq
    have hc : Real.sqrt (g.inner x v v) ≤ C := by
      nlinarith [sq_nonneg (Real.sqrt (g.inner x v v) - C)]
    exact hc.trans (le_max_right _ _)
  · intro x v
    have he := DifferentialGeometry.Geometry.Connection.hessFun_add_const g 2
      isOpen_univ hF.contMDiffOn (mem_univ x)
    change |hessFun g (fun y => 2 + F y) x v v| ≤ _
    rw [he]
    exact ((hderiv x v).2).trans
      (mul_le_mul_of_nonneg_right (le_max_right 3 C) (metric_inner_self_nonneg g x v))

end RicciFlow.Geometry.Metric

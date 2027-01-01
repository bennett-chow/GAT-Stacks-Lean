/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors (Codex-assisted)

Save this file beside lakefile.toml in DifferentialGeometry revision
bafefb7ce5ce7e40417641d67e6e95727b7bba1f and run: lake lean WidthAlongFlow.lean
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Width.Comparison
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Families.WidthComparisonBound
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open Bundle Set Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.PDE.RicciFlow.Extinction.Width DifferentialGeometry.PDE.RicciFlow.Extinction.Families
open scoped Manifold ContDiff

-- The original one-map estimate used for individual families and for surgery.
#check DifferentialGeometry.PDE.RicciFlow.Extinction.Width.rfs_width_lipschitz

namespace RicciFlow.Book.DiskWidth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {D : RealTimeInterval}

private theorem quadratic_distortion (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b K : ℝ} (hab : a ≤ b) (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (x : M) (v : TangentSpace I x)
    (hRic : ∀ r ∈ Ioo a b, |S.ricciAt r x (vec2 v v)| ≤ K * (S.base.metric r).inner x v v) :
    Real.exp (-(2 * K * (b - a))) * (S.base.metric a).inner x v v ≤ (S.base.metric b).inner x v v ∧
    (S.base.metric b).inner x v v ≤ Real.exp (2 * K * (b - a)) * (S.base.metric a).inner x v v := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  by_cases hv : v = 0
  · subst v
    simp
  let m (r : ℝ) := (S.base.metric r).inner x v v
  have hpos (r : ℝ) : 0 < m r := (S.base.metric r).pos x v hv
  have hcont : ContinuousOn m D.carrier := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hS.smoothMetric.metricTensor_cont.eval_continuous
      (P := {s : ℝ // s ∈ D.carrier}) (τ := Subtype.val) (b := fun _ => x)
      continuous_subtype_val (fun p => p.2) continuous_const
      (v := fun i _ => vec2 v v i) (fun _ => continuous_const)
  obtain ⟨r, hr, hslope⟩ := exists_hasDerivAt_eq_slope (fun t => Real.log (m t))
    (fun t => -2 * S.ricciAt t x (vec2 v v) / m t) hab
    ((hcont.mono hslab).log fun t _ => (hpos t).ne')
    (fun t ht => (metricDerivAt (I := I) S hS ⟨t, hreg ht⟩ x v v).log (hpos t).ne')
  have he : |Real.log (m b) - Real.log (m a)| ≤ 2 * K * (b - a) := by
    have h := congrArg abs hslope
    rw [abs_div, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_pos (hpos r), abs_div, abs_of_pos (sub_pos.mpr hab)] at h
    apply (div_le_iff₀ (sub_pos.mpr hab)).mp
    rw [← h]
    apply (div_le_iff₀ (hpos r)).mpr
    linarith [hRic r hr]
  obtain ⟨hl, hu⟩ := abs_le.mp he
  constructor
  · change Real.exp _ * m a ≤ m b
    rw [← Real.exp_log (hpos a), ← Real.exp_add, ← Real.exp_log (hpos b)]
    apply Real.exp_le_exp.mpr
    linarith
  · change m b ≤ Real.exp _ * m a
    rw [← Real.exp_log (hpos a), ← Real.exp_add, ← Real.exp_log (hpos b)]
    apply Real.exp_le_exp.mpr
    linarith

variable [I.Boundaryless] [CompactSpace M] [ConnectedSpace M]

/-- A uniform Ricci bound compares the same disk width at two times of a smooth flow. -/
-- BEGIN READER width_distortion
theorem width_distortion (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b K : ℝ} (hab : a ≤ b) (hK : 0 ≤ K) (hslab : Icc a b ⊆ D.carrier)
    (hreg : Ioo a b ⊆ D.regular)
    (hRic : ∀ r ∈ Ioo a b, ∀ x (v : TangentSpace I x),
      |S.ricciAt r x (vec2 v v)| ≤ K * (S.base.metric r).inner x v v)
    (ξ : FreeContractibleSphereClass M) :
    Real.exp (-(2 * K * (b - a))) * classWidth (S.base.metric a) ξ ≤
      classWidth (S.base.metric b) ξ ∧
    classWidth (S.base.metric b) ξ ≤
      Real.exp (2 * K * (b - a)) * classWidth (S.base.metric a) ξ := by
  have lower : (Real.exp (-(K * (b - a)))) ^ 2 = Real.exp (-(2 * K * (b - a))) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have upper : (Real.exp (K * (b - a))) ^ 2 = Real.exp (2 * K * (b - a)) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hmetric (x : M) (v : TangentSpace I x) :=
    quadratic_distortion S hS hab hslab hreg x v (fun r hr => hRic r hr x v)
  rw [← lower, ← upper] at *
  exact classWidth_metric_comparison _ _ (Real.exp_pos _) (Real.exp_le_exp.mpr
    (by linarith [mul_nonneg hK (sub_nonneg.mpr hab)])) hmetric ξ
-- END READER width_distortion

omit [CompleteSpace E] in
/-- The normalized smooth width deadline, with continuity and nonnegativity
supplied for the disk width of the specified class. -/
-- BEGIN READER smooth_deadline_of_forward_estimate
theorem smooth_deadline_of_forward_estimate {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (hslab : Icc a t ⊆ D.carrier) (g : ℝ → SmoothRiemannianMetric I M)
    (hg : MetricFamilySmoothOn D g) (ξ : FreeContractibleSphereClass M)
    (hforward : HasWidthForwardDifferenceBoundOn a t (fun r => classWidth (g r) ξ)) :
    t ≤ a + extinctionThreshold (4 * a + 1) (4 * classWidth (g a) ξ) / 4 := by
  apply le_extinctionThreshold_of_forwardDifference ha hat
    ((continuousOn_classWidth_metricFamily D g hg ξ).mono hslab)
  · exact fun r _ => classWidth_nonneg (g r) ξ
  · exact hforward
-- END READER smooth_deadline_of_forward_estimate

end RicciFlow.Book.DiskWidth

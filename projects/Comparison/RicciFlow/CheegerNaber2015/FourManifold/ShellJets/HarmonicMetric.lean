/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.ShellJets.NormalizedMetric
import RicciFlow.CheegerNaber2015.HarmonicRadius.Holder.InteriorConvergence
import RicciFlow.CheegerNaber2015.RegularConvergence.FiniteCover.Assemble

/-! Convergence of the actual original metric to the prescribed smooth metric in C¹,α on
the common harmonic parameters of a marked regular cover. -/
noncomputable section
open Manifold Metric Set Filter
open scoped Manifold ContDiff Topology NNReal
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Curvature Tensor.Coordinates Tensor0SBundle
open Analysis.Schauder
variable {n : ℕ} [NeZero (Module.finrank ℝ (Coordinates n))] {J : Type*} {M : ℕ → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Coordinates n) (M i)]
  [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]
  {Y : Type*} [MetricSpace Y] {U : TopologicalSpace.Opens Y} [ChartedSpace (Coordinates n) U]
  [IsManifold (𝓡 n) ∞ U] {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)}
  {q : SmoothRiemannianMetric (𝓡 n) U} {C : RegularChartFamily J U M g}
  {p : ∀ i, M i} {F : ∀ i, M i → Y} {K : Set Y}
local notation "E" => Coordinates n

/-- Each metric entry and its derivative converge to the entries of the given smooth model.
The derivatives converge in every sub-Lipschitz Hölder norm on compact subdisks. -/
theorem IsRegularChartCover.metric_entry_C1_holder
    (H : IsRegularChartCover q C p F K) (j : J) {N : ℝ}
    (hRic : ∀ i (z : coordinateBall n (C.radius j)), Real.sqrt (normSq0S (g i) (C.chart j i z)
      2 (metricRicciAt (g i) (C.chart j i z))) ≤ N)
    {A : Set E} (hA : IsCompact A) (hAm : A ⊆ ball 0 (C.middle j))
    {α : ℝ≥0} (hα : α < 1) (l t : ModelIndex n) :
    let u i x := pullbackMetricCoefficients (g i) (C.chart j i) x (modelBasis n l) (modelBasis n t)
    let v x := pullbackMetricCoefficients q (C.model j) x (modelBasis n l) (modelBasis n t)
    TendstoUniformlyOn u v atTop A ∧ TendstoUniformlyOn (fun i => fderiv ℝ (u i))
      (fderiv ℝ v) atTop A ∧ Tendsto (fun i => eHolderSeminormOn α A
        (fderiv ℝ (u i) - fderiv ℝ v)) atTop (𝓝 0) := by
  intro u v
  obtain ⟨β,hαβ,hβ⟩ := exists_between hα
  have hm := (C.middle_lt j).le.trans (C.outer_le j)
  have hsm i : ContDiffOn ℝ ∞ (u i) (ball 0 (C.radius j)) := by
    let h := (C.harmonic j i).chart
    apply (contDiffOn_parameterScalar (h.contMDiff_metricEntry l t)).congr
    intro x hx
    let z : coordinateBall n (C.radius j) := ⟨x,hx⟩
    change _ = parameterScalar _ (z:E)
    rw [parameterScalar_apply,h.metricEntry_eq_evaluation]
  have hv (A' : Set E) (hA' : A' ⊆ ball 0 (C.middle j)) : TendstoUniformlyOn u v atTop A' := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    let B := ‖modelBasis n l‖ * ‖modelBasis n t‖
    have hB : 0 ≤ B := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hB' : 0 < 1 + B := by linarith
    let d := ε / (1+B)
    have hd : 0 < d := div_pos hε hB'
    filter_upwards [H.metric j d hd] with i hi x hx
    have hh := hi x (ball_subset_closedBall (hA' hx)) (modelBasis n l) (modelBasis n t)
    change |v x - u i x| ≤ d * _ * _ at hh
    rw [Real.dist_eq]
    apply hh.trans_lt
    rw [mul_assoc]
    change d * B < ε
    have he : d * (1+B) = ε := div_mul_cancel₀ _ hB'.ne'
    linarith
  have hden (A' : Set E) (hc : IsCompact A') (hs : A' ⊆ ball 0 (C.middle j)) :=
    exists_holder_fderiv_pullbackMetric_entry (C.harmonic j) hRic hc
      (hs.trans (ball_subset_ball hm)) (bot_le.trans_lt hαβ) hβ l t
  have hD := (contDiffOn_and_fderiv_convergence_of_interior_holder
    (bot_le.trans_lt hαβ)
    (fun i x hx => ((hsm i).contDiffAt (isOpen_ball.mem_nhds (ball_subset_ball hm hx)))
      |>.differentiableAt (by simp)) hden (fun A' _ hs => hv A' hs)).2 A hA hAm
  obtain ⟨D,hD'⟩ := hden A hA hAm
  exact ⟨hv A hAm,hD,tendsto_eHolderSeminormOn_sub_of_uniform hαβ hD' hD⟩

end DifferentialGeometry.HarmonicRadius

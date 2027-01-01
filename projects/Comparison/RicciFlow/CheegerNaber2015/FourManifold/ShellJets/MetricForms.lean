/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.ShellJets.HarmonicMetric
import RicciFlow.CheegerNaber2015.RegularConvergence.Composition

/-! Uniform operator-norm convergence of metric forms and their full first derivatives. -/
noncomputable section
open Manifold Metric Set Filter
open scoped Manifold ContDiff Topology NNReal
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Curvature Tensor.Coordinates Tensor0SBundle
variable {n : ℕ}
local notation "E" => Coordinates n

private theorem tendsto_clm_modelBasis {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : ℕ → E →L[ℝ] V} {B : E →L[ℝ] V}
    (h : ∀ l : ModelIndex n, Tendsto (fun i => A i (modelBasis n l)) atTop
      (𝓝 (B (modelBasis n l)))) :
    Tendsto A atTop (𝓝 B) := by
  let b := modelBasis n
  let e : (E →L[ℝ] V) ≃L[ℝ] (ModelIndex n → V) :=
    (b.equivFunL.arrowCongr (ContinuousLinearEquiv.refl ℝ V)).trans (ContinuousLinearEquiv.piRing _)
  have he (P : E →L[ℝ] V) (i : ModelIndex n) : e P i = P (b i) := by
    change P (b.equivFunL.symm (Pi.single i 1)) = P (b i)
    congr 1
    change b.equivFun.symm (Pi.single i 1) = b i
    simp
  have ht : Tendsto (fun i => e (A i)) atTop (𝓝 (e B)) := tendsto_pi_nhds.mpr fun j =>
    by simpa only [he] using h j
  simpa only [Function.comp_def,e.symm_apply_apply] using e.symm.continuousAt.tendsto.comp ht

private theorem fderiv_entry {A : E → MetricCoefficients n} {x : E}
    (h : DifferentiableAt ℝ A x) (v w d : E) :
    fderiv ℝ (fun z => A z v w) x d = fderiv ℝ A x d v w := by
  rw [fderiv_apply_fixed (h.clm_apply (differentiableAt_const _)), fderiv_apply_fixed h]

variable [NeZero (Module.finrank ℝ (Coordinates n))] {J : Type*} {M : ℕ → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Coordinates n) (M i)]
  [∀ i, IsManifold (𝓡 n) ∞ (M i)]
  [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)] {Y : Type*} [MetricSpace Y]
  {U : TopologicalSpace.Opens Y} [ChartedSpace (Coordinates n) U] [IsManifold (𝓡 n) ∞ U]
  {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)} {q : SmoothRiemannianMetric (𝓡 n) U}
  {C : RegularChartFamily J U M g} {p : ∀ i, M i} {F : ∀ i, M i → Y} {K : Set Y}

theorem IsRegularChartCover.metric_forms_C1 (H : IsRegularChartCover q C p F K) (j : J) {N : ℝ}
    (hRic : ∀ i (z : coordinateBall n (C.radius j)), Real.sqrt (normSq0S (g i) (C.chart j i z)
      2 (metricRicciAt (g i) (C.chart j i z))) ≤ N)
    {L : Set E} (hL : IsCompact L) (hm : L ⊆ ball 0 (C.middle j)) :
    let A i := pullbackMetricCoefficients (g i) (C.chart j i)
    let B := pullbackMetricCoefficients q (C.model j)
    TendstoUniformlyOn A B atTop L ∧ TendstoUniformlyOn (fun i => fderiv ℝ (A i))
      (fderiv ℝ B) atTop L := by
  intro A B
  let b := modelBasis n
  have ha i : ContDiffOn ℝ ∞ (A i) (ball 0 (C.radius j)) :=
    contDiffOn_pullback_metric_coefficients _ isOpen_ball (C.harmonic j i).chart.smooth
  have hb : ContDiffOn ℝ ∞ B (C.model j).source :=
    contDiffOn_pullback_metric_coefficients _ (C.model j).open_source (C.smooth j)
  have hbr := (C.model j).open_source
  have hKL : L ⊆ (C.model j).source :=
    C.source_eq j ▸ hm.trans (ball_subset_ball (C.middle_lt j).le)
  have hKr := hm.trans (ball_subset_ball ((C.middle_lt j).le.trans (C.outer_le j)))
  have hb' x (hx : x ∈ L) := hb.contDiffAt (hbr.mem_nhds (hKL hx))
  have ha' i x (hx : x ∈ L) := (ha i).contDiffAt (isOpen_ball.mem_nhds (hKr hx))
  have hconv i l := H.metric_entry_C1_holder j hRic hL hm (α := 0) (by norm_num) i l
  have hs (l t : ModelIndex n) x (hx : x ∈ L) : ContDiffAt ℝ ∞ (fun z => B z (b l) (b t)) x :=
    ((hb' x hx).clm_apply contDiffAt_const).clm_apply contDiffAt_const
  constructor
  · apply Metric.tendstoUniformlyOn_of_compact_moving hL (hb.continuousOn.mono hKL)
    intro σ hσ z hz x hx ht
    apply tendsto_clm_modelBasis
    intro l
    apply tendsto_clm_modelBasis
    intro t
    exact Metric.tendsto_uniform_moving (hconv l t).1 (fun y hy =>
      (hs l t y hy).continuousAt.continuousWithinAt) hσ.tendsto_atTop hz hx ht
  · apply Metric.tendstoUniformlyOn_of_compact_moving hL (fun x hx =>
      ((hb' x hx).fderiv_right (m := 1) (by simp)).continuousAt.continuousWithinAt)
    intro σ hσ z hz x hx ht
    apply tendsto_clm_modelBasis
    intro d
    apply tendsto_clm_modelBasis
    intro l
    apply tendsto_clm_modelBasis
    intro t
    have hv := Metric.tendsto_uniform_moving (hconv l t).2.1 (fun y hy =>
      ((hs l t y hy).fderiv_right (m := 1) (by simp)).continuousAt.continuousWithinAt)
      hσ.tendsto_atTop hz hx ht
    have hh := (ContinuousLinearMap.apply ℝ ℝ (b d)).continuous.continuousAt.tendsto.comp hv
    change Tendsto (fun i => fderiv ℝ (fun y => A (σ i) y (b l) (b t)) (z i) (b d)) atTop
      (𝓝 (fderiv ℝ (fun y => B y (b l) (b t)) x (b d))) at hh
    rw [fderiv_entry ((hb' x hx).differentiableAt (by simp))] at hh
    exact hh.congr (fun i =>
      fderiv_entry ((ha' (σ i) (z i) (hz i)).differentiableAt (by simp)) (b l) (b t) (b d))

end DifferentialGeometry.HarmonicRadius

/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.ShellEmbedding.Inverse
import DifferentialGeometry.Geometry.Metric.Pullback.Continuity

/-! Uniform metric strain of the comparison on a general smooth limit manifold. -/
noncomputable section
open Manifold Metric Set Filter Function
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry
variable {n : ℕ} {N : Type*} [MetricSpace N] [ChartedSpace (Coordinates n) N]
  [IsManifold (𝓡 n) ∞ N] {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (Coordinates n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
  {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)}
  {J : Type*} {C : RegularChartFamily J N M g} {P : ∀ i, M i → N} {O L : Set N}
local notation "E" => Coordinates n
local notation "Forms" => E →L[ℝ] E →L[ℝ] ℝ

private theorem continuous_bilinear_pullback :
    Continuous (fun p : Forms × (E →L[ℝ] E) => p.1.bilinearComp p.2 p.2) := by
  let F := ContinuousLinearMap.flipₗᵢ ℝ E E ℝ
  exact F.continuous.comp ((F.continuous.comp (continuous_fst.clm_comp continuous_snd)).clm_comp
    continuous_snd)

/-- Pulling an arbitrary smooth metric through the almost-identity parameter maps preserves
the limiting metric in uniform bilinear operator norm on every compact parameter window. -/
theorem RegularChartFamily.IsLocalComparison.eventually_parameter_metric
    (h : C.IsLocalComparison P O) (q : SmoothRiemannianMetric (𝓡 n) N)
    (j : J) {K : Set E} (hK : IsCompact K) (hm : K ⊆ ball 0 (C.middle j))
    (hO : MapsTo (C.model j) K O) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ z ∈ K, ‖pullbackMetricCoefficients q (P i ∘ C.chart j i) z -
      pullbackMetricCoefficients q (C.model j) z‖ < ε := by
  let e := C.model j
  let T i := e.symm ∘ P i ∘ C.chart j i
  let A := pullbackMetricCoefficients q e
  have hsrc : K ⊆ e.source := C.source_eq j ▸ hm.trans (ball_subset_ball (C.middle_lt j).le)
  have hA : ContinuousOn A e.source := continuousOn_pullback_metric_coefficients_of_contMDiffOn_one
    q e.open_source ((C.smooth j).of_le (by simp))
  obtain ⟨hsm,_,hv,hD⟩ := h.estimates j K hK hm hO
  have H : TendstoUniformlyOn (fun i z => (A (T i z)).bilinearComp
      (fderiv ℝ (T i) z) (fderiv ℝ (T i) z)) A atTop K := by
    apply Metric.tendstoUniformlyOn_of_compact_moving hK (hA.mono hsrc)
    intro σ hσ z hz x hx ht
    have hval := Metric.tendsto_uniform_moving hv continuousOn_id hσ.tendsto_atTop hz hx ht
    have hjet := Metric.tendsto_uniform_moving hD continuousOn_const hσ.tendsto_atTop hz hx ht
    have hAz := (hA.continuousAt (e.open_source.mem_nhds (hsrc hx))).tendsto.comp hval
    have hcomp := (continuous_bilinear_pullback (n := n)).continuousAt.tendsto
      (x := (A x,ContinuousLinearMap.id ℝ E))
    have hlim := hcomp.comp (hAz.prodMk_nhds hjet)
    have heq : (A x).bilinearComp (ContinuousLinearMap.id ℝ E) (ContinuousLinearMap.id ℝ E) =
        A x := by ext; rfl
    rw [← heq]
    exact hlim
  filter_upwards [hsm,Metric.tendstoUniformlyOn_iff.mp H ε hε] with i hi hi'
  intro z hz
  have hφ := (C.harmonic j i).chart.smooth.contMDiffAt (isOpen_ball.mem_nhds
    (ball_subset_ball ((C.middle_lt j).le.trans (C.outer_le j)) (hm hz)))
  have hF := (hi z hz).1.comp _ hφ
  have hp := (C.smooth_inverse j).contMDiffAt (e.open_target.mem_nhds (hi z hz).2)
  have hT : ContDiffAt ℝ ∞ (T i) z := contMDiffAt_iff_contDiffAt.mp (hp.comp z hF)
  have he := (C.smooth j).contMDiffAt (e.open_source.mem_nhds (e.map_target (hi z hz).2))
  have hrep : e ∘ T i =ᶠ[𝓝 z] P i ∘ C.chart j i := by
    filter_upwards [hF.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds (hi z hz).2)]
      with w hw using e.right_inv hw
  have hcoeff : (A (T i z)).bilinearComp (fderiv ℝ (T i) z) (fderiv ℝ (T i) z) =
      pullbackMetricCoefficients q (P i ∘ C.chart j i) z := by
    ext v w
    exact pullbackMetricCoefficients_fderiv_of_eventuallyEq q (hT.differentiableAt (by simp))
      (he.mdifferentiableAt (by simp)) hrep v w
  rw [← hcoeff]
  simpa only [dist_eq_norm,norm_sub_rev] using hi' z hz

/-- Both metric forms are evaluated in the very same original harmonic parameterization. -/
theorem RegularChartFamily.IsLocalComparison.eventually_chart_strain [Finite J]
    (h : C.IsLocalComparison P O) (q : SmoothRiemannianMetric (𝓡 n) N)
    (hmetric : ∀ j, ∀ ε > 0, ∀ᶠ i in atTop, ∀ z ∈ closedBall 0 (C.middle j), ∀ v w : E,
      |pullbackMetricCoefficients q (C.model j) z v w -
        pullbackMetricCoefficients (g i) (C.chart j i) z v w| ≤ ε * ‖v‖ * ‖w‖)
    (hL : IsCompact L) (hLO : L ⊆ O) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ j, ∀ z ∈ C.compactWindow L j, ∀ v w : E,
      |pullbackMetricCoefficients q (P i ∘ C.chart j i) z v w -
        pullbackMetricCoefficients (g i) (C.chart j i) z v w| ≤ ε * ‖v‖ * ‖w‖ := by
  apply eventually_all.mpr
  intro j
  filter_upwards [h.eventually_parameter_metric q j (C.isCompact_compactWindow hL j)
    (C.compactWindow_subset j) (fun _ hx => hLO hx.2) (half_pos hε),
    hmetric j _ (half_pos hε)] with i hi hi'
  intro z hz v w
  let B := pullbackMetricCoefficients q (P i ∘ C.chart j i) z -
    pullbackMetricCoefficients q (C.model j) z
  have h₁ : ‖B v w‖ ≤ ε/2 * ‖v‖ * ‖w‖ := calc
    _ ≤ ‖B v‖ * ‖w‖ := (B v).le_opNorm w
    _ ≤ ‖B‖ * ‖v‖ * ‖w‖ := by gcongr; exact B.le_opNorm v
    _ ≤ _ := by gcongr; exact (hi z hz).le
  have h₂ := hi' z (ball_subset_closedBall (C.compactWindow_subset j hz)) v w
  exact (abs_sub_le ..).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end DifferentialGeometry.HarmonicRadius

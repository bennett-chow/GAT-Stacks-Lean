/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.ShellPullback.Bilinear
import RicciFlow.CheegerNaber2015.FourManifold.ShellPullback.Parameters
import RicciFlow.CheegerNaber2015.FourManifold.ShellJets.MetricForms

/-! Convergence of the metric and its derivative in every fixed smooth model parameterization. -/
noncomputable section
open Set Metric Manifold Filter Function
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Curvature Tensor0SBundle
variable {n : ℕ}
local notation "E" => Coordinates n

private theorem pullback_coefficient_germ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold (𝓡 n) ∞ N]
    (g : SmoothRiemannianMetric (𝓡 n) N) {f : V → E} {a : E → N} {θ : V → N} {x : V}
    {S : Set E} (hS : IsOpen S) (ha : ContMDiffOn (𝓡 n) (𝓡 n) ∞ a S)
    (hf : ContDiffAt ℝ ∞ f x) (hx : f x ∈ S) (he : a ∘ f =ᶠ[𝓝 x] θ) :
    (fun y => (pullbackMetricCoefficients g a (f y)).bilinearComp (fderiv ℝ f y) (fderiv ℝ f y))
      =ᶠ[𝓝 x] pullbackMetricCoefficients g θ := by
  have hsm := (hf.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)
  filter_upwards [hsm,hf.continuousAt.preimage_mem_nhds (hS.mem_nhds hx),he.eventuallyEq_nhds]
    with y hfy hy hey
  ext v w
  exact pullbackMetricCoefficients_fderiv_of_eventuallyEq g (hfy.differentiableAt one_ne_zero)
    ((ha.contMDiffAt (hS.mem_nhds hy)).mdifferentiableAt (by simp)) hey v w

variable [NeZero (Module.finrank ℝ (Coordinates n))] {J : Type*} {M : ℕ → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Coordinates n) (M i)]
  [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]
  {Y : Type*} [MetricSpace Y] {U : TopologicalSpace.Opens Y} [ChartedSpace (Coordinates n) U]
  [IsManifold (𝓡 n) ∞ U] {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)}
  {q : SmoothRiemannianMetric (𝓡 n) U} {C : RegularChartFamily J U M g}
  {p : ∀ i, M i} {F : ∀ i, M i → Y} {K : Set U} {O L : Set U} {P : ∀ i, M i → U}

/-- In any fixed smooth Euclidean parameterization of the limit, the metric pulled back by
the actual common smooth embeddings converges in C¹ on every parameter compact over K. -/
theorem IsRegularChartCover.uniform_C1_fixed_parameter
    (H : IsRegularChartCover q C p F ((Subtype.val : U → Y) '' K))
    (H₂ : C.IsSecondLocalComparison P O) (ho : IsOpen O) (hKL : K ⊆ interior L) (hLO : L ⊆ O)
    {R : ℝ} (hRic : ∀ i y, Real.sqrt (normSq0S (g i) y 2 (metricRicciAt (g i) y)) ≤ R)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) (e : ∀ i, PartialDiffeomorph (𝓡 n) (𝓡 n) U (M (σ i)) ∞)
    (hwin : ∀ i, (e i).target = C.sourceWindow L (σ i))
    (hP : ∀ i, ((e i).symm : M (σ i) → U) = P (σ i))
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {θ : V → U} {S B : Set V}
    (hS : IsOpen S) (hθ : ContMDiffOn 𝓘(ℝ, V) (𝓡 n) ∞ θ S) (hB : IsCompact B)
    (hBS : B ⊆ S) (hBK : MapsTo θ B K) :
    let A i := pullbackMetricCoefficients (g (σ i)) (e i ∘ θ)
    let A₀ := pullbackMetricCoefficients q θ
    TendstoUniformlyOn A A₀ atTop B ∧
      TendstoUniformlyOn (fun i => fderiv ℝ (A i)) (fderiv ℝ A₀) atTop B := by
  intro A A₀
  have hA := contDiffOn_pullback_metric_coefficients q hS hθ
  have hmove (τ : ℕ → ℕ) (hτ : StrictMono τ) (x : ℕ → V) (hx : ∀ i, x i ∈ B)
      (z : V) (hz : z ∈ B) (hconv : Tendsto x atTop (𝓝 z)) :
      Tendsto (fun i => A (τ i) (x i)) atTop (𝓝 (A₀ z)) ∧
      Tendsto (fun i => fderiv ℝ (A (τ i)) (x i)) atTop (𝓝 (fderiv ℝ A₀ z)) := by
    obtain ⟨j,w,hw,hwz⟩ := H.cover (mem_image_of_mem _ (hBK hz))
    have hwL : w ∈ C.openWindow L j := 
      ⟨hw,by change C.model j w ∈ interior L; rw [hwz]; exact hKL (hBK hz)⟩
    let ρ := σ ∘ τ
    let W i := (C.chart j (ρ i)).symm ∘ e (τ i) ∘ θ
    let b := (C.model j).symm ∘ θ
    obtain ⟨L',hL',hm,hw',hW,hbw,hb,hbθ,hWw,hsW,hD,hDD⟩ :=
      H₂.inverse_parameter_jets ho hLO j hwL (hσ.comp hτ).tendsto_atTop
        (fun i => e (τ i)) (fun i => hwin (τ i)) (fun i => hP (τ i)) hconv
        (hθ.contMDiffAt (hS.mem_nhds (hBS hz)))
        (.of_forall fun i => hθ.contMDiffAt (hS.mem_nhds (hBS (hx i)))) hwz
    change b z = w at hbw
    let G i := pullbackMetricCoefficients (g (ρ i)) (C.chart j (ρ i))
    let Q := pullbackMetricCoefficients q (C.model j)
    have hnr := hm.trans (ball_subset_ball ((C.middle_lt j).le.trans (C.outer_le j)))
    have hns : L' ⊆ (C.model j).source :=
      C.source_eq j ▸ hm.trans (ball_subset_ball (C.middle_lt j).le)
    have hGb i := contDiffOn_pullback_metric_coefficients (g (ρ i)) isOpen_ball
      (C.harmonic j (ρ i)).chart.smooth
    have hQ := contDiffOn_pullback_metric_coefficients q (C.model j).open_source (C.smooth j)
    have hQr := hQ.contDiffAt ((C.model j).open_source.mem_nhds (hns hw'))
    have hpair := H.metric_forms_C1 j (fun i _ => hRic i _) hL' hm
    have hG := tendsto_uniform_at_eventual_moving hpair.1 (hσ.comp hτ).tendsto_atTop hW
      hQr.continuousAt hWw
    have hDG := tendsto_uniform_at_eventual_moving hpair.2 (hσ.comp hτ).tendsto_atTop hW
      ((hQr.fderiv_right (m := 1) (by simp)).continuousAt) hWw
    have he := tendsto_bilinear_pullback_jet (A := G) (B := Q) (f := W) (b := b)
      (hsW.mono fun _ h => h.1) hb (hW.mono fun i hi =>
        ((hGb i).contDiffAt (isOpen_ball.mem_nhds (hnr hi))).differentiableAt (by simp))
      (by rw [hbw]; exact hQr.differentiableAt (by simp)) (by rw [hbw]; exact hG)
      (by rw [hbw]; exact hDG) hD hDD
    have hqg := pullback_coefficient_germ q (C.model j).open_source (C.smooth j) hb
      (by change b z ∈ (C.model j).source; rw [hbw]; exact hns hw') hbθ
    have hgg := (hW.and hsW).mono fun i hi => pullback_coefficient_germ (g (ρ i)) isOpen_ball
      (C.harmonic j (ρ i)).chart.smooth hi.2.1 (hnr hi.1) hi.2.2
    constructor
    · change Tendsto _ atTop (𝓝 (pullbackMetricCoefficients q θ z))
      rw [← hqg.eq_of_nhds]
      exact he.1.congr' (hgg.mono fun i h => h.eq_of_nhds)
    · change Tendsto _ atTop (𝓝 (fderiv ℝ (pullbackMetricCoefficients q θ) z))
      rw [← hqg.fderiv_eq]
      exact he.2.congr' (hgg.mono fun i h => h.fderiv_eq)
  exact ⟨Metric.tendstoUniformlyOn_of_compact_moving hB (hA.continuousOn.mono hBS)
      (fun τ ht x hx z hz ht' => (hmove τ ht x hx z hz ht').1),
    Metric.tendstoUniformlyOn_of_compact_moving hB ((hA.fderiv_of_isOpen hS (m := 1)
      (by simp)).continuousOn.mono hBS) (fun τ ht x hx z hz ht' => (hmove τ ht x hx z hz ht').2)⟩

end DifferentialGeometry.HarmonicRadius

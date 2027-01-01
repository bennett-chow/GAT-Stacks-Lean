/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RicciFlowHeatTranslationDerivativeProof
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity

/-! # Continuity of the translated pairing and of its derivative formula

Bamler III, arXiv:2009.03243v2, proof of Theorem 15.60, TeX lines 5487–5496 (the
fundamental-theorem-of-calculus step for `Q(σ) = ∫ e P_{σ, σ + τ} f dg_{σ + τ}`). This file
proves the two remaining generic children of `RicciFlowHeatTranslationDerivativeChildren.lean`:

* `heatTranslationPairStartContinuity`: `Q` is right-continuous at the initial time `σ = a`;
* `heatTranslationPairDerivContinuity`: `σ ↦ ∫ e W_σ(σ + τ) dg + ∫ e V u_σ(σ + τ) dg` is
  continuous on every `[s, s'] ⊆ [a, T - τ)`.

Route. On a closed window `[c, d]` with an intermediate time `r` (`d < r < c + τ`) the
reproduction law gives `P_{σ, σ + τ} φ(x) = ∫ K(x, σ + τ; y, r) P_{σ, r} φ(y) dg_r(y)`. The
fixed-end flows `σ ↦ P_{σ, r} φ_σ(y)` are continuous up to `σ = a` by weak continuity of the
conjugate kernel measures (`continuousOn_conjugate_moving_integral`), the kernel is continuous
in its later time, and dominated convergence on the compact `M` gives continuity in `σ` at
fixed `x`. The Laplacian term is `∂_t P_{σ, t} f = ∫ ∂_t K(x, t; y, r) P_{σ, r} f(y) dg_r(y)`
(differentiation under the integral, `∂_t K` jointly continuous on `M × M`). The outer
integrals are moved to the fixed measure `dg_r` with the smooth density `ρ`, and the volume
rate is absorbed as `V ρ = ∂_t ρ`; a second dominated convergence finishes.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology
universe u uE

namespace RicciFlow.Bamler.Structure.HeatTranslationPairContinuityProof

section Generic

/-- A function continuous on a compact band `[lo, hi] × X` is bounded there. -/
theorem bound_of_continuousOn {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {φ : ℝ × X → ℝ} {lo hi : ℝ} (hφ : ContinuousOn φ (Icc lo hi ×ˢ univ)) :
    ∃ C, 0 ≤ C ∧ ∀ t ∈ Icc lo hi, ∀ x, |φ (t, x)| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hφ
  refine ⟨max C 0, le_max_right _ _, fun t ht x => ?_⟩
  have h := hC (t, x) ⟨ht, mem_univ x⟩
  rw [Real.norm_eq_abs] at h
  exact h.trans (le_max_left _ _)

/-- The slices of a function jointly continuous on `J × X` are continuous. -/
theorem slice_cont {X : Type*} [TopologicalSpace X] {φ : ℝ → X → ℝ} {J : Set ℝ}
    (hφ : ContinuousOn (Function.uncurry φ) (J ×ˢ univ)) {σ : ℝ} (hσ : σ ∈ J) :
    Continuous (φ σ) :=
  hφ.comp_continuous (continuous_const.prodMk continuous_id) fun y => ⟨hσ, mem_univ y⟩

/-- Dominated continuity of a parametric integral against a finite measure. -/
theorem dom_cont {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {G : ℝ → X → ℝ} {J : Set ℝ} {σ₀ C : ℝ}
    (hc : ∀ σ ∈ J, Continuous (G σ)) (hb : ∀ σ ∈ J, ∀ y, |G σ y| ≤ C)
    (hp : ∀ y, ContinuousWithinAt (fun σ => G σ y) J σ₀) :
    ContinuousWithinAt (fun σ => ∫ y, G σ y ∂μ) J σ₀ := by
  refine continuousWithinAt_of_dominated (bound := fun _ => C) ?_ ?_ (integrable_const C)
    (Eventually.of_forall hp)
  · filter_upwards [self_mem_nhdsWithin] with σ hσ
    exact (hc σ hσ).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with σ hσ
    refine Eventually.of_forall fun y => ?_
    rw [Real.norm_eq_abs]
    exact hb σ hσ y

/-- Dominated continuity of `σ ↦ ∫ w(σ + τ) F_σ dμ` for a weight `w` jointly continuous on an
open time set containing the translated window. -/
theorem outer_cont {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {w : ℝ → X → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hw : ContinuousOn (Function.uncurry w) (U ×ˢ univ)) {F : ℝ → X → ℝ}
    {c d τ C σ₀ : ℝ} (hcd : Icc (c + τ) (d + τ) ⊆ U) (hFc : ∀ σ ∈ Icc c d, Continuous (F σ))
    (hFb : ∀ σ ∈ Icc c d, ∀ x, |F σ x| ≤ C)
    (hFp : ∀ x, ContinuousWithinAt (fun σ => F σ x) (Icc c d) σ₀) (hσ₀ : σ₀ ∈ Icc c d) :
    ContinuousWithinAt (fun σ => ∫ x, w (σ + τ) x * F σ x ∂μ) (Icc c d) σ₀ := by
  obtain ⟨Cw, hCw0, hCw⟩ := bound_of_continuousOn (hw.mono (prod_mono_left hcd))
  have hmem : ∀ σ ∈ Icc c d, σ + τ ∈ Icc (c + τ) (d + τ) :=
    fun σ hσ => ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  refine dom_cont (G := fun σ x => w (σ + τ) x * F σ x) (C := Cw * C)
    (fun σ hσ => ?_) (fun σ hσ x => ?_) (fun x => ?_)
  · exact (slice_cont hw (hcd (hmem σ hσ))).mul (hFc σ hσ)
  · show |_ * _| ≤ _
    rw [abs_mul]
    exact mul_le_mul (hCw (σ + τ) (hmem σ hσ) x) (hFb σ hσ x) (abs_nonneg _) hCw0
  · have hc : ContinuousAt (Function.uncurry w) (σ₀ + τ, x) :=
      hw.continuousAt ((hU.prod isOpen_univ).mem_nhds ⟨hcd (hmem σ₀ hσ₀), mem_univ x⟩)
    exact (hc.comp (f := fun σ => (σ + τ, x)) (by fun_prop)).continuousWithinAt.mul (hFp x)

/-- With the earlier time `r` frozen, a smooth kernel is a smooth family on `M × M`. -/
theorem kd_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*}
    [TopologicalSpace M] [ChartedSpace E M] {K : KernelFunction M} {a T r : ℝ}
    (hK : KernelSmoothOn (I := 𝓘(ℝ, E)) K a T) (har : a ≤ r) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, E))) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry fun (t : ℝ) (p : M × M) => K p.1 t p.2 r) (Ioo r T ×ˢ univ) :=
  hK.contMDiffOn.comp (f := fun q : ℝ × (M × M) => ((q.1, q.2.1), (r, q.2.2)))
    ((contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)).prodMk
      ((contMDiff_const (c := r)).prodMk (contMDiff_snd.comp contMDiff_snd))).contMDiffOn
    (fun _ hq => ⟨har, hq.1.1, hq.1.2.le⟩)

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N]

/-- The time derivative of a jointly smooth family on any manifold is jointly continuous. -/
theorem td_cont' {Φ : ℝ → N → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hΦ : ContMDiffOn (𝓘(ℝ, ℝ).prod I') 𝓘(ℝ, ℝ) ∞ (Function.uncurry Φ) (U ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × N => deriv (fun t => Φ t p.2) p.1) (U ×ˢ univ) := by
  intro p hp
  have hat : ContMDiffAt (𝓘(ℝ, ℝ).prod I') 𝓘(ℝ, ℝ) 1 (Function.uncurry Φ) p :=
    (hΦ.contMDiffAt ((hU.prod isOpen_univ).mem_nhds hp)).of_le (by simp)
  exact (timeDeriv_smoothAt hat (m := 0) (by simp)).continuousAt.continuousWithinAt

omit [IsManifold I' ∞ N] in
/-- A jointly smooth family on any manifold is differentiable in time. -/
theorem td_hasDerivAt' {Φ : ℝ → N → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hΦ : ContMDiffOn (𝓘(ℝ, ℝ).prod I') 𝓘(ℝ, ℝ) ∞ (Function.uncurry Φ) (U ×ˢ univ))
    {t : ℝ} (ht : t ∈ U) (x : N) :
    HasDerivAt (fun s => Φ s x) (deriv (fun s => Φ s x) t) t := by
  have hat : ContMDiffAt (𝓘(ℝ, ℝ).prod I') 𝓘(ℝ, ℝ) 1 (Function.uncurry Φ) (t, x) :=
    (hΦ.contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)).of_le (by simp)
  have hline : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (fun s => Φ s x) t :=
    hat.comp t (contMDiffAt_id.prodMk contMDiffAt_const)
  exact ((contMDiffAt_iff_contDiffAt.mp hline).differentiableAt (by simp)).hasDerivAt

end Generic

attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [CompactSpace M] {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {K : KernelFunction M}
  {a T c d r τ : ℝ}

/-- The reproduction law through the intermediate time `r`. -/
theorem rep (hK : IsEvolvingHeatKernel g a T K) {σ t : ℝ} (haσ : a ≤ σ) (hσr : σ < r)
    (hrt : r < t) (htT : t ≤ T) {φ : M → ℝ} (hφ : Continuous φ) (x : M) :
    kernelEvolution g K σ φ t x =
      ∫ y, K x t y r * kernelEvolution g K σ φ r y ∂sliceVolume g r := by
  rw [HeatTranslationDerivativeProof.compose hK haσ hσr hrt.le htT φ hφ x,
    HeatTranslationDerivativeProof.ke_unfold hrt.ne']

/-- **Fixed-end flows of moving data are continuous up to the initial time.** -/
theorem data_cont (hK : IsEvolvingHeatKernel g a T K) (hg : MetricFamilyLocallySmoothOn g a T)
    (hac : a ≤ c) (hdr : d < r) (hrT : r ≤ T) {φ : ℝ → M → ℝ}
    (hφ : ContinuousOn (Function.uncurry φ) (Icc c d ×ˢ univ)) {σ₀ : ℝ}
    (hσ₀ : σ₀ ∈ Icc c d) (y : M) :
    ContinuousWithinAt (fun σ => kernelEvolution g K σ (φ σ) r y) (Icc c d) σ₀ := by
  have har : a < r := by linarith [hσ₀.1, hσ₀.2]
  have hJ : Icc c d ⊆ Icc a r := fun σ hσ => ⟨hac.trans hσ.1, by linarith [hσ.2]⟩
  refine (hK.continuousOn_conjugate_moving_integral hg har hrT y hJ φ hφ σ₀ hσ₀).congr
    (fun σ hσ => ?_) ?_
  · exact hK.kernelEvolution_eq_integral (hac.trans hσ.1) (by linarith [hσ.2]) hrT y (φ σ)
  · exact hK.kernelEvolution_eq_integral (hac.trans hσ₀.1) (by linarith [hσ₀.2]) hrT y (φ σ₀)

/-- **The diagonal flow `σ ↦ P_{σ, σ + τ} φ_σ(x)` is continuous on the window.** -/
theorem slot_cont (hK : IsEvolvingHeatKernel g a T K) (hg : MetricFamilyLocallySmoothOn g a T)
    (hac : a ≤ c) (hdr : d < r) (hrc : r < c + τ) (hdT : d + τ < T) {φ : ℝ → M → ℝ}
    (hφ : ContinuousOn (Function.uncurry φ) (Icc c d ×ˢ univ)) {Cφ : ℝ}
    (hφb : ∀ σ ∈ Icc c d, ∀ y, |φ σ y| ≤ Cφ) {σ₀ : ℝ} (hσ₀ : σ₀ ∈ Icc c d) (x : M) :
    ContinuousWithinAt (fun σ => kernelEvolution g K σ (φ σ) (σ + τ) x) (Icc c d) σ₀ := by
  have : BorelSpace M := borelSpace_borelOf M
  have : IsFiniteMeasure (sliceVolume g r) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g r)
  have har : a ≤ r := by linarith [hσ₀.1, hσ₀.2]
  have hrT : r < T := by linarith [hσ₀.1, hσ₀.2]
  have hKc : ContinuousOn (fun p : ℝ × M => K x p.1 p.2 r) (Icc (c + τ) (d + τ) ×ˢ univ) :=
    hK.smooth.continuousOn.comp (f := fun p : ℝ × M => ((p.1, x), (r, p.2)))
      (Continuous.continuousOn (by fun_prop))
      (fun p hp => ⟨har, by linarith [hp.1.1], by linarith [hp.1.2]⟩)
  obtain ⟨CK, hCK0, hCK⟩ := bound_of_continuousOn hKc
  refine (dom_cont (μ := sliceVolume g r)
    (G := fun σ y => K x (σ + τ) y r * kernelEvolution g K σ (φ σ) r y)
    (C := CK * Cφ) (fun σ hσ => ?_) (fun σ hσ y => ?_) (fun y => ?_)).congr
    (fun σ hσ => ?_) ?_
  · exact (hK.smooth.continuous_earlier har (by linarith [hσ.1]) (by linarith [hσ.2]) x).mul
      (HeatTranslationDerivativeProof.ke_continuous hK (hac.trans hσ.1) (by linarith [hσ.2])
        (by linarith [hσ.2]) hrT.le (slice_cont hφ hσ))
  · show |_ * _| ≤ _
    rw [abs_mul]
    exact mul_le_mul (hCK (σ + τ) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ y)
      (HeatTranslationDerivativeProof.ke_abs_le hK (hac.trans hσ.1) (by linarith [hσ.2])
        hrT.le (slice_cont hφ hσ) (hφb σ hσ) y) (abs_nonneg _) hCK0
  · have hc : ContinuousAt (fun p : ℝ × M => K p.2 p.1 y r) (σ₀ + τ, x) :=
      (hK.smooth.contMDiffOn_fixed_earlier_pole har y).continuousOn.continuousAt
        (prod_mem_nhds (Ioc_mem_nhds (by linarith [hσ₀.1]) (by linarith [hσ₀.2])) univ_mem)
    exact (hc.comp (f := fun σ => (σ + τ, x)) (by fun_prop)).continuousWithinAt.mul
      (data_cont hK hg hac hdr hrT.le hφ hσ₀ y)
  · exact rep hK (hac.trans hσ.1) (by linarith [hσ.2]) (by linarith [hσ.1])
      (by linarith [hσ.2]) (slice_cont hφ hσ) x
  · exact rep hK (hac.trans hσ₀.1) (by linarith [hσ₀.2]) (by linarith [hσ₀.1])
      (by linarith [hσ₀.2]) (slice_cont hφ hσ₀) x

/-- **The Laplacian of the flow as a kernel-derivative integral.** For `σ < r < lo < t < hi < T`,
`Δ_t P_{σ, t} f(x) = ∫ ∂_t K(x, t; y, r) P_{σ, r} f(y) dg_r(y)`. -/
theorem lap_rep (hK : IsEvolvingHeatKernel g a T K) {f : M → ℝ} (hfc : Continuous f)
    {σ t lo hi Cf CD : ℝ} (haσ : a ≤ σ) (hσr : σ < r) (hrlo : r < lo) (hlo : lo < t)
    (hhi : t < hi) (hiT : hi < T) (hCf : ∀ y, |kernelEvolution g K σ f r y| ≤ Cf)
    (hCD : ∀ s ∈ Icc lo hi, ∀ p : M × M, |deriv (fun t => K p.1 t p.2 r) s| ≤ CD) (x : M) :
    sliceLaplacian g t (kernelEvolution g K σ f t) x =
      ∫ y, deriv (fun s => K x s y r) t * kernelEvolution g K σ f r y ∂sliceVolume g r := by
  have : BorelSpace M := borelSpace_borelOf M
  have : IsFiniteMeasure (sliceVolume g r) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g r)
  have har : a ≤ r := haσ.trans hσr.le
  have hrt : r < t := hrlo.trans hlo
  have htT : t < T := hhi.trans hiT
  have hsm := kd_smooth hK.smooth har
  have hD := td_cont' isOpen_Ioo hsm
  have hh : Continuous (kernelEvolution g K σ f r) :=
    HeatTranslationDerivativeProof.ke_continuous hK haσ (by linarith) hσr.le (by linarith) hfc
  have hCD0 : 0 ≤ CD := (abs_nonneg _).trans (hCD t ⟨hlo.le, hhi.le⟩ (x, x))
  have hmeas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable
      (fun y => K x s y r * kernelEvolution g K σ f r y) (sliceVolume g r) := by
    filter_upwards [Ioo_mem_nhds hrt htT] with s hs
    exact ((hK.smooth.continuous_earlier har hs.1 hs.2.le x).mul hh).aestronglyMeasurable
  have hint0 : Integrable (fun y => K x t y r * kernelEvolution g K σ f r y) (sliceVolume g r) :=
    hK.integrableEarlier r t har hrt htT.le x _ hh
  have hDy : Continuous fun y => deriv (fun s => K x s y r) t := by
    have h1 := hD.comp_continuous (show Continuous fun y : M => (t, (x, y)) by fun_prop)
      fun y => ⟨⟨hrt, htT⟩, mem_univ _⟩
    simp only [Function.comp_def] at h1
    exact h1
  have hmeas' : AEStronglyMeasurable
      (fun y => deriv (fun s => K x s y r) t * kernelEvolution g K σ f r y) (sliceVolume g r) :=
    (hDy.mul hh).aestronglyMeasurable
  have hbd : ∀ᵐ y ∂sliceVolume g r, ∀ s ∈ Icc lo hi,
      ‖deriv (fun s => K x s y r) s * kernelEvolution g K σ f r y‖ ≤ CD * Cf := by
    refine Eventually.of_forall fun y s hs => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hCD s hs (x, y)) (hCf y) (abs_nonneg _) hCD0
  have hdif : ∀ᵐ y ∂sliceVolume g r, ∀ s ∈ Icc lo hi,
      HasDerivAt (fun s => K x s y r * kernelEvolution g K σ f r y)
        (deriv (fun s => K x s y r) s * kernelEvolution g K σ f r y) s :=
    Eventually.of_forall fun y s hs =>
      (td_hasDerivAt' isOpen_Ioo hsm ⟨hrlo.trans_le hs.1, hs.2.trans_lt hiT⟩ (x, y)).mul_const _
  have hint := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := sliceVolume g r)
    (F := fun s y => K x s y r * kernelEvolution g K σ f r y)
    (F' := fun s y => deriv (fun s => K x s y r) s * kernelEvolution g K σ f r y)
    (bound := fun _ => CD * Cf) (Icc_mem_nhds hlo hhi) hmeas hint0 hmeas' hbd
    (integrable_const (CD * Cf)) hdif).2
  have hheat : HasDerivAt (fun s => kernelEvolution g K σ f s x)
      (sliceLaplacian g t (kernelEvolution g K σ f t) x) t :=
    (hK.solvesContinuousData σ ⟨haσ, by linarith⟩ f hfc).equation t
      ⟨by linarith, htT⟩ x
  have heq : (fun s => kernelEvolution g K σ f s x) =ᶠ[𝓝 t]
      fun s => ∫ y, K x s y r * kernelEvolution g K σ f r y ∂sliceVolume g r := by
    filter_upwards [Ioo_mem_nhds hrt htT] with s hs
    exact rep hK haσ hσr hs.1 hs.2.le hfc x
  exact hheat.unique (hint.congr_of_eventuallyEq heq)

/-- **The window theorem.** On a closed window `[c, d]` with an intermediate time `r`
(`d < r < c + τ`, `d + τ < T`), `Q` and the derivative formula are continuous within the
window at each of its points, including the initial time `c = a`. -/
theorem window (hK : IsEvolvingHeatKernel g a T K)
    (hg : MetricFamilyLocallySmoothOn g a T) {e f : M → ℝ} (he : Continuous e)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) (hτ : 0 < τ) (hac : a ≤ c) (hdr : d < r)
    (hrc : r < c + τ) (hdT : d + τ < T) {σ₀ : ℝ} (hσ₀ : σ₀ ∈ Icc c d) :
    ContinuousWithinAt (rfhtdPair g K e f τ) (Icc c d) σ₀ ∧
    ContinuousWithinAt
      (fun σ => rfhtdLaplacianPair g K e f τ σ + rfhtdVolumePair g K a T e f τ σ)
      (Icc c d) σ₀ := by
  have : BorelSpace M := borelSpace_borelOf M
  have hfc : Continuous f := hf.continuous
  have : IsFiniteMeasure (sliceVolume g r) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g r)
  have har : a < r := by linarith [hσ₀.1, hσ₀.2]
  have hrT : r < T := by linarith [hσ₀.1, hσ₀.2]
  have hwin : Icc (c + τ) (d + τ) ⊆ Ioo a T :=
    fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hw : ∀ σ ∈ Icc c d, σ + τ ∈ Ioo a T :=
    fun σ hσ => hwin ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hJ : Icc c d ⊆ Icc a r := fun σ hσ => ⟨hac.trans hσ.1, by linarith [hσ.2]⟩
  -- the density of `g_t` against the fixed `g_r`, and its time derivative
  have hgram : ∀ (α : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (g p.1) α p.2 i j)
        (Ioo a T ×ˢ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) α).baseSet) :=
    fun α i j => (chartGramMatrix_joint_contMDiffOn g (Icc a T) hg.contMDiffOn α i j).mono
      fun p hp => ⟨⟨hp.1.1.le, hp.1.2.le⟩, hp.2⟩
  have hρ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry fun t x => riemannianVolumeDensity (g r) (g t) x) (Ioo a T ×ˢ univ) :=
    riemannianVolumeDensity_family_contMDiffOn (g r) g isOpen_Ioo hgram
  have hρ' := HeatTranslationDerivativeProof.td_cont isOpen_Ioo hρ
  have hchg : ∀ (t : ℝ) (F : M → ℝ), ∫ x, F x ∂sliceVolume g t =
      ∫ x, riemannianVolumeDensity (g r) (g t) x * F x ∂sliceVolume g r := fun t F => by
    simpa only [sliceVolume, smul_eq_mul] using
      integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul (I := 𝓘(ℝ, E))
        (g r) (g t) F
  -- bounds
  obtain ⟨Ce, hCe0, hCe⟩ := HeatTranslationDerivativeProof.abs_bound he
  obtain ⟨Cf, hCf0, hCf⟩ := HeatTranslationDerivativeProof.abs_bound hfc
  obtain ⟨CB, hCB0, hCB⟩ := HeatTranslationDerivativeProof.lap_bound hg hf (c := a) (d := r)
    le_rfl har hrT.le
  have hfφ : ContinuousOn (Function.uncurry fun (_ : ℝ) => f) (Icc c d ×ˢ univ) :=
    (hfc.comp continuous_snd).continuousOn
  have hlφ : ContinuousOn (Function.uncurry fun σ => sliceLaplacian g σ f) (Icc c d ×ˢ univ) :=
    (HeatTranslationDerivativeProof.lap_continuousOn hg hf (c := a) (d := r) le_rfl har
      hrT.le).mono (prod_mono_left hJ)
  -- the flow `A`
  have hA : ∀ x, ContinuousWithinAt (fun σ => kernelEvolution g K σ f (σ + τ) x)
      (Icc c d) σ₀ :=
    slot_cont hK hg hac hdr hrc hdT hfφ (fun _ _ y => hCf y) hσ₀
  have hAs : ∀ σ ∈ Icc c d, Continuous (kernelEvolution g K σ f (σ + τ)) := fun σ hσ =>
    HeatTranslationDerivativeProof.ke_continuous hK (hac.trans hσ.1) (by linarith [hσ.2])
      (by linarith) (hw σ hσ).2.le hfc
  have hAb : ∀ σ ∈ Icc c d, ∀ x, |kernelEvolution g K σ f (σ + τ) x| ≤ Cf := fun σ hσ x =>
    HeatTranslationDerivativeProof.ke_abs_le hK (hac.trans hσ.1) (by linarith)
      (hw σ hσ).2.le hfc hCf x
  -- the flow `B` of the moving data `Δ_σ f`
  have hB : ∀ x, ContinuousWithinAt
      (fun σ => kernelEvolution g K σ (sliceLaplacian g σ f) (σ + τ) x) (Icc c d) σ₀ :=
    slot_cont hK hg hac hdr hrc hdT hlφ (fun σ hσ y => hCB σ (hJ hσ) y) hσ₀
  have hlc : ∀ σ ∈ Icc c d, Continuous (sliceLaplacian g σ f) := fun σ hσ =>
    HeatTranslationDerivativeProof.lap_continuous hg hf (hac.trans hσ.1) (by linarith [hσ.2])
  have hBs : ∀ σ ∈ Icc c d,
      Continuous (kernelEvolution g K σ (sliceLaplacian g σ f) (σ + τ)) := fun σ hσ =>
    HeatTranslationDerivativeProof.ke_continuous hK (hac.trans hσ.1) (by linarith [hσ.2])
      (by linarith) (hw σ hσ).2.le (hlc σ hσ)
  have hBb : ∀ σ ∈ Icc c d, ∀ x,
      |kernelEvolution g K σ (sliceLaplacian g σ f) (σ + τ) x| ≤ CB := fun σ hσ x =>
    HeatTranslationDerivativeProof.ke_abs_le hK (hac.trans hσ.1) (by linarith)
      (hw σ hσ).2.le (hlc σ hσ) (hCB σ (hJ hσ)) x
  -- the Laplacian `L` of the flow
  obtain ⟨lo, hrlo, hlo⟩ : ∃ lo, r < lo ∧ lo < c + τ :=
    ⟨(r + (c + τ)) / 2, by linarith, by linarith⟩
  obtain ⟨hi, hhi, hiT⟩ : ∃ hi, d + τ < hi ∧ hi < T :=
    ⟨(d + τ + T) / 2, by linarith, by linarith⟩
  have hD := td_cont' isOpen_Ioo (kd_smooth hK.smooth har.le)
  obtain ⟨CD, hCD0, hCD⟩ := bound_of_continuousOn (hD.mono (prod_mono_left
    (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩ : Icc lo hi ⊆ Ioo r T)))
  have hfr : ∀ σ ∈ Icc c d, ∀ y, |kernelEvolution g K σ f r y| ≤ Cf := fun σ hσ y =>
    HeatTranslationDerivativeProof.ke_abs_le hK (hac.trans hσ.1) (by linarith [hσ.2]) hrT.le
      hfc hCf y
  have hLrep : ∀ σ ∈ Icc c d, ∀ x,
      sliceLaplacian g (σ + τ) (kernelEvolution g K σ f (σ + τ)) x =
        ∫ y, deriv (fun s => K x s y r) (σ + τ) * kernelEvolution g K σ f r y
          ∂sliceVolume g r := fun σ hσ x =>
    lap_rep hK hfc (hac.trans hσ.1) (by linarith [hσ.2]) hrlo (by linarith [hσ.1])
      (by linarith [hσ.2]) hiT (hfr σ hσ) hCD x
  have hLb : ∀ σ ∈ Icc c d, ∀ x,
      |sliceLaplacian g (σ + τ) (kernelEvolution g K σ f (σ + τ)) x| ≤
        CD * Cf * (sliceVolume g r).real univ := by
    intro σ hσ x
    rw [hLrep σ hσ x, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le_const (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hCD (σ + τ) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ (x, y))
      (hfr σ hσ y) (abs_nonneg _) hCD0
  have hLs : ∀ σ ∈ Icc c d,
      Continuous fun x => sliceLaplacian g (σ + τ) (kernelEvolution g K σ f (σ + τ)) x := by
    intro σ hσ
    have hσa : a ≤ σ := hac.trans hσ.1
    have hσT : σ + τ < T := (hw σ hσ).2
    have hsol := hK.solvesContinuousData σ ⟨hσa, by linarith⟩ f hfc
    have h := (HeatTranslationDerivativeProof.td_cont (Φ := kernelEvolution g K σ f)
      isOpen_Ioo ((hK.smoothPositiveTimeData σ ⟨hσa, by linarith⟩ f hfc).mono
        (prod_mono_left Ioo_subset_Ioc_self))).comp_continuous
      (show Continuous fun x : M => (σ + τ, x) by fun_prop)
      fun x => ⟨⟨by linarith, hσT⟩, mem_univ x⟩
    simp only [Function.comp_def] at h
    refine h.congr fun x => ?_
    exact (hsol.equation (σ + τ) ⟨by linarith, hσT⟩ x).deriv
  have hL : ∀ x, ContinuousWithinAt
      (fun σ => sliceLaplacian g (σ + τ) (kernelEvolution g K σ f (σ + τ)) x) (Icc c d) σ₀ := by
    intro x
    refine (dom_cont (μ := sliceVolume g r)
      (G := fun σ y => deriv (fun s => K x s y r) (σ + τ) * kernelEvolution g K σ f r y)
      (C := CD * Cf) (fun σ hσ => ?_) (fun σ hσ y => ?_) (fun y => ?_)).congr
      (fun σ hσ => hLrep σ hσ x) (hLrep σ₀ hσ₀ x)
    · have h := hD.comp_continuous (show Continuous fun y : M => (σ + τ, (x, y)) by fun_prop)
        fun y => ⟨⟨by linarith [hσ.1], by linarith [hσ.2]⟩, mem_univ _⟩
      simp only [Function.comp_def] at h
      exact h.mul (HeatTranslationDerivativeProof.ke_continuous hK (hac.trans hσ.1)
        (by linarith [hσ.2]) (by linarith [hσ.2]) hrT.le hfc)
    · show |_ * _| ≤ _
      rw [abs_mul]
      exact mul_le_mul (hCD (σ + τ) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ (x, y))
        (hfr σ hσ y) (abs_nonneg _) hCD0
    · have hc : ContinuousAt (fun q : ℝ × (M × M) => deriv (fun t => K q.2.1 t q.2.2 r) q.1)
          (σ₀ + τ, (x, y)) :=
        hD.continuousAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
          ⟨⟨by linarith [hσ₀.1], by linarith [hσ₀.2]⟩, mem_univ _⟩)
      exact (hc.comp (f := fun σ => (σ + τ, (x, y))) (by fun_prop)).continuousWithinAt.mul
        (data_cont hK hg hac hdr hrT.le hfφ hσ₀ y)
  -- the three outer integrals against `dg_r`
  have hQ := outer_cont (μ := sliceVolume g r)
    (w := fun t x => riemannianVolumeDensity (g r) (g t) x) isOpen_Ioo hρ.continuousOn
    (F := fun σ x => e x * kernelEvolution g K σ f (σ + τ) x) (C := Ce * Cf) hwin
    (fun σ hσ => he.mul (hAs σ hσ))
    (fun σ hσ x => by
      show |_ * _| ≤ _
      rw [abs_mul]
      exact mul_le_mul (hCe x) (hAb σ hσ x) (abs_nonneg _) hCe0)
    (fun x => continuousWithinAt_const.mul (hA x)) hσ₀
  have hLp := outer_cont (μ := sliceVolume g r)
    (w := fun t x => riemannianVolumeDensity (g r) (g t) x) isOpen_Ioo hρ.continuousOn
    (F := fun σ x => e x * (sliceLaplacian g (σ + τ) (kernelEvolution g K σ f (σ + τ)) x -
      kernelEvolution g K σ (sliceLaplacian g σ f) (σ + τ) x))
    (C := Ce * (CD * Cf * (sliceVolume g r).real univ + CB)) hwin
    (fun σ hσ => he.mul ((hLs σ hσ).sub (hBs σ hσ)))
    (fun σ hσ x => by
      have h1 := abs_add_le (sliceLaplacian g (σ + τ) (kernelEvolution g K σ f (σ + τ)) x)
        (-kernelEvolution g K σ (sliceLaplacian g σ f) (σ + τ) x)
      rw [abs_neg, ← sub_eq_add_neg] at h1
      change |_ * _| ≤ _
      rw [abs_mul]
      exact mul_le_mul (hCe x) (h1.trans (add_le_add (hLb σ hσ x) (hBb σ hσ x)))
        (abs_nonneg _) hCe0)
    (fun x => continuousWithinAt_const.mul ((hL x).sub (hB x))) hσ₀
  have hVp := outer_cont (μ := sliceVolume g r)
    (w := fun t x => deriv (fun s => riemannianVolumeDensity (g r) (g s) x) t) isOpen_Ioo hρ'
    (F := fun σ x => e x * kernelEvolution g K σ f (σ + τ) x) (C := Ce * Cf) hwin
    (fun σ hσ => he.mul (hAs σ hσ))
    (fun σ hσ x => by
      show |_ * _| ≤ _
      rw [abs_mul]
      exact mul_le_mul (hCe x) (hAb σ hσ x) (abs_nonneg _) hCe0)
    (fun x => continuousWithinAt_const.mul (hA x)) hσ₀
  -- the volume rate is absorbed into the density: `ρ V = ∂_t ρ`
  have hVeq : ∀ σ ∈ Icc c d, rfhtdVolumePair g K a T e f τ σ =
      ∫ x, deriv (fun s => riemannianVolumeDensity (g r) (g s) x) (σ + τ) *
        (e x * kernelEvolution g K σ f (σ + τ) x) ∂sliceVolume g r := by
    intro σ hσ
    have hx : ∀ x, riemannianVolumeDensity (g r) (g (σ + τ)) x *
        (e x * (volumeRateWithin g a T (σ + τ) x * kernelEvolution g K σ f (σ + τ) x)) =
        deriv (fun s => riemannianVolumeDensity (g r) (g s) x) (σ + τ) *
          (e x * kernelEvolution g K σ f (σ + τ) x) := by
      intro x
      rw [(hasDerivAt_riemannianVolumeDensity_of_chartGram_contMDiffOn (g r) isOpen_Ioo
        hgram (hw σ hσ) x).deriv, volumeRateWithin_eq_half_traceTimeDerivMetric g (hw σ hσ) x]
      ring
    exact (hchg (σ + τ) fun x =>
      e x * (volumeRateWithin g a T (σ + τ) x * kernelEvolution g K σ f (σ + τ) x)).trans
        (integral_congr_ae (Eventually.of_forall hx))
  refine ⟨hQ.congr (fun σ _ => hchg (σ + τ) fun x => e x * kernelEvolution g K σ f (σ + τ) x)
    (hchg (σ₀ + τ) fun x => e x * kernelEvolution g K σ₀ f (σ₀ + τ) x),
    (hLp.add hVp).congr (fun σ hσ => ?_) ?_⟩
  · exact congrArg₂ (· + ·) (hchg (σ + τ) fun x => e x * rfhtdLaplacianDefect g K f σ (σ + τ) x)
      (hVeq σ hσ)
  · exact congrArg₂ (· + ·)
      (hchg (σ₀ + τ) fun x => e x * rfhtdLaplacianDefect g K f σ₀ (σ₀ + τ) x) (hVeq σ₀ hσ₀)

end RicciFlow.Bamler.Structure.HeatTranslationPairContinuityProof

open Set
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Child proved: right-continuity of `Q` at the initial time.** -/
theorem heatTranslationPairStartContinuity :
    HeatTranslationPairStartContinuityStatement.{u} E := by
  intro _ M _ _ _ _ _ g K a T hg hK e f τ he hf hτ haT
  obtain ⟨δ, hδ0, hδ1, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ τ / 4 ∧ δ ≤ (T - (a + τ)) / 2 :=
    ⟨min (τ / 4) ((T - (a + τ)) / 2), lt_min (by linarith) (by linarith), min_le_left _ _,
      min_le_right _ _⟩
  have h := (HeatTranslationPairContinuityProof.window hK hg he hf hτ (c := a) (d := a + δ)
    (r := a + τ / 2) le_rfl (by linarith) (by linarith) (by linarith) (σ₀ := a)
    ⟨le_rfl, by linarith⟩).1
  exact h.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE (by linarith))

/-- **Child proved: continuity of the derivative formula on `[s, s']`.** -/
theorem heatTranslationPairDerivContinuity :
    HeatTranslationPairDerivContinuityStatement.{u} E := by
  intro _ M _ _ _ _ _ g K a T hg hK e f τ he hf hτ s s' has hs'T σ₀ hσ₀
  obtain ⟨c, hc1, hc2, hc3, hc4⟩ : ∃ c, s ≤ c ∧ σ₀ - τ / 4 ≤ c ∧ c ≤ σ₀ ∧
      ∀ x, s ≤ x → σ₀ - τ / 4 ≤ x → c ≤ x :=
    ⟨max s (σ₀ - τ / 4), le_max_left _ _, le_max_right _ _, max_le hσ₀.1 (by linarith),
      fun x h1 h2 => max_le h1 h2⟩
  obtain ⟨d, hd1, hd2, hd3, hd4⟩ : ∃ d, d ≤ s' ∧ d ≤ σ₀ + τ / 4 ∧ σ₀ ≤ d ∧
      ∀ x, x ≤ s' → x ≤ σ₀ + τ / 4 → x ≤ d :=
    ⟨min s' (σ₀ + τ / 4), min_le_left _ _, min_le_right _ _, le_min hσ₀.2 (by linarith),
      fun x h1 h2 => le_min h1 h2⟩
  have h := (HeatTranslationPairContinuityProof.window hK hg he hf hτ (c := c) (d := d)
    (r := σ₀ + τ / 2) (by linarith) (by linarith) (by linarith) (by linarith)
    ⟨hc3, hd3⟩).2
  refine h.mono_of_mem_nhdsWithin (mem_of_superset (inter_mem_nhdsWithin (Icc s s')
    (Icc_mem_nhds (show σ₀ - τ / 4 < σ₀ by linarith) (show σ₀ < σ₀ + τ / 4 by linarith))) ?_)
  exact fun x hx => ⟨hc4 x hx.1.1 hx.2.1, hd4 x hx.1.2 hx.2.2⟩

end RicciFlow.Bamler.Structure

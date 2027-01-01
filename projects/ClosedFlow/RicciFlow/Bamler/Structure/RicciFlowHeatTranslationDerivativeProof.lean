/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RicciFlowHeatTranslationDerivativeChildren
import RicciFlow.Bamler.Structure.RicciFlowHeatTranslationDefectReductionProof
import RicciFlow.Analysis.Heat.Evolving.GradientComparison
import RicciFlow.Analysis.Heat.Evolving.KernelComposition
import RicciFlow.Analysis.Heat.Evolving.KernelOrder
import RicciFlow.Analysis.Heat.Evolving.KernelSmoothConsumer
import RicciFlow.Analysis.Heat.Evolving.KernelUniqueness
import RicciFlow.Geometry.Operator.Laplacian.FamilyFiniteRegularity
import DifferentialGeometry.Geometry.Metric.Family.JointSmoothness

/-! # The integrated translation derivative over its three generic children

Bamler III, arXiv:2009.03243v2, proof of Theorem 15.60, TeX lines 5487–5496. The frozen child
`HeatTranslationDerivativeStatement` is the fundamental theorem of calculus
(`intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le`) for `Q = rfhtdPair g K e f τ` on
`[s, s']`: `Q` is differentiable at interior times (`HeatTranslationPairHasDerivStatement`),
right-continuous at `σ = a` (`HeatTranslationPairStartContinuityStatement`), and the derivative
formula is continuous on `[s, s']` (`HeatTranslationPairDerivContinuityStatement`), hence
interval integrable. The parent `RicciFlowHeatTranslationDefectStatement` follows through
`ricciFlowHeatTranslationDefect_of_derivative`.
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

namespace RicciFlow.Bamler.Structure.HeatTranslationDerivativeProof

section TimeDerivative

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*}
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- A continuous function on a compact space is bounded. -/
theorem abs_bound {X : Type*} [TopologicalSpace X] [CompactSpace X] {φ : X → ℝ}
    (hφ : Continuous φ) : ∃ C, 0 ≤ C ∧ ∀ x, |φ x| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hφ.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  have h := hC x (mem_univ x)
  rw [Real.norm_eq_abs] at h
  exact h.trans (le_max_left _ _)

/-- The time derivative of a jointly smooth family is jointly continuous. -/
theorem td_cont {Φ : ℝ → M → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hΦ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Φ) (U ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × M => deriv (fun t => Φ t p.2) p.1) (U ×ˢ univ) := by
  intro p hp
  have hat : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) 1 (Function.uncurry Φ) p :=
    (hΦ.contMDiffAt ((hU.prod isOpen_univ).mem_nhds hp)).of_le (by simp)
  exact (timeDeriv_smoothAt hat (m := 0) (by simp)).continuousAt.continuousWithinAt

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- A jointly smooth family is differentiable in time. -/
theorem td_hasDerivAt {Φ : ℝ → M → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hΦ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Φ) (U ×ˢ univ))
    {t : ℝ} (ht : t ∈ U) (x : M) :
    HasDerivAt (fun s => Φ s x) (deriv (fun s => Φ s x) t) t := by
  have hat : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) 1 (Function.uncurry Φ) (t, x) :=
    (hΦ.contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)).of_le (by simp)
  have hline : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (fun s => Φ s x) t :=
    hat.comp t (contMDiffAt_id.prodMk contMDiffAt_const)
  exact ((contMDiffAt_iff_contDiffAt.mp hline).differentiableAt (by simp)).hasDerivAt

/-- A jointly smooth family is uniformly Lipschitz in time on a compact window. -/
theorem td_lip [CompactSpace M] {Φ : ℝ → M → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hΦ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Φ) (U ×ˢ univ))
    {c d : ℝ} (hcd : Icc c d ⊆ U) :
    ∃ C, 0 ≤ C ∧ ∀ t ∈ Icc c d, ∀ t' ∈ Icc c d, ∀ x, |Φ t x - Φ t' x| ≤ C * |t - t'| := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
    ((td_cont hU hΦ).mono (prod_mono_left hcd))
  refine ⟨max C 0, le_max_right _ _, fun t ht t' ht' x => ?_⟩
  have h := (convex_Icc c d).norm_image_sub_le_of_norm_hasDerivWithin_le (C := max C 0)
    (f := fun s => Φ s x) (f' := fun s => deriv (fun s => Φ s x) s)
    (fun s hs => (td_hasDerivAt hU hΦ (hcd hs) x).hasDerivWithinAt)
    (fun s hs => (hC (s, x) ⟨hs, mem_univ x⟩).trans (le_max_left _ _)) ht' ht
  simpa only [Real.norm_eq_abs] using h

/-- `|ρ A - ρ₀ A₀| ≤ (Cρ Ce Cf + Ce C₁) h` from the factor bounds, with `ρ₀ = 1`. -/
theorem prod_lip {ρ ρ₀ e A A₀ Cρ Ce Cf C₁ h : ℝ} (hρ : |ρ - ρ₀| ≤ Cρ * h) (hρ₀ : ρ₀ = 1)
    (he : |e| ≤ Ce) (hA : |A| ≤ Cf) (hAA : |A - A₀| ≤ C₁ * h) (hCρ : 0 ≤ Cρ) (hh : 0 ≤ h)
    (hCe : 0 ≤ Ce) :
    |ρ * (e * A) - ρ₀ * (e * A₀)| ≤ (Cρ * (Ce * Cf) + Ce * C₁) * h := by
  subst hρ₀
  have h1 : ρ * (e * A) - 1 * (e * A₀) = (ρ - 1) * (e * A) + e * (A - A₀) := by ring
  rw [h1]
  calc |(ρ - 1) * (e * A) + e * (A - A₀)| ≤ |(ρ - 1) * (e * A)| + |e * (A - A₀)| :=
        abs_add_le _ _
    _ = |ρ - 1| * (|e| * |A|) + |e| * |A - A₀| := by simp only [abs_mul]
    _ ≤ (Cρ * h) * (Ce * Cf) + Ce * (C₁ * h) :=
        add_le_add (mul_le_mul hρ (mul_le_mul he hA (abs_nonneg _) hCe) (by positivity)
          (mul_nonneg hCρ hh)) (mul_le_mul he hAA (abs_nonneg _) hCe)
    _ = (Cρ * (Ce * Cf) + Ce * C₁) * h := by ring

end TimeDerivative

attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [CompactSpace M] {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {K : KernelFunction M}
  {a T : ℝ} {f : M → ℝ}

omit [CompactSpace M] in
/-- The Laplacians `Δ_q f` are jointly continuous on a closed window of the slab. -/
theorem lap_continuousOn (hg : MetricFamilyLocallySmoothOn g a T)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) {c d : ℝ} (hac : a ≤ c) (hcd : c < d) (hdT : d ≤ T) :
    ContinuousOn (fun p : ℝ × M => sliceLaplacian g p.1 f p.2) (Icc c d ×ˢ univ) :=
  (SpatialC2On.const_time (I := 𝓘(ℝ, E)) (hf.of_le (by decide)) (Icc c d)).laplacian_continuousOn
    g (uniqueDiffOn_Icc hcd)
    (hg.contMDiffOn.mono fun p hp => ⟨⟨hac.trans hp.1.1, hp.1.2.trans hdT⟩, hp.2⟩)

omit [CompactSpace M] in
/-- Each `Δ_q f` is continuous. -/
theorem lap_continuous (hg : MetricFamilyLocallySmoothOn g a T)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) {q : ℝ} (haq : a ≤ q) (hqT : q < T) :
    Continuous (sliceLaplacian g q f) := by
  have h := (lap_continuousOn hg hf le_rfl (haq.trans_lt hqT) le_rfl).comp_continuous
    (show Continuous fun z : M => (q, z) by fun_prop)
    fun z => ⟨⟨haq, hqT.le⟩, mem_univ z⟩
  simp only [Function.comp_def] at h
  exact h

/-- A uniform bound for `Δ_q f` on a closed window. -/
theorem lap_bound (hg : MetricFamilyLocallySmoothOn g a T)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) {c d : ℝ} (hac : a ≤ c) (hcd : c < d) (hdT : d ≤ T) :
    ∃ B, 0 ≤ B ∧ ∀ q ∈ Icc c d, ∀ y, |sliceLaplacian g q f y| ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
    (lap_continuousOn hg hf hac hcd hdT)
  refine ⟨max B 0, le_max_right _ _, fun q hq y => ?_⟩
  have h := hB (q, y) ⟨hq, mem_univ y⟩
  simp only [Real.norm_eq_abs] at h
  exact h.trans (le_max_left _ _)

/-- Spatial slices of a heat flow of continuous data are continuous. -/
theorem ke_continuous (hK : IsEvolvingHeatKernel g a T K) {s t : ℝ} (has : a ≤ s) (hsT : s < T)
    (hst : s ≤ t) (htT : t ≤ T) {φ : M → ℝ} (hφ : Continuous φ) :
    Continuous (kernelEvolution g K s φ t) :=
  (hK.solvesContinuousData s ⟨has, hsT⟩ φ hφ).continuous.comp_continuous
    (continuous_const.prodMk continuous_id) fun z => ⟨⟨hst, htT⟩, mem_univ z⟩

/-- The heat flow is a contraction in the sup norm. -/
theorem ke_abs_le (hK : IsEvolvingHeatKernel g a T K) {s t c : ℝ} (has : a ≤ s) (hst : s ≤ t)
    (htT : t ≤ T) {φ : M → ℝ} (hφ : Continuous φ) (hc : ∀ y, |φ y| ≤ c) (x : M) :
    |kernelEvolution g K s φ t x| ≤ c :=
  abs_le.mpr (hK.kernelEvolution_mem_Icc_of_bounds has hst htT hφ (fun y => abs_le.mp (hc y)) x)

/-- Off the diagonal, the heat flow is the kernel integral. -/
theorem ke_unfold {s t : ℝ} (h : t ≠ s) (φ : M → ℝ) (x : M) :
    kernelEvolution g K s φ t x = ∫ y, K x t y s * φ y ∂sliceVolume g s := by
  simp only [kernelEvolution, h, ↓reduceIte]

/-- The reproduction law `P_{σ, t} φ = P_{r, t} (P_{σ, r} φ)`. -/
theorem compose (hK : IsEvolvingHeatKernel g a T K) {σ r t : ℝ} (haσ : a ≤ σ) (hσr : σ < r)
    (hrt : r ≤ t) (htT : t ≤ T) (φ : M → ℝ) (hφ : Continuous φ) (x : M) :
    kernelEvolution g K σ φ t x = kernelEvolution g K r (kernelEvolution g K σ φ r) t x := by
  rw [hK.kernelEvolution_eq_integral (haσ.trans hσr.le) hrt htT x,
    hK.integral_kernelEvolution haσ hσr hrt htT φ hφ x]

/-- The start-slot derivative `∂_q P_{q, r} f = -P_{q, r} (Δ_q f)` at interior start times. -/
theorem start_hasDerivAt (hK : IsEvolvingHeatKernel g a T K)
    (hg : MetricFamilyLocallySmoothOn g a T) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f)
    {q r : ℝ} (haq : a < q) (hqr : q < r) (hrT : r ≤ T) (z : M) :
    HasDerivAt (fun q => kernelEvolution g K q f r z)
      (-kernelEvolution g K q (sliceLaplacian g q f) r z) q := by
  have h := kernelEvolution_moving_hasDerivAt hK hg le_rfl hrT ⟨haq, hqr⟩ (fun _ => f)
    (hf.comp contMDiff_snd).contMDiffOn z
  convert h using 1
  rw [ke_unfold hqr.ne', ke_unfold hqr.ne', ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [deriv_const, zero_sub, mul_neg, sliceLaplacian]

/-- **The pointwise diagonal derivative.** `σ ↦ P_{σ, σ + τ} f(x)` has derivative
`W_σ₀(σ₀ + τ)(x) = Δ P_{σ₀, σ₀ + τ} f(x) - P_{σ₀, σ₀ + τ}(Δ_σ₀ f)(x)` at interior `σ₀`. -/
theorem diag_hasDerivAt (hK : IsEvolvingHeatKernel g a T K)
    (hg : MetricFamilyLocallySmoothOn g a T) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f)
    {τ σ₀ : ℝ} (hτ : 0 < τ) (haσ : a < σ₀) (hσT : σ₀ + τ < T) (x : M) :
    HasDerivAt (fun σ => kernelEvolution g K σ f (σ + τ) x)
      (rfhtdLaplacianDefect g K f σ₀ (σ₀ + τ) x) σ₀ := by
  have : BorelSpace M := borelSpace_borelOf M
  have hfc : Continuous f := hf.continuous
  set r : ℝ := σ₀ + τ / 2 with hr
  set δ : ℝ := min (τ / 4) (min ((σ₀ - a) / 2) ((T - (σ₀ + τ)) / 2)) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hδ1 : δ ≤ τ / 4 := min_le_left _ _
  have hδ2 : δ ≤ (σ₀ - a) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : δ ≤ (T - (σ₀ + τ)) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have : IsFiniteMeasure (sliceVolume g r) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g r)
  have hSa : ∀ σ ∈ Icc (σ₀ - δ) (σ₀ + δ), a < σ := fun σ hσ => by linarith [hσ.1]
  have hSr : ∀ σ ∈ Icc (σ₀ - δ) (σ₀ + δ), σ < r := fun σ hσ => by linarith [hσ.2]
  have hSr' : ∀ σ ∈ Icc (σ₀ - δ) (σ₀ + δ), r < σ + τ := fun σ hσ => by linarith [hσ.1]
  have hST : ∀ σ ∈ Icc (σ₀ - δ) (σ₀ + δ), σ + τ < T := fun σ hσ => by linarith [hσ.2]
  have hσ₀S : σ₀ ∈ Icc (σ₀ - δ) (σ₀ + δ) := ⟨by linarith, by linarith⟩
  have hSn : Icc (σ₀ - δ) (σ₀ + δ) ∈ 𝓝 σ₀ := Icc_mem_nhds (by linarith) (by linarith)
  have har : a < r := by linarith
  have hrT : r < T := by linarith
  -- the start slot: a Lipschitz bound
  obtain ⟨B, hB0, hB⟩ := lap_bound hg hf (c := σ₀ - δ) (d := σ₀ + δ) (by linarith)
    (by linarith) (by linarith)
  have hw : ∀ q ∈ Icc (σ₀ - δ) (σ₀ + δ), ∀ z, HasDerivAt (fun q => kernelEvolution g K q f r z)
      (-kernelEvolution g K q (sliceLaplacian g q f) r z) q :=
    fun q hq z => start_hasDerivAt hK hg hf (hSa q hq) (hSr q hq) hrT.le z
  have hw' : ∀ q ∈ Icc (σ₀ - δ) (σ₀ + δ), ∀ z,
      |-kernelEvolution g K q (sliceLaplacian g q f) r z| ≤ B := by
    intro q hq z
    rw [abs_neg]
    exact ke_abs_le hK (hSa q hq).le (hSr q hq).le hrT.le
      (lap_continuous hg hf (hSa q hq).le (by linarith [hST q hq])) (hB q hq) z
  have hlip : ∀ σ ∈ Icc (σ₀ - δ) (σ₀ + δ), ∀ z,
      |kernelEvolution g K σ f r z - kernelEvolution g K σ₀ f r z| ≤ B * |σ - σ₀| := by
    intro σ hσ z
    have h := (convex_Icc (σ₀ - δ) (σ₀ + δ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun q => kernelEvolution g K q f r z)
      (fun q hq => (hw q hq z).hasDerivWithinAt)
      (fun q hq => by rw [Real.norm_eq_abs]; exact hw' q hq z) hσ₀S hσ
    simpa only [Real.norm_eq_abs] using h
  -- the end slot: a kernel bound and continuity
  obtain ⟨CK, hCK0, hCK⟩ : ∃ CK, 0 ≤ CK ∧
      ∀ t ∈ Icc (σ₀ + τ - δ) (σ₀ + τ + δ), ∀ z, |K x t z r| ≤ CK := by
    have hc : ContinuousOn (fun p : ℝ × M => K x p.1 p.2 r)
        (Icc (σ₀ + τ - δ) (σ₀ + τ + δ) ×ˢ univ) :=
      hK.smooth.continuousOn.comp (f := fun p : ℝ × M => ((p.1, x), (r, p.2)))
        (Continuous.continuousOn (by fun_prop))
        (fun p hp => ⟨har.le, by linarith [hp.1.1], by linarith [hp.1.2]⟩)
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hc
    refine ⟨max C 0, le_max_right _ _, fun t ht z => ?_⟩
    have h := hC (t, z) ⟨ht, mem_univ z⟩
    simp only [Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  have hKt : ∀ z, ContinuousAt (fun σ => K x (σ + τ) z r) σ₀ := by
    intro z
    have hc : ContinuousAt (fun p : ℝ × M => K p.2 p.1 z r) (σ₀ + τ, x) :=
      (hK.smooth.contMDiffOn_fixed_earlier_pole har.le z).continuousOn.continuousAt
        (prod_mem_nhds (Ioc_mem_nhds (by linarith) hσT) univ_mem)
    exact hc.comp (f := fun σ => (σ + τ, x)) (by fun_prop)
  -- the start-slot part `G`
  have hG : HasDerivAt (fun σ => ∫ z, K x (σ + τ) z r *
        (kernelEvolution g K σ f r z - kernelEvolution g K σ₀ f r z) ∂sliceVolume g r)
      (∫ z, K x (σ₀ + τ) z r * -kernelEvolution g K σ₀ (sliceLaplacian g σ₀ f) r z
        ∂sliceVolume g r) σ₀ := by
    rw [hasDerivAt_iff_tendsto_slope]
    have hslope : ∀ σ, slope (fun σ => ∫ z, K x (σ + τ) z r *
          (kernelEvolution g K σ f r z - kernelEvolution g K σ₀ f r z) ∂sliceVolume g r) σ₀ σ =
        ∫ z, K x (σ + τ) z r * slope (fun q => kernelEvolution g K q f r z) σ₀ σ
          ∂sliceVolume g r := by
      intro σ
      simp only [slope_def_field, sub_self, mul_zero, integral_zero, sub_zero]
      rw [← integral_div]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only
      ring
    refine (tendsto_congr hslope).mpr
      (tendsto_integral_filter_of_dominated_convergence (fun _ => CK * B) ?_ ?_ ?_ ?_)
    · filter_upwards [mem_nhdsWithin_of_mem_nhds hSn] with σ hσ
      refine Continuous.aestronglyMeasurable ?_
      simp only [slope_def_field]
      exact (hK.smooth.continuous_earlier har.le (hSr' σ hσ) (hST σ hσ).le x).mul
        (((ke_continuous hK (hSa σ hσ).le (by linarith [hSr σ hσ]) (hSr σ hσ).le hrT.le
          hfc).sub (ke_continuous hK haσ.le (by linarith) (hSr σ₀ hσ₀S).le hrT.le
            hfc)).div_const _)
    · filter_upwards [mem_nhdsWithin_of_mem_nhds hSn, self_mem_nhdsWithin] with σ hσ hne
      refine Eventually.of_forall fun z => ?_
      rw [Real.norm_eq_abs, abs_mul, slope_def_field, abs_div]
      have hne' : 0 < |σ - σ₀| := abs_pos.mpr (sub_ne_zero.mpr hne)
      have h1 := hCK (σ + τ) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ z
      have h2 : |kernelEvolution g K σ f r z - kernelEvolution g K σ₀ f r z| / |σ - σ₀| ≤ B := by
        rw [div_le_iff₀ hne']
        exact hlip σ hσ z
      exact mul_le_mul h1 h2 (by positivity) hCK0
    · exact integrable_const _
    · refine Eventually.of_forall fun z => ?_
      exact ((hKt z).tendsto.mono_left nhdsWithin_le_nhds).mul
        (hasDerivAt_iff_tendsto_slope.mp (hw σ₀ hσ₀S z))
  -- the end slot
  have hU : HasDerivAt (fun σ => kernelEvolution g K σ₀ f (σ + τ) x)
      (sliceLaplacian g (σ₀ + τ) (kernelEvolution g K σ₀ f (σ₀ + τ)) x) σ₀ :=
    ((hK.solvesContinuousData σ₀ ⟨haσ.le, by linarith⟩ f hfc).equation (σ₀ + τ)
      ⟨by linarith, hσT⟩ x).comp_add_const σ₀ τ
  -- the splitting `P_{σ, σ + τ} f = G(σ) + P_{σ₀, σ + τ} f`
  have heq : (fun σ => kernelEvolution g K σ f (σ + τ) x) =ᶠ[𝓝 σ₀]
      fun σ => (∫ z, K x (σ + τ) z r *
        (kernelEvolution g K σ f r z - kernelEvolution g K σ₀ f r z) ∂sliceVolume g r) +
          kernelEvolution g K σ₀ f (σ + τ) x := by
    filter_upwards [hSn] with σ hσ
    have h1 := compose hK (hSa σ hσ).le (hSr σ hσ) (hSr' σ hσ).le (hST σ hσ).le f hfc x
    have h2 := compose hK haσ.le (hSr σ₀ hσ₀S) (hSr' σ hσ).le (hST σ hσ).le f hfc x
    rw [h1, h2, ke_unfold (hSr' σ hσ).ne', ke_unfold (hSr' σ hσ).ne']
    have hi1 := hK.integrableEarlier r (σ + τ) har.le (hSr' σ hσ) (hST σ hσ).le x _
      (ke_continuous hK (hSa σ hσ).le (by linarith [hSr σ hσ]) (hSr σ hσ).le hrT.le hfc)
    have hi2 := hK.integrableEarlier r (σ + τ) har.le (hSr' σ hσ) (hST σ hσ).le x _
      (ke_continuous hK haσ.le (by linarith) (hSr σ₀ hσ₀S).le hrT.le hfc)
    simp only [mul_sub]
    rw [integral_sub hi1 hi2]
    ring
  have hval : (∫ z, K x (σ₀ + τ) z r * -kernelEvolution g K σ₀ (sliceLaplacian g σ₀ f) r z
      ∂sliceVolume g r) = -kernelEvolution g K σ₀ (sliceLaplacian g σ₀ f) (σ₀ + τ) x := by
    rw [compose hK haσ.le (hSr σ₀ hσ₀S) (hSr' σ₀ hσ₀S).le hσT.le _
      (lap_continuous hg hf haσ.le (by linarith)) x, ke_unfold (hSr' σ₀ hσ₀S).ne',
      ← integral_neg]
    simp only [mul_neg]
  refine ((hG.add hU).congr_of_eventuallyEq heq).congr_deriv ?_
  rw [hval]
  unfold rfhtdLaplacianDefect
  ring

/-- **A Lipschitz bound along the diagonal.** Near an interior `σ₀`,
`|P_{σ, σ + τ} f(x) - P_{σ₀, σ₀ + τ} f(x)| ≤ C |σ - σ₀|` uniformly in `x`. -/
theorem diag_lip (hK : IsEvolvingHeatKernel g a T K)
    (hg : MetricFamilyLocallySmoothOn g a T) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f)
    {τ σ₀ : ℝ} (hτ : 0 < τ) (haσ : a < σ₀) (hσT : σ₀ + τ < T) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ (σ₀ - a) / 2 ∧ δ ≤ (T - (σ₀ + τ)) / 2 ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ σ ∈ Icc (σ₀ - δ) (σ₀ + δ), ∀ x,
        |kernelEvolution g K σ f (σ + τ) x - kernelEvolution g K σ₀ f (σ₀ + τ) x| ≤
          C * |σ - σ₀| := by
  have hfc : Continuous f := hf.continuous
  set r : ℝ := σ₀ + τ / 2 with hr
  set δ : ℝ := min (τ / 4) (min ((σ₀ - a) / 2) ((T - (σ₀ + τ)) / 2)) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hδ1 : δ ≤ τ / 4 := min_le_left _ _
  have hδ2 : δ ≤ (σ₀ - a) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : δ ≤ (T - (σ₀ + τ)) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hSa : ∀ σ ∈ Icc (σ₀ - δ) (σ₀ + δ), a < σ := fun σ hσ => by linarith [hσ.1]
  have hSr : ∀ σ ∈ Icc (σ₀ - δ) (σ₀ + δ), σ < r := fun σ hσ => by linarith [hσ.2]
  have hSr' : ∀ σ ∈ Icc (σ₀ - δ) (σ₀ + δ), r < σ + τ := fun σ hσ => by linarith [hσ.1]
  have hST : ∀ σ ∈ Icc (σ₀ - δ) (σ₀ + δ), σ + τ < T := fun σ hσ => by linarith [hσ.2]
  have hσ₀S : σ₀ ∈ Icc (σ₀ - δ) (σ₀ + δ) := ⟨by linarith, by linarith⟩
  have har : a < r := by linarith
  have hrT : r < T := by linarith
  obtain ⟨B, hB0, hB⟩ := lap_bound hg hf (c := σ₀ - δ) (d := σ₀ + δ) (by linarith)
    (by linarith) (by linarith)
  have hw : ∀ q ∈ Icc (σ₀ - δ) (σ₀ + δ), ∀ z, HasDerivAt (fun q => kernelEvolution g K q f r z)
      (-kernelEvolution g K q (sliceLaplacian g q f) r z) q :=
    fun q hq z => start_hasDerivAt hK hg hf (hSa q hq) (hSr q hq) hrT.le z
  have hw' : ∀ q ∈ Icc (σ₀ - δ) (σ₀ + δ), ∀ z,
      |-kernelEvolution g K q (sliceLaplacian g q f) r z| ≤ B := by
    intro q hq z
    rw [abs_neg]
    exact ke_abs_le hK (hSa q hq).le (hSr q hq).le hrT.le
      (lap_continuous hg hf (hSa q hq).le (by linarith [hST q hq])) (hB q hq) z
  have hlip : ∀ σ ∈ Icc (σ₀ - δ) (σ₀ + δ), ∀ z,
      |kernelEvolution g K σ f r z - kernelEvolution g K σ₀ f r z| ≤ B * |σ - σ₀| := by
    intro σ hσ z
    have h := (convex_Icc (σ₀ - δ) (σ₀ + δ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun q => kernelEvolution g K q f r z)
      (fun q hq => (hw q hq z).hasDerivWithinAt)
      (fun q hq => by rw [Real.norm_eq_abs]; exact hw' q hq z) hσ₀S hσ
    simpa only [Real.norm_eq_abs] using h
  obtain ⟨C₂, hC₂0, hC₂⟩ := td_lip (Φ := kernelEvolution g K σ₀ f) isOpen_Ioo
    ((hK.smoothPositiveTimeData σ₀ ⟨haσ.le, by linarith⟩ f hfc).mono
      (prod_mono_left Ioo_subset_Ioc_self))
    (c := σ₀ + τ - δ) (d := σ₀ + τ + δ) (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  refine ⟨δ, hδ0, hδ2, hδ3, B + C₂, by positivity, fun σ hσ x => ?_⟩
  have h1 := compose hK (hSa σ hσ).le (hSr σ hσ) (hSr' σ hσ).le (hST σ hσ).le f hfc x
  have h2 := compose hK haσ.le (hSr σ₀ hσ₀S) (hSr' σ hσ).le (hST σ hσ).le f hfc x
  have hc1 := ke_continuous hK (hSa σ hσ).le (by linarith [hSr σ hσ]) (hSr σ hσ).le hrT.le hfc
  have hc2 := ke_continuous hK haσ.le (by linarith) (hSr σ₀ hσ₀S).le hrT.le hfc
  have hsplit : kernelEvolution g K σ f (σ + τ) x - kernelEvolution g K σ₀ f (σ + τ) x =
      kernelEvolution g K r
        (fun z => kernelEvolution g K σ f r z - kernelEvolution g K σ₀ f r z) (σ + τ) x := by
    rw [h1, h2, ke_unfold (hSr' σ hσ).ne', ke_unfold (hSr' σ hσ).ne',
      ke_unfold (hSr' σ hσ).ne']
    have hi1 := hK.integrableEarlier r (σ + τ) har.le (hSr' σ hσ) (hST σ hσ).le x _ hc1
    have hi2 := hK.integrableEarlier r (σ + τ) har.le (hSr' σ hσ) (hST σ hσ).le x _ hc2
    rw [← integral_sub hi1 hi2]
    simp only [mul_sub]
  have hA : |kernelEvolution g K σ f (σ + τ) x - kernelEvolution g K σ₀ f (σ + τ) x| ≤
      B * |σ - σ₀| := by
    rw [hsplit]
    exact ke_abs_le hK har.le (hSr' σ hσ).le (hST σ hσ).le (hc1.sub hc2) (hlip σ hσ) x
  have hU := hC₂ (σ + τ) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ (σ₀ + τ)
    ⟨by linarith, by linarith⟩ x
  rw [show σ + τ - (σ₀ + τ) = σ - σ₀ by ring] at hU
  calc |kernelEvolution g K σ f (σ + τ) x - kernelEvolution g K σ₀ f (σ₀ + τ) x|
      = |(kernelEvolution g K σ f (σ + τ) x - kernelEvolution g K σ₀ f (σ + τ) x) +
          (kernelEvolution g K σ₀ f (σ + τ) x - kernelEvolution g K σ₀ f (σ₀ + τ) x)| := by
        congr 1
        ring
    _ ≤ B * |σ - σ₀| + C₂ * |σ - σ₀| := (abs_add_le _ _).trans (add_le_add hA hU)
    _ = (B + C₂) * |σ - σ₀| := by ring

/-- **The derivative of `Q` at an interior time** (`HeatTranslationPairHasDerivStatement`). -/
theorem pair_hasDerivAt (hK : IsEvolvingHeatKernel g a T K)
    (hg : MetricFamilyLocallySmoothOn g a T) {e : M → ℝ} (he : Continuous e)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) {τ σ₀ : ℝ} (hτ : 0 < τ) (haσ : a < σ₀)
    (hσT : σ₀ + τ < T) :
    HasDerivAt (rfhtdPair g K e f τ)
      (rfhtdLaplacianPair g K e f τ σ₀ + rfhtdVolumePair g K a T e f τ σ₀) σ₀ := by
  have : BorelSpace M := borelSpace_borelOf M
  have hfc : Continuous f := hf.continuous
  have : IsFiniteMeasure (sliceVolume g (σ₀ + τ)) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g (σ₀ + τ))
  have ht₀ : σ₀ + τ ∈ Ioo a T := ⟨by linarith, hσT⟩
  have hgram : ∀ (α : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (g p.1) α p.2 i j)
        (Ioo a T ×ˢ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) α).baseSet) :=
    fun α i j => (chartGramMatrix_joint_contMDiffOn g (Icc a T) hg.contMDiffOn α i j).mono
      fun p hp => ⟨⟨hp.1.1.le, hp.1.2.le⟩, hp.2⟩
  have hρ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry fun t x => riemannianVolumeDensity (g (σ₀ + τ)) (g t) x)
      (Ioo a T ×ˢ univ) :=
    riemannianVolumeDensity_family_contMDiffOn (g (σ₀ + τ)) g isOpen_Ioo hgram
  obtain ⟨δ, hδ0, hδa, hδT, C₁, hC₁0, hC₁⟩ := diag_lip hK hg hf hτ haσ hσT
  obtain ⟨Cρ, hCρ0, hCρ⟩ := td_lip isOpen_Ioo hρ (c := σ₀ + τ - δ) (d := σ₀ + τ + δ)
    (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  obtain ⟨Ce, hCe0, hCe⟩ := abs_bound he
  obtain ⟨Cf, hCf0, hCf⟩ := abs_bound hfc
  have hσ₀S : σ₀ ∈ Icc (σ₀ - δ) (σ₀ + δ) := ⟨by linarith, by linarith⟩
  have hSn : Icc (σ₀ - δ) (σ₀ + δ) ∈ 𝓝 σ₀ := Icc_mem_nhds (by linarith) (by linarith)
  -- `Q` against the fixed measure `dg_{σ₀ + τ}`
  have hQ : rfhtdPair g K e f τ = fun σ => ∫ x, riemannianVolumeDensity (g (σ₀ + τ))
      (g (σ + τ)) x * (e x * kernelEvolution g K σ f (σ + τ) x) ∂sliceVolume g (σ₀ + τ) := by
    funext σ
    simpa only [rfhtdPair, sliceVolume, smul_eq_mul] using
      integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul (I := 𝓘(ℝ, E))
        (g (σ₀ + τ)) (g (σ + τ)) (fun x => e x * kernelEvolution g K σ f (σ + τ) x)
  -- pointwise derivative of the integrand
  have hFd : ∀ x, HasDerivAt (fun σ => riemannianVolumeDensity (g (σ₀ + τ)) (g (σ + τ)) x *
        (e x * kernelEvolution g K σ f (σ + τ) x))
      (deriv (fun t => riemannianVolumeDensity (g (σ₀ + τ)) (g t) x) (σ₀ + τ) *
          (e x * kernelEvolution g K σ₀ f (σ₀ + τ) x) +
        riemannianVolumeDensity (g (σ₀ + τ)) (g (σ₀ + τ)) x *
          (e x * rfhtdLaplacianDefect g K f σ₀ (σ₀ + τ) x)) σ₀ := fun x =>
    ((td_hasDerivAt isOpen_Ioo hρ ht₀ x).comp_add_const σ₀ τ).mul
      ((diag_hasDerivAt hK hg hf hτ haσ hσT x).const_mul (e x))
  have hFc : ∀ σ ∈ Icc (σ₀ - δ) (σ₀ + δ), Continuous fun x =>
      riemannianVolumeDensity (g (σ₀ + τ)) (g (σ + τ)) x *
        (e x * kernelEvolution g K σ f (σ + τ) x) := by
    intro σ hσ
    exact (riemannianVolumeDensity_contMDiff _ _).continuous.mul (he.mul
      (ke_continuous hK (by linarith [hσ.1]) (by linarith [hσ.2]) (by linarith)
        (by linarith [hσ.2]) hfc))
  -- the limit, identified with `L + V`
  have hρd_eq : ∀ x, deriv (fun t => riemannianVolumeDensity (g (σ₀ + τ)) (g t) x) (σ₀ + τ) =
      volumeRateWithin g a T (σ₀ + τ) x := by
    intro x
    rw [(hasDerivAt_riemannianVolumeDensity_of_chartGram_contMDiffOn (g (σ₀ + τ)) isOpen_Ioo
      hgram ht₀ x).deriv, riemannianVolumeDensity_self,
      volumeRateWithin_eq_half_traceTimeDerivMetric g ht₀ x, mul_one]
  have hcV : Continuous fun x =>
      e x * (volumeRateWithin g a T (σ₀ + τ) x * kernelEvolution g K σ₀ f (σ₀ + τ) x) := by
    have hc : Continuous fun x =>
        deriv (fun t => riemannianVolumeDensity (g (σ₀ + τ)) (g t) x) (σ₀ + τ) := by
      have h := (td_cont isOpen_Ioo hρ).comp_continuous
        (show Continuous fun x : M => (σ₀ + τ, x) by fun_prop) fun x => ⟨ht₀, mem_univ x⟩
      simp only [Function.comp_def] at h
      exact h
    refine (he.mul (hc.mul (ke_continuous hK haσ.le (by linarith) (by linarith) hσT.le
      hfc))).congr fun x => ?_
    simp only [Pi.mul_apply, hρd_eq]
  have hcD : Continuous fun x => e x * rfhtdLaplacianDefect g K f σ₀ (σ₀ + τ) x := by
    have hsol := hK.solvesContinuousData σ₀ ⟨haσ.le, by linarith⟩ f hfc
    have hc : Continuous fun x => deriv (fun t => kernelEvolution g K σ₀ f t x) (σ₀ + τ) := by
      have h := (td_cont (Φ := kernelEvolution g K σ₀ f) isOpen_Ioo
        ((hK.smoothPositiveTimeData σ₀ ⟨haσ.le, by linarith⟩ f hfc).mono
          (prod_mono_left Ioo_subset_Ioc_self))).comp_continuous
        (show Continuous fun x : M => (σ₀ + τ, x) by fun_prop)
        fun x => ⟨⟨by linarith, hσT⟩, mem_univ x⟩
      simp only [Function.comp_def] at h
      exact h
    refine (he.mul (hc.sub (ke_continuous hK haσ.le (by linarith) (by linarith) hσT.le
      (lap_continuous hg hf haσ.le (by linarith))))).congr fun x => ?_
    simp only [Pi.mul_apply, Pi.sub_apply]
    rw [(hsol.equation (σ₀ + τ) ⟨by linarith, hσT⟩ x).deriv]
    rfl
  have hlim : rfhtdLaplacianPair g K e f τ σ₀ + rfhtdVolumePair g K a T e f τ σ₀ =
      ∫ x, (deriv (fun t => riemannianVolumeDensity (g (σ₀ + τ)) (g t) x) (σ₀ + τ) *
          (e x * kernelEvolution g K σ₀ f (σ₀ + τ) x) +
        riemannianVolumeDensity (g (σ₀ + τ)) (g (σ₀ + τ)) x *
          (e x * rfhtdLaplacianDefect g K f σ₀ (σ₀ + τ) x)) ∂sliceVolume g (σ₀ + τ) := by
    unfold rfhtdLaplacianPair rfhtdVolumePair
    rw [← integral_add (hcD.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hcV.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hρd_eq, riemannianVolumeDensity_self]
    ring
  -- dominated convergence for the difference quotients
  rw [hQ, hasDerivAt_iff_tendsto_slope]
  have hslope : ∀ᶠ σ in 𝓝[≠] σ₀, slope (fun σ => ∫ x, riemannianVolumeDensity (g (σ₀ + τ))
        (g (σ + τ)) x * (e x * kernelEvolution g K σ f (σ + τ) x) ∂sliceVolume g (σ₀ + τ)) σ₀ σ =
      ∫ x, slope (fun σ => riemannianVolumeDensity (g (σ₀ + τ)) (g (σ + τ)) x *
        (e x * kernelEvolution g K σ f (σ + τ) x)) σ₀ σ ∂sliceVolume g (σ₀ + τ) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds hSn] with σ hσ
    have hi1 := (hFc σ hσ).integrable_of_hasCompactSupport (μ := sliceVolume g (σ₀ + τ))
      (HasCompactSupport.of_compactSpace _)
    have hi2 := (hFc σ₀ hσ₀S).integrable_of_hasCompactSupport (μ := sliceVolume g (σ₀ + τ))
      (HasCompactSupport.of_compactSpace _)
    simp only [slope_def_field]
    rw [← integral_sub hi1 hi2, ← integral_div]
  refine (tendsto_congr' hslope).mpr ?_
  rw [hlim]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun _ => Cρ * (Ce * Cf) + Ce * C₁) ?_ ?_ (integrable_const _) ?_
  · filter_upwards [mem_nhdsWithin_of_mem_nhds hSn] with σ hσ
    refine Continuous.aestronglyMeasurable ?_
    simp only [slope_def_field]
    exact ((hFc σ hσ).sub (hFc σ₀ hσ₀S)).div_const _
  · filter_upwards [mem_nhdsWithin_of_mem_nhds hSn, self_mem_nhdsWithin] with σ hσ hne
    refine Eventually.of_forall fun x => ?_
    have hne' : 0 < |σ - σ₀| := abs_pos.mpr (sub_ne_zero.mpr hne)
    rw [Real.norm_eq_abs, slope_def_field, abs_div, div_le_iff₀ hne']
    have hρ1 := hCρ (σ + τ) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ (σ₀ + τ)
      ⟨by linarith, by linarith⟩ x
    rw [show σ + τ - (σ₀ + τ) = σ - σ₀ by ring] at hρ1
    exact prod_lip hρ1 (riemannianVolumeDensity_self _ x) (hCe x)
      (ke_abs_le hK (by linarith [hσ.1]) (by linarith) (by linarith [hσ.2]) hfc hCf x)
      (hC₁ σ hσ x) hCρ0 (abs_nonneg _) hCe0
  · exact Eventually.of_forall fun x => hasDerivAt_iff_tendsto_slope.mp (hFd x)

end RicciFlow.Bamler.Structure.HeatTranslationDerivativeProof

open Set
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`HeatTranslationDerivativeStatement` over its three generic children** (FTC). -/
theorem heatTranslationDerivative_of_children
    (hD : HeatTranslationPairHasDerivStatement.{u} E)
    (hC : HeatTranslationPairStartContinuityStatement.{u} E)
    (hI : HeatTranslationPairDerivContinuityStatement.{u} E) :
    HeatTranslationDerivativeStatement.{u} E := by
  intro _ M _ _ _ _ _ g K a T hg hK e f s s' τ he hf has hss' hτ hs'T
  have hderiv : ∀ σ, a < σ → σ + τ < T → HasDerivAt (rfhtdPair g K e f τ)
      (rfhtdLaplacianPair g K e f τ σ + rfhtdVolumePair g K a T e f τ σ) σ :=
    fun σ h1 h2 => hD M g K a T hg hK e f τ σ he hf hτ h1 h2
  have hcont : ContinuousOn (rfhtdPair g K e f τ) (Icc s s') := by
    intro σ hσ
    rcases (has.trans hσ.1).eq_or_lt with h | h
    · have hC' := hC M g K a T hg hK e f τ he hf hτ (by linarith [hσ.2])
      rw [← h]
      exact hC'.mono fun x hx => has.trans hx.1
    · exact (hderiv σ h (by linarith [hσ.2])).continuousAt.continuousWithinAt
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f' := fun σ => rfhtdLaplacianPair g K e f τ σ + rfhtdVolumePair g K a T e f τ σ) hss' hcont
    (fun σ hσ => hderiv σ (has.trans_lt hσ.1) (by linarith [hσ.2]))
    ((hI M g K a T hg hK e f τ he hf hτ s s' has hs'T).intervalIntegrable_of_Icc hss')).symm

/-- **Child proved: the derivative of `Q` at interior times.** -/
theorem heatTranslationPairHasDeriv : HeatTranslationPairHasDerivStatement.{u} E := by
  intro _ M _ _ _ _ _ g K a T hg hK e f τ σ he hf hτ haσ hσT
  exact HeatTranslationDerivativeProof.pair_hasDerivAt hK hg he hf hτ haσ hσT

/-- **`RicciFlowHeatTranslationDefectStatement` over the three generic children.** -/
theorem ricciFlowHeatTranslationDefect_of_translationChildren
    (hD : HeatTranslationPairHasDerivStatement.{u} E)
    (hC : HeatTranslationPairStartContinuityStatement.{u} E)
    (hI : HeatTranslationPairDerivContinuityStatement.{u} E) :
    RicciFlowHeatTranslationDefectStatement.{u} E :=
  ricciFlowHeatTranslationDefect_of_derivative (heatTranslationDerivative_of_children hD hC hI)

end RicciFlow.Bamler.Structure

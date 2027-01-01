/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RicciFlowHeatTranslationDefectEvolutionProof
import RicciFlow.Bamler.Structure.HeatKernelDuhamelL1Proof
import RicciFlow.Bamler.Structure.RicciFlowHeatHessianEnergyProof
import RicciFlow.Geometry.Operator.Family.WithinNormedRegularity

/-! # The Laplacian defect of a heat flow is controlled by the Ricci energy

Proof of the child `RicciFlowHeatLaplacianDefectBoundStatement`
(`RicciFlowHeatTranslationDefectChildren.lean`) of the time-translation defect estimate in
Bamler III, arXiv:2009.03243v2, proof of Theorem 15.60, TeX lines 5487–5496.

With `u = P_{σ, ·} f` and `W = Δu - P_{σ, ·}(Δ_σ f)` (`rfhtdLaplacianDefect`):

* `W` is smooth on `[σ, t₁] × M` and `W(σ) = 0`;
* `□ W = 2 ⟨Ric, ∇²u⟩` inside (`ricciFlowLaplacianEvolution`; `P(Δ_σ f)` is a heat flow), so
  `|□ W| ≤ μ |Ric|² + μ⁻¹ |∇²u|²`;
* Duhamel (`heatKernelDuhamelL1`) and the Hessian energy (`ricciFlowHeatHessianEnergy`) give
  `∫ |W(t₁)| dν_{t₁} ≤ μ E + μ⁻¹ G₁² / 2`, hence `≤ G₁ √(2E)` (`thm1550HHD_le_of_forall_pos`);
* `|∫ e W(t₁) dg_{t₁}| ≤ Λ ∫ |W(t₁)| dν_{t₁}`.

The assembly follows `ricciFlowHeatHessianDefect_of_children` (Theorem 15.50).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `|2 ⟨a, b⟩| ≤ μ |a|² + μ⁻¹ |b|²` for `μ > 0`, in a tensor fiber. -/
theorem rfhtd_abs_two_inner_le {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (x : M) (a b : Tensor0SSpace 2 𝓘(ℝ, E) x) {μ : ℝ} (hμ : 0 < μ) :
    |2 * inner0S g x 2 a b| ≤ μ * normSq0S g x 2 a + μ⁻¹ * normSq0S g x 2 b := by
  have hsq : normSq0S g x 2 (μ • a) = μ * μ * normSq0S g x 2 a := by
    rw [normSq0S_eq_inner, inner0S_smul_left, inner0S_smul_right, normSq0S_eq_inner]
    ring
  have h1 := two_inner0S_le g x 2 (μ • a) b
  have h2 := neg_two_inner0S_le g x 2 (μ • a) b
  rw [hsq, inner0S_smul_left] at h1 h2
  have hE : μ * normSq0S g x 2 a + μ⁻¹ * normSq0S g x 2 b =
      (μ * μ * normSq0S g x 2 a + normSq0S g x 2 b) / μ := by
    field_simp
  rw [hE, le_div_iff₀ hμ, ← abs_of_pos hμ, ← abs_mul, abs_of_pos hμ]
  exact abs_le.mpr ⟨by linarith only [h2], by linarith only [h1]⟩

section Pieces

variable [NeZero (Module.finrank ℝ E)] {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]
  {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {J : Set ℝ} {K : KernelFunction M} {a T : ℝ}

omit [NeZero (Module.finrank ℝ E)] in
/-- The Laplacian defect `W` is smooth on the closed slab `[σ, t₁] × M`. -/
theorem rfhtd_laplacianDefect_contMDiffOn (hRF : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hJ : Icc a T ⊆ J) (hK : IsEvolvingHeatKernel g a T K) {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) {σ t₁ : ℝ} (haσ : a ≤ σ) (hσt : σ < t₁)
    (ht₁T : t₁ < T) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (rfhtdLaplacianDefect g K f σ)) (Icc σ t₁ ×ˢ univ) := by
  have hg : MetricFamilyLocallySmoothOn g a T := thm1550HHD_metricSmooth hRF hJ
  have hσ : σ ∈ Ico a T := ⟨haσ, hσt.trans ht₁T⟩
  have hsub : Icc σ t₁ ×ˢ (univ : Set M) ⊆ Icc σ T ×ˢ univ :=
    prod_mono (Icc_subset_Icc_right ht₁T.le) subset_rfl
  have hgs := hg.contMDiffOn.mono (fun z (hz : z ∈ Icc σ t₁ ×ˢ (univ : Set M)) =>
    (⟨⟨haσ.trans hz.1.1, hz.1.2.trans ht₁T.le⟩, hz.2⟩ : z ∈ Icc a T ×ˢ (univ : Set M)))
  have hU := (hK.smoothInitial σ hσ f hf).mono hsub
  have hP := (hK.smoothInitial σ hσ _ (contMDiff_laplacian_leviCivita (g σ) hf)).mono hsub
  have hLU :=
    RicciFlow.Geometry.Operator.contMDiffOn_laplacian_of_joint_metric_within_normed g hgs hU
  exact hLU.sub hP

/-- `□ W = 2 ⟨Ric, ∇²u⟩` at interior times, from the evolution of the Laplacian. -/
theorem rfhtd_laplacianDefect_box (hB : RicciFlowLaplacianEvolutionStatement.{u} E)
    (hRF : RicciFlow.Geometry.Flow.IsRicciFlowOn g J) (hJ : Icc a T ⊆ J)
    (hK : IsEvolvingHeatKernel g a T K) {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f)
    {σ t₁ : ℝ} (haσ : a ≤ σ) (hσt : σ < t₁) (ht₁T : t₁ < T) :
    ∀ r ∈ Ioo σ t₁, ∀ x,
      deriv (fun q => rfhtdLaplacianDefect g K f σ q x) r -
          sliceLaplacian g r (rfhtdLaplacianDefect g K f σ r) x =
        2 * inner0S (g r) x 2 (metricRicciAt (g r) x)
          (hessTensorAt (g r) (kernelEvolution g K σ f r) x) := by
  intro r hr x
  have hσ : σ ∈ Ico a T := ⟨haσ, hσt.trans ht₁T⟩
  have hsub : Icc σ t₁ ×ˢ (univ : Set M) ⊆ Icc σ T ×ˢ univ :=
    prod_mono (Icc_subset_Icc_right ht₁T.le) subset_rfl
  have hrc : r ∈ Icc σ t₁ := Ioo_subset_Icc_self hr
  have hrT : r ∈ Ioo σ T := ⟨hr.1, hr.2.trans ht₁T⟩
  have hU := (hK.smoothInitial σ hσ f hf).mono hsub
  have hΔf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (sliceLaplacian g σ f) :=
    contMDiff_laplacian_leviCivita (g σ) hf
  have hP := (hK.smoothInitial σ hσ _ hΔf).mono hsub
  have hW := rfhtd_laplacianDefect_contMDiffOn hRF hJ hK hf haσ hσt ht₁T
  have hheat : ∀ t ∈ Ioo σ t₁, ∀ z, HasDerivAt (fun q => kernelEvolution g K σ f q z)
      (sliceLaplacian g t (kernelEvolution g K σ f t) z) t := fun t ht =>
    (hK.solvesContinuousData σ hσ f hf.continuous).equation t ⟨ht.1, ht.2.trans ht₁T⟩
  have hev := hB M g J hRF (kernelEvolution g K σ f) σ t₁
    (fun q hq => hJ ⟨haσ.trans hq.1, hq.2.trans ht₁T.le⟩) hσt hU hheat r hr x
  have hPd := (hK.solvesContinuousData σ hσ _ hΔf.continuous).equation r hrT x
  have hWd : DifferentiableAt ℝ (fun q => rfhtdLaplacianDefect g K f σ q x) r := by
    have hc : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
        (Function.uncurry (rfhtdLaplacianDefect g K f σ) ∘ fun q => (q, x)) (Icc σ t₁) :=
      hW.comp (contMDiffOn_id.prodMk contMDiffOn_const) (fun q hq => ⟨hq, mem_univ x⟩)
    have hfun : (Function.uncurry (rfhtdLaplacianDefect g K f σ) ∘ fun q => (q, x)) =
        fun q => rfhtdLaplacianDefect g K f σ q x := by
      funext q
      simp only [Function.comp_apply, Function.uncurry_apply_pair]
    rw [hfun] at hc
    exact (hc.contDiffOn.contDiffAt (Icc_mem_nhds hr.1 hr.2)).differentiableAt (by simp)
  have hL : HasDerivAt (fun q => sliceLaplacian g q (kernelEvolution g K σ f q) x)
      (deriv (fun q => rfhtdLaplacianDefect g K f σ q x) r +
        sliceLaplacian g r (kernelEvolution g K σ (sliceLaplacian g σ f) r) x) r :=
    (hWd.hasDerivAt.add hPd).congr_of_eventuallyEq (Eventually.of_forall fun q => by
      simp only [rfhtdLaplacianDefect, Pi.add_apply, sub_add_cancel])
  have hslice : ∀ {w : ℝ → M → ℝ}, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry w) (Icc σ t₁ ×ˢ univ) → ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (w r) := fun hw =>
    hw.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) fun z => ⟨hrc, mem_univ z⟩
  have hLr : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (sliceLaplacian g r (kernelEvolution g K σ f r)) :=
    contMDiff_laplacian_leviCivita (g r) (hslice hU)
  have hPr := hslice hP
  have hlap : sliceLaplacian g r (rfhtdLaplacianDefect g K f σ r) x =
      sliceLaplacian g r (sliceLaplacian g r (kernelEvolution g K σ f r)) x -
        sliceLaplacian g r (kernelEvolution g K σ (sliceLaplacian g σ f) r) x :=
    laplacian_sub (LeviCivita (g r)) (g r) (hLr.mdifferentiable (by simp))
      (hPr.mdifferentiable (by simp)) (gradientFun_mdiffAt (g r) hLr x)
      (gradientFun_mdiffAt (g r) hPr x)
  rw [hlap]
  rw [hL.deriv] at hev
  linarith

end Pieces

/-- **`RicciFlowHeatLaplacianDefectBoundStatement` from the evolution of the Laplacian.** -/
theorem ricciFlowHeatLaplacianDefectBound_of_evolution
    (hB : RicciFlowLaplacianEvolutionStatement.{u} E) :
    RicciFlowHeatLaplacianDefectBoundStatement.{u} E := by
  intro _ M _ _ _ _ _ g J K a T p hRF hJ hK e f Λ G₁ σ t₁ he hf hΛ hG₁ haσ hσt ht₁T hdom
    hgrad hfin
  have : BorelSpace M := ⟨rfl⟩
  have hg : MetricFamilyLocallySmoothOn g a T := thm1550HHD_metricSmooth hRF hJ
  have hσ : σ ∈ Ico a T := ⟨haσ, hσt.trans ht₁T⟩
  have hsub : Icc σ t₁ ×ˢ (univ : Set M) ⊆ Icc σ T ×ˢ univ :=
    prod_mono (Icc_subset_Icc_right ht₁T.le) subset_rfl
  have hgs := hg.contMDiffOn.mono (fun z (hz : z ∈ Icc σ t₁ ×ˢ (univ : Set M)) =>
    (⟨⟨haσ.trans hz.1.1, hz.1.2.trans ht₁T.le⟩, hz.2⟩ : z ∈ Icc a T ×ˢ (univ : Set M)))
  have hU := (hK.smoothInitial σ hσ f hf).mono hsub
  have hW := rfhtd_laplacianDefect_contMDiffOn hRF hJ hK hf haσ hσt ht₁T
  have hWc : Continuous (rfhtdLaplacianDefect g K f σ t₁) :=
    (hW.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
      fun x => ⟨right_mem_Icc.2 hσt.le, mem_univ x⟩).continuous
  -- step 1: Duhamel, `W(σ) = 0`
  have hW0 : ∀ x, rfhtdLaplacianDefect g K f σ σ x = 0 := by
    intro x
    have hU0 : kernelEvolution g K σ f σ = f := funext (kernelEvolution_self g K σ f)
    simp only [rfhtdLaplacianDefect, hU0, kernelEvolution_self, sub_self]
  have hduh := heatKernelDuhamelL1 M g K a T p hg hK _ σ t₁ haσ hσt ht₁T hW
  simp only [hW0, abs_zero, ENNReal.ofReal_zero, lintegral_zero, zero_add] at hduh
  -- step 2: `□ W = 2 ⟨Ric, ∇²u⟩` inside
  have hbox := rfhtd_laplacianDefect_box hB hRF hJ hK hf haσ hσt ht₁T
  -- step 3: the two energies
  have hen := ricciFlowHeatHessianEnergy M g J K a T p hRF hJ hK f G₁ σ t₁ hf haσ hσt.le ht₁T
    hgrad
  set Er := (rfhtdRicciEnergy g K T p σ t₁).toReal
  set EU : ℝ≥0∞ := ∫⁻ t in Icc σ t₁, ∫⁻ x, ENNReal.ofReal
    (normSq0S (g t) x 2 (hessTensorAt (g t) (kernelEvolution g K σ f t) x))
    ∂conjugateKernelMeasure g K T p t with hEU
  set X : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal |rfhtdLaplacianDefect g K f σ t₁ x|
    ∂conjugateKernelMeasure g K T p t₁ with hX
  have hHU := RicciFlow.Geometry.Metric.Family.contMDiffOn_hessian_norm_sq g
    (uniqueDiffOn_Icc hσt) hgs hU
  have hsl : ∀ {Φ : ℝ × M → ℝ}, ContinuousOn Φ (Icc σ t₁ ×ˢ univ) → ∀ t ∈ Icc σ t₁,
      Continuous fun x => Φ (t, x) := fun hΦ t ht =>
    hΦ.comp_continuous (continuous_const.prodMk continuous_id) fun x => ⟨ht, mem_univ x⟩
  have hHUc : ∀ t ∈ Icc σ t₁, Continuous fun x =>
      normSq0S (g t) x 2 (hessTensorAt (g t) (kernelEvolution g K σ f t) x) := fun t ht =>
    hsl hHU.continuousOn t ht
  -- measurability of the Hessian energy of `u` in time
  have hmeas : AEMeasurable (fun t => ∫⁻ x, ENNReal.ofReal
      (normSq0S (g t) x 2 (hessTensorAt (g t) (kernelEvolution g K σ f t) x))
      ∂conjugateKernelMeasure g K T p t) (volume.restrict (Ioo σ t₁)) := by
    have hc := hK.continuousOn_conjugate_moving_integral hg (haσ.trans_lt (hσt.trans ht₁T))
      le_rfl p (J := Icc σ t₁) (fun r hr => ⟨haσ.trans hr.1, hr.2.trans ht₁T.le⟩)
      (fun t x => normSq0S (g t) x 2 (hessTensorAt (g t) (kernelEvolution g K σ f t) x))
      hHU.continuousOn
    have heq : ∀ t ∈ Icc σ t₁, ∫⁻ x, ENNReal.ofReal
        (normSq0S (g t) x 2 (hessTensorAt (g t) (kernelEvolution g K σ f t) x))
          ∂conjugateKernelMeasure g K T p t =
        ENNReal.ofReal (∫ x, normSq0S (g t) x 2
          (hessTensorAt (g t) (kernelEvolution g K σ f t) x)
          ∂conjugateKernelMeasure g K T p t) := by
      intro t ht
      have : IsProbabilityMeasure (conjugateKernelMeasure g K T p t) :=
        hK.isProbabilityMeasure_conjugate (haσ.trans ht.1) (ht.2.trans ht₁T.le) le_rfl p
      have hct := hHUc t ht
      rw [ofReal_integral_eq_lintegral_ofReal
        (hct.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (Eventually.of_forall fun x => normSq0S_nonneg _ _ _ _)]
    have hm : AEMeasurable (fun t => ENNReal.ofReal
        (∫ x, normSq0S (g t) x 2 (hessTensorAt (g t) (kernelEvolution g K σ f t) x)
          ∂conjugateKernelMeasure g K T p t)) (volume.restrict (Ioo σ t₁)) :=
      ENNReal.measurable_ofReal.comp_aemeasurable
        ((hc.mono Ioo_subset_Icc_self).aemeasurable measurableSet_Ioo)
    refine hm.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (heq t (Ioo_subset_Icc_self ht)).symm
  have hXμ : ∀ μ : ℝ, 0 < μ → X.toReal ≤ μ * Er + μ⁻¹ * (G₁ ^ 2 / 2) := by
    intro μ hμ
    have hle : X ≤ ENNReal.ofReal μ⁻¹ * EU +
        ENNReal.ofReal μ * rfhtdRicciEnergy g K T p σ t₁ := by
      refine hduh.trans ?_
      calc ∫⁻ r in Ioo σ t₁, ∫⁻ x, ENNReal.ofReal |deriv (fun q =>
              rfhtdLaplacianDefect g K f σ q x) r -
              sliceLaplacian g r (rfhtdLaplacianDefect g K f σ r) x|
              ∂conjugateKernelMeasure g K T p r
          ≤ ∫⁻ r in Ioo σ t₁, (ENNReal.ofReal μ⁻¹ * ∫⁻ x, ENNReal.ofReal
              (normSq0S (g r) x 2 (hessTensorAt (g r) (kernelEvolution g K σ f r) x))
              ∂conjugateKernelMeasure g K T p r +
            ENNReal.ofReal μ * rfhtdRicciDensity g K T p r) := by
            refine setLIntegral_mono' measurableSet_Ioo fun r hr => ?_
            have hrc : r ∈ Icc σ t₁ := Ioo_subset_Icc_self hr
            have hc1 := hHUc r hrc
            rw [rfhtdRicciDensity, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              ← lintegral_add_left (f := fun x => ENNReal.ofReal μ⁻¹ * ENNReal.ofReal
                (normSq0S (g r) x 2 (hessTensorAt (g r) (kernelEvolution g K σ f r) x)))
                ((ENNReal.measurable_ofReal.comp hc1.measurable).const_mul _)]
            refine lintegral_mono fun x => ?_
            rw [← ENNReal.ofReal_mul hμ.le, ← ENNReal.ofReal_mul (inv_nonneg.2 hμ.le),
              ← ENNReal.ofReal_add (mul_nonneg (inv_nonneg.2 hμ.le) (normSq0S_nonneg _ _ _ _))
                (mul_nonneg hμ.le (normSq0S_nonneg _ _ _ _))]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [hbox r hr x]
            have := rfhtd_abs_two_inner_le (g r) x (metricRicciAt (g r) x)
              (hessTensorAt (g r) (kernelEvolution g K σ f r) x) hμ
            linarith
        _ = ENNReal.ofReal μ⁻¹ * (∫⁻ r in Ioo σ t₁, ∫⁻ x, ENNReal.ofReal
              (normSq0S (g r) x 2 (hessTensorAt (g r) (kernelEvolution g K σ f r) x))
              ∂conjugateKernelMeasure g K T p r) +
            ENNReal.ofReal μ * (∫⁻ r in Ioo σ t₁, rfhtdRicciDensity g K T p r) := by
            rw [lintegral_add_left' (hmeas.const_mul _), lintegral_const_mul' _ _
              ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ ENNReal.ofReal μ⁻¹ * EU + ENNReal.ofReal μ * rfhtdRicciEnergy g K T p σ t₁ := by
            gcongr
            · exact lintegral_mono_set Ioo_subset_Icc_self
            · exact lintegral_mono_set Ioo_subset_Icc_self
    have hEUle : EU ≤ ENNReal.ofReal (G₁ ^ 2 / 2) := hen
    have hle' : X ≤ ENNReal.ofReal μ⁻¹ * ENNReal.ofReal (G₁ ^ 2 / 2) +
        ENNReal.ofReal μ * rfhtdRicciEnergy g K T p σ t₁ :=
      hle.trans (by gcongr)
    have hrhs : ENNReal.ofReal μ⁻¹ * ENNReal.ofReal (G₁ ^ 2 / 2) +
        ENNReal.ofReal μ * rfhtdRicciEnergy g K T p σ t₁ =
        ENNReal.ofReal (μ * Er + μ⁻¹ * (G₁ ^ 2 / 2)) := by
      rw [add_comm, ENNReal.ofReal_add (mul_nonneg hμ.le ENNReal.toReal_nonneg)
          (mul_nonneg (inv_nonneg.2 hμ.le) (by positivity)),
        ENNReal.ofReal_mul hμ.le, ENNReal.ofReal_mul (inv_nonneg.2 hμ.le),
        ENNReal.ofReal_toReal hfin]
    rw [hrhs] at hle'
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle'
    rwa [ENNReal.toReal_ofReal (add_nonneg (mul_nonneg hμ.le ENNReal.toReal_nonneg)
      (mul_nonneg (inv_nonneg.2 hμ.le) (by positivity)))] at this
  have hXb : X.toReal ≤ G₁ * Real.sqrt (2 * Er) := by
    refine (thm1550HHD_le_of_forall_pos ENNReal.toReal_nonneg (by positivity) hXμ).trans
      (le_of_eq ?_)
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) Er, Real.sqrt_div (sq_nonneg G₁) 2,
      Real.sqrt_sq hG₁]
    have h2p : 0 < Real.sqrt 2 := by positivity
    field_simp
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  -- step 4: `|∫ e W(t₁) dg| ≤ Λ ∫ |W(t₁)| dν_{t₁}`
  have hKint : Integrable (fun x => K p T x t₁ * |rfhtdLaplacianDefect g K f σ t₁ x|)
      (sliceVolume g t₁) :=
    hK.integrableEarlier t₁ T (haσ.trans hσt.le) ht₁T le_rfl p _ hWc.abs
  have hXeq : X.toReal = ∫ x, K p T x t₁ * |rfhtdLaplacianDefect g K f σ t₁ x|
      ∂sliceVolume g t₁ := by
    have hKpos : ∀ x, 0 < K p T x t₁ := fun x =>
      hK.positive t₁ T (haσ.trans hσt.le) ht₁T le_rfl p x
    have hKm : AEMeasurable (fun x => ENNReal.ofReal (K p T x t₁)) (sliceVolume g t₁) :=
      ENNReal.measurable_ofReal.comp_aemeasurable
        ((hK.integrableEarlier t₁ T (haσ.trans hσt.le) ht₁T le_rfl p (fun _ => 1)
          continuous_const).aemeasurable.congr (Eventually.of_forall fun x => mul_one _))
    have h1 : X = ENNReal.ofReal (∫ x, K p T x t₁ * |rfhtdLaplacianDefect g K f σ t₁ x|
        ∂sliceVolume g t₁) := by
      rw [ofReal_integral_eq_lintegral_ofReal hKint
        (Eventually.of_forall fun x => mul_nonneg (hKpos x).le (abs_nonneg _))]
      change ∫⁻ x, ENNReal.ofReal |rfhtdLaplacianDefect g K f σ t₁ x|
        ∂conjugateKernelMeasure g K T p t₁ = _
      rw [conjugateKernelMeasure_of_lt g K ht₁T p,
        lintegral_withDensity_eq_lintegral_mul₀ hKm
          (g := fun x => ENNReal.ofReal |rfhtdLaplacianDefect g K f σ t₁ x|)
          (ENNReal.measurable_ofReal.comp hWc.abs.measurable).aemeasurable]
      refine lintegral_congr fun x => ?_
      simp only [Pi.mul_apply]
      rw [ENNReal.ofReal_mul (hKpos x).le]
    rw [h1, ENNReal.toReal_ofReal (integral_nonneg fun x =>
      mul_nonneg (hKpos x).le (abs_nonneg _))]
  have hint2 : |∫ x, e x * rfhtdLaplacianDefect g K f σ t₁ x ∂sliceVolume g t₁| ≤
      Λ * X.toReal := by
    rw [hXeq, ← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hKint.const_mul Λ) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hdom x) (abs_nonneg _)
  calc _ ≤ Λ * X.toReal := hint2
    _ ≤ Λ * (G₁ * Real.sqrt (2 * Er)) := mul_le_mul_of_nonneg_left hXb hΛ
    _ = _ := by ring

/-- **`RicciFlowHeatLaplacianDefectBoundStatement` holds.** -/
theorem ricciFlowHeatLaplacianDefectBound : RicciFlowHeatLaplacianDefectBoundStatement.{u} E :=
  ricciFlowHeatLaplacianDefectBound_of_evolution ricciFlowLaplacianEvolution

end RicciFlow.Bamler.Structure

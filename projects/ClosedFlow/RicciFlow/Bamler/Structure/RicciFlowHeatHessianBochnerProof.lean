/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RicciFlowHeatHessianDefectProof
import RicciFlow.Geometry.Flow.RicciFlow.HeatGradientPairing

/-! # The polarized Bochner bound for the Hessian defect

Proof of the child `RicciFlowHeatHessianBochnerStatement` (`RicciFlowHeatHessianDefectProof.lean`)
of Bamler III, arXiv:2009.03243v2, Theorem 15.50 (TeX lines 5367–5378:
`□ (∇y · ∇u'') = -2 ∇²y · ∇²u''`). With `F = A - B`, `A = ⟨∇y, ∇U⟩`, `U = P_{t₀,·} f`:

* `□A = -2 ⟨∇²y, ∇²U⟩` at interior times (`heat_gradient_pairing_evolution`, the polarized
  Bochner identity with the Ricci-flow metric derivative cancelling the Ricci term);
* `□B = 0`, since `B` is the kernel evolution of `⟨∇y_{t₀}, ∇f⟩` (`solvesContinuousData`);
* `2 |⟨a, b⟩| ≤ μ |a|² + μ⁻¹ |b|²` (`two_inner0S_le` applied to `μ a` and `b`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `|2 ⟨a, b⟩| ≤ μ |a|² + μ⁻¹ |b|²` for `μ > 0`, in a tensor fiber. -/
private theorem rfhhBochner_abs_two_inner_le {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (x : M) (a b : Tensor0SSpace 2 𝓘(ℝ, E) x) {μ : ℝ} (hμ : 0 < μ) :
    |-2 * inner0S g x 2 a b| ≤ μ * normSq0S g x 2 a + μ⁻¹ * normSq0S g x 2 b := by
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
  exact abs_le.mpr ⟨by linarith only [h1], by linarith only [h2]⟩

/-- **`RicciFlowHeatHessianBochnerStatement` holds.** -/
theorem ricciFlowHeatHessianBochner : RicciFlowHeatHessianBochnerStatement.{u} E := by
  intro _ M _ _ _ _ _ g J K a T hRF hJ hK y f t₀ t₁ hy hyh hf hat₀ h01 ht₁T r hr μ hμ x
  have hg : MetricFamilyLocallySmoothOn g a T := thm1550HHD_metricSmooth hRF hJ
  have ht₀ : t₀ ∈ Ico a T := ⟨hat₀, h01.trans ht₁T⟩
  have hrc : r ∈ Icc t₀ t₁ := Ioo_subset_Icc_self hr
  have hrT : r ∈ Ioo t₀ T := ⟨hr.1, hr.2.trans ht₁T⟩
  have hsub : Icc t₀ t₁ ×ˢ (univ : Set M) ⊆ Icc t₀ T ×ˢ univ :=
    prod_mono (Icc_subset_Icc_right ht₁T.le) subset_rfl
  have hIo : Ioo t₀ t₁ ×ˢ (univ : Set M) ⊆ Icc t₀ t₁ ×ˢ univ :=
    prod_mono Ioo_subset_Icc_self subset_rfl
  have hslice : ∀ {u : ℝ → M → ℝ} {q : ℝ}, q ∈ Icc t₀ t₁ →
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) (Icc t₀ t₁ ×ˢ univ) →
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (u q) := fun hq hu =>
    hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) fun z => ⟨hq, mem_univ z⟩
  have hU := (hK.smoothInitial t₀ ht₀ f hf).mono hsub
  have hIn : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (thm1550HHDInitial g y f t₀) :=
    thm1550HHD_contMDiff_inner_grad (g t₀) (hslice (left_mem_Icc.2 h01.le) hy) hf
  have hB := (hK.smoothInitial t₀ ht₀ _ hIn).mono hsub
  -- the Ricci flow as a solution on `[t₀, t₁]`
  let D := DifferentialGeometry.Geometry.Curvature.RealTimeInterval.closed t₀ t₁ h01.le
  let S : DifferentialGeometry.PDE.RicciFlow.SolutionOn (I := 𝓘(ℝ, E)) (M := M) D :=
    { base := { metric := g } }
  have hS : DifferentialGeometry.PDE.RicciFlow.IsSolutionOn S :=
    (hRF.mono (fun q (hq : q ∈ Icc t₀ t₁) => hJ ⟨hat₀.trans hq.1, hq.2.trans ht₁T.le⟩)).isSolutionOn
      (D := D) (uniqueDiffOn_Icc h01)
  -- the heat equations at the interior time `r`
  have hheat_y : ∀ z, HasDerivAt (fun q => y q z) (sliceLaplacian g r (y r) z) r := fun z =>
    (hyh r hrc z).hasDerivAt (Icc_mem_nhds hr.1 hr.2)
  have hheat_U : ∀ z, HasDerivAt (fun q => kernelEvolution g K t₀ f q z)
      (sliceLaplacian g r (kernelEvolution g K t₀ f r) z) r :=
    (hK.solvesContinuousData t₀ ht₀ f hf.continuous).equation r hrT
  have hheat_B := (hK.solvesContinuousData t₀ ht₀ _ hIn.continuous).equation r hrT x
  -- `□A = -2 ⟨∇²y, ∇²U⟩`
  have hpair : deriv (fun q => thm1550HHDMixed g K y f t₀ q x) r -
      sliceLaplacian g r (thm1550HHDMixed g K y f t₀ r) x =
      -2 * inner0S (g r) x 2 (hessTensorAt (g r) (y r) x)
        (hessTensorAt (g r) (kernelEvolution g K t₀ f r) x) :=
    DifferentialGeometry.PDE.RicciFlow.heat_gradient_pairing_evolution S hS hg hat₀ ht₁T.le
      (fun q hq => hq) y (kernelEvolution g K t₀ f) (hy.mono hIo) (hU.mono hIo) hr
      hheat_y hheat_U x
  -- differentiability of `A` in time
  have hgs := hg.contMDiffOn.mono (fun z (hz : z ∈ Icc t₀ t₁ ×ˢ (univ : Set M)) =>
    (⟨⟨hat₀.trans hz.1.1, hz.1.2.trans ht₁T.le⟩, hz.2⟩ : z ∈ Icc a T ×ˢ (univ : Set M)))
  have hA := gradient_pairing_contMDiffOn_family g hgs y (kernelEvolution g K t₀ f) hy hU
  have hAd : DifferentiableAt ℝ (fun q => thm1550HHDMixed g K y f t₀ q x) r := by
    have hc : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun q => thm1550HHDMixed g K y f t₀ q x)
        (Icc t₀ t₁) :=
      hA.comp (contMDiffOn_id.prodMk contMDiffOn_const) (fun q hq => ⟨hq, mem_univ x⟩)
    exact (hc.contDiffOn.contDiffAt (Icc_mem_nhds hr.1 hr.2)).differentiableAt (by simp)
  have hderiv : deriv (fun q => thm1550HHDDefect g K y f t₀ q x) r =
      deriv (fun q => thm1550HHDMixed g K y f t₀ q x) r -
        sliceLaplacian g r (kernelEvolution g K t₀ (thm1550HHDInitial g y f t₀) r) x :=
    (hAd.hasDerivAt.sub hheat_B).deriv
  -- linearity of the Laplacian
  have hAr : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (thm1550HHDMixed g K y f t₀ r) :=
    thm1550HHD_contMDiff_inner_grad (g r) (hslice hrc hy) (hslice hrc hU)
  have hBr := hslice hrc hB
  have hlap : sliceLaplacian g r (thm1550HHDDefect g K y f t₀ r) x =
      sliceLaplacian g r (thm1550HHDMixed g K y f t₀ r) x -
        sliceLaplacian g r (kernelEvolution g K t₀ (thm1550HHDInitial g y f t₀) r) x :=
    laplacian_sub (LeviCivita (g r)) (g r) (hAr.mdifferentiable (by simp))
      (hBr.mdifferentiable (by simp)) (gradientFun_mdiffAt (g r) hAr x)
      (gradientFun_mdiffAt (g r) hBr x)
  have hbox : deriv (fun q => thm1550HHDDefect g K y f t₀ q x) r -
      sliceLaplacian g r (thm1550HHDDefect g K y f t₀ r) x =
      -2 * inner0S (g r) x 2 (hessTensorAt (g r) (y r) x)
        (hessTensorAt (g r) (kernelEvolution g K t₀ f r) x) := by
    rw [hderiv, hlap, ← hpair]
    ring
  rw [hbox]
  exact rfhhBochner_abs_two_inner_le (g r) x _ _ hμ

end RicciFlow.Bamler.Structure

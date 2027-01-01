/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.KernelPotentialDifferenceMoments
import RicciFlow.Analysis.Heat.Evolving.MomentMeasureTransfer
import RicciFlow.Analysis.Heat.Evolving.MomentComparison
import RicciFlow.Geometry.Operator.Gradient.FamilyContinuity

/-! # The actual two-pole fourth gradient moment under measure transfer -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual measure domination and the original weighted fourth-gradient
moments control the actual potential-difference fourth-gradient moment.
No flow equation, connectedness or positive dimension is needed here. -/
theorem kernelPotentialDifference_gradient_four_integrable_and_le_of_measure_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b s d T U A B C α : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hdU : d < U)
    (hTb : T ≤ b) (hUb : U ≤ b) (hC : 0 ≤ C) (r : ℝ) (p q : M)
    (hmeasure : ∀ t ∈ Icc s d, conjugateKernelMeasure g K T p t ≤ ENNReal.ofReal C •
      (conjugateKernelMeasure g K U q t).withDensity
        (fun x => ENNReal.ofReal (Real.exp (α * kernelPotential g K t U q x))))
    (hA : (∫ t in s..d, ∫ x, (U - t) ^ 4 *
      (normGradSqFun (g t) (kernelPotential g K t U q) x) ^ 2 *
        Real.exp (α * kernelPotential g K t U q x) ∂conjugateKernelMeasure g K U q t) ≤ A)
    (hB : (∫ t in s..d, ∫ x, (T - t) ^ 4 *
      (normGradSqFun (g t) (kernelPotential g K t T p) x) ^ 2
        ∂conjugateKernelMeasure g K T p t) ≤ B) :
    let u := kernelPotentialDifference g K T U r p q
    let F := fun t => ∫ x, (normGradSqFun (g t) (u t) x) ^ 2
      ∂conjugateKernelMeasure g K T p t
    IntegrableOn F (Icc s d) ∧ (∫ t in s..d, F t) ≤ 8 * (C * A + B) := by
  dsimp only
  let u := kernelPotentialDifference g K T U r p q
  let FU := fun t x => (U - t) ^ 4 * (normGradSqFun (g t) (kernelPotential g K t U q) x) ^ 2
  let FT := fun t x => (T - t) ^ 4 * (normGradSqFun (g t) (kernelPotential g K t T p) x) ^ 2
  let F := fun t x => (normGradSqFun (g t) (u t) x) ^ 2
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hfT : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun z : ℝ × M => kernelPotential g K z.1 T p z.2) (Icc s d ×ˢ univ) :=
    (kernelPotential_contMDiffOn_earlier hK hTb p).mono
      (fun z hz => ⟨⟨has.trans hz.1.1, hz.1.2.trans_lt hdT⟩, hz.2⟩)
  have hfU : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun z : ℝ × M => kernelPotential g K z.1 U q z.2) (Icc s d ×ˢ univ) :=
    (kernelPotential_contMDiffOn_earlier hK hUb q).mono
      (fun z hz => ⟨⟨has.trans hz.1.1, hz.1.2.trans_lt hdU⟩, hz.2⟩)
  have hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u)
      (Icc s d ×ˢ univ) := (kernelPotentialDifference_contMDiffOn hK hTb hUb r p q).mono
    (fun z hz => ⟨⟨has.trans hz.1.1,
      lt_min (hz.1.2.trans_lt hdT) (hz.1.2.trans_lt hdU)⟩, hz.2⟩)
  have hFc : ContinuousOn (Function.uncurry F) (Icc s d ×ˢ univ) :=
    (gradient_norm_sq_continuousOn_family g hmetric u hu).pow 2
  have hFUc : ContinuousOn (Function.uncurry FU) (Icc s d ×ˢ univ) :=
    ((continuousOn_const.sub continuousOn_fst).pow 4).mul
      ((gradient_norm_sq_continuousOn_family g hmetric
        (fun t => kernelPotential g K t U q) hfU).pow 2)
  have hFTc : ContinuousOn (Function.uncurry FT) (Icc s d ×ˢ univ) :=
    ((continuousOn_const.sub continuousOn_fst).pow 4).mul
      ((gradient_norm_sq_continuousOn_family g hmetric
        (fun t => kernelPotential g K t T p) hfT).pow 2)
  have hFi := (hK.continuousOn_conjugate_moving_integral hg
    (has.trans_lt (hsd.trans_lt hdT)) hTb p htime F hFc).integrableOn_Icc (μ := volume)
  have hb := moving_integral_le_const_mul_add hK hg has hsd hdT hTb p F FU FT
    hFc hFUc hFTc 8 (fun t ht x => normGradSq_kernelPotentialDifference_sq_le hK
      (has.trans ht.1) (ht.2.trans_lt hdT) (ht.2.trans_lt hdU) hTb hUb r p q x)
  have hcross := moving_integral_integrable_and_le_of_measure_le hK hg has hsd hdT hdU
    hTb hUb p q FU (fun t x => Real.exp (α * kernelPotential g K t U q x)) hFUc
    (Real.continuous_exp.comp_continuousOn (hfU.continuousOn.const_mul α))
    (fun t _ x => mul_nonneg (by positivity) (sq_nonneg _))
    (fun _ _ _ => (Real.exp_pos _).le) hC hmeasure
  have hcross' : (∫ t in s..d, ∫ x, FU t x ∂conjugateKernelMeasure g K T p t) ≤ C * A := by
    have hh := hcross.2.2
    simp_rw [mul_comm (Real.exp _) (FU _ _)] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hA hC)
  exact ⟨hFi, hb.trans
    (mul_le_mul_of_nonneg_left (add_le_add hcross' hB) (by norm_num))⟩

end RicciFlow.Bamler.Entropy

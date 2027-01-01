/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.KernelPotentialDifferenceHessian
import RicciFlow.Bamler.Entropy.PointedSolitonDefect
import RicciFlow.Analysis.Heat.Evolving.MomentMeasureTransfer
import RicciFlow.Geometry.Flow.RicciFlow.HessianEnergy

/-! # The integrated actual potential-difference Hessian bound -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual weighted measure domination transfers the later soliton defect
in the Hessian estimate. The Ricci remainder keeps its exact squared time
gap; no almost-static or small-gap conclusion is presumed. -/
theorem kernelPotentialDifference_hessian_integrable_and_le_of_measure_le
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {K : KernelFunction M} {a b s d T U C α : ℝ}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hdU : d < U)
    (hTb : T ≤ b) (hUb : U ≤ b) (hcarrier : Icc s d ⊆ J.carrier)
    (hC : 0 ≤ C) (r : ℝ) (p q : M)
    (hmeasure : ∀ t ∈ Icc s d, conjugateKernelMeasure S.family.metric K T p t ≤
      ENNReal.ofReal C • (conjugateKernelMeasure S.family.metric K U q t).withDensity
        (fun x => ENNReal.ofReal (Real.exp (α * kernelPotential S.family.metric K t U q x)))) :
    let g := S.family.metric
    let H := fun t => ∫ x, normSq0S (g t) x 2
      (hessTensorAt (g t) (kernelPotentialDifference g K T U r p q t) x)
        ∂conjugateKernelMeasure g K T p t
    IntegrableOn H (Icc s d) ∧ (∫ t in s..d, H t) ≤
      4 * C * (∫ t in s..d, ∫ x, (U - t) ^ 2 * kernelSolitonDefectSq g K t U q x *
        Real.exp (α * kernelPotential g K t U q x) ∂conjugateKernelMeasure g K U q t) +
      4 * (∫ t in s..d, ∫ x, (T - t) ^ 2 * kernelSolitonDefectSq g K t T p x
        ∂conjugateKernelMeasure g K T p t) +
      2 * (T - U) ^ 2 * (∫ t in s..d, ∫ x, normSq0S (g t) x 2 (metricRicciAt (g t) x)
        ∂conjugateKernelMeasure g K T p t) := by
  dsimp only
  rcases hsd.eq_or_lt with rfl | hsd'
  · constructor
    · simp only [Icc_self]
      exact integrableOn_singleton (hx := by rw [Real.volume_singleton]; exact ENNReal.zero_lt_top)
    · simp only [intervalIntegral.integral_same, mul_zero, add_zero, le_refl]
  let g := S.family.metric
  let ν := fun t => conjugateKernelMeasure g K T p t
  let u := kernelPotentialDifference g K T U r p q
  let H := fun t x => normSq0S (g t) x 2 (hessTensorAt (g t) (u t) x)
  let Q := fun t x => (U - t) ^ 2 * kernelSolitonDefectSq g K t U q x
  let P := fun t x => (T - t) ^ 2 * kernelSolitonDefectSq g K t T p x
  let R := fun t x => normSq0S (g t) x 2 (metricRicciAt (g t) x)
  let e := fun t x => Real.exp (α * kernelPotential g K t U q x)
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hu := (kernelPotentialDifference_contMDiffOn hK hTb hUb r p q).mono
    (prod_mono (show Icc s d ⊆ Ico a (min T U) from fun t ht =>
      ⟨has.trans ht.1, lt_min (ht.2.trans_lt hdT) (ht.2.trans_lt hdU)⟩) Subset.rfl)
  have hHc : ContinuousOn (Function.uncurry H) (Icc s d ×ˢ univ) :=
    hessTensorAt_normSq_family_continuousOn g (uniqueDiffOn_Icc hsd') hmetric
      (hS.smoothMetric.metricTensor_cont.mono hcarrier) u hu
  have hQc : ContinuousOn (Function.uncurry Q) (Icc s d ×ˢ univ) :=
    (continuousOn_const.sub continuousOn_fst).pow 2 |>.mul
      (kernelSolitonDefectSq_continuousOn S hS hK hg has hsd' hdU hUb hcarrier q)
  have hPc : ContinuousOn (Function.uncurry P) (Icc s d ×ˢ univ) :=
    (continuousOn_const.sub continuousOn_fst).pow 2 |>.mul
      (kernelSolitonDefectSq_continuousOn S hS hK hg has hsd' hdT hTb hcarrier p)
  have hRic : tensor0SFamilyContinuousOnSet 2 (Icc s d)
      (fun t x => metricRicciAt (g t) x) := by
    simpa only [g, SolutionOn.family_metric, SolutionOn.ricci,
      SolutionFamily.ricci_apply, SolutionFamily.ricciAt,
      SolutionOn.family] using hS.ricciCont.mono hcarrier
  have hRc : ContinuousOn (Function.uncurry R) (Icc s d ×ˢ univ) :=
    continuousOn_normSq0S_family g (fun t x => metricRicciAt (g t) x)
      (hS.smoothMetric.metricTensor_cont.mono hcarrier) hRic
  have hpotential : ContinuousOn
      (fun z : ℝ × M => kernelPotential g K z.1 U q z.2) (Icc s d ×ˢ univ) :=
    (kernelPotential_contMDiffOn_earlier hK hUb q).continuousOn.mono
      (fun z hz => ⟨⟨has.trans hz.1.1, hz.1.2.trans_lt hdU⟩, hz.2⟩)
  have hec : ContinuousOn (Function.uncurry e) (Icc s d ×ˢ univ) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hpotential)
  have hcross := (moving_integral_integrable_and_le_of_measure_le hK hg has hsd
    hdT hdU hTb hUb p q Q e hQc hec
    (fun t _ x => mul_nonneg (sq_nonneg _) (kernelSolitonDefectSq_nonneg _ _ _ _ _ _))
    (fun t _ x => (Real.exp_pos _).le) hC hmeasure).2.2
  have hc (F : ℝ → M → ℝ)
      (hF : ContinuousOn (Function.uncurry F) (Icc s d ×ˢ univ)) :=
    hK.continuousOn_conjugate_moving_integral hg (has.trans_lt (hsd'.trans hdT))
      hTb p htime F hF
  have hi (F : ℝ → M → ℝ)
      (hF : ContinuousOn (Function.uncurry F) (Icc s d ×ˢ univ)) :
      IntervalIntegrable (fun t => ∫ x, F t x ∂ν t) volume s d :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hsd] using hc F hF)
  have hp (t : ℝ) (ht : t ∈ Icc s d) :
      (∫ x, H t x ∂ν t) ≤ 4 * (∫ x, Q t x ∂ν t) +
        4 * (∫ x, P t x ∂ν t) + 2 * (T - U) ^ 2 * ∫ x, R t x ∂ν t := by
    let : IsProbabilityMeasure (ν t) :=
      hK.isProbabilityMeasure_conjugate (has.trans ht.1) (ht.2.trans hdT.le) hTb p
    have hsi (F : ℝ → M → ℝ)
        (hF : ContinuousOn (Function.uncurry F) (Icc s d ×ˢ univ)) :
        Integrable (F t) (ν t) :=
      (continuousOn_univ.mp (hF.uncurry_left t ht)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hb := integral_mono (hsi H hHc)
      ((((hsi Q hQc).const_mul 4).add ((hsi P hPc).const_mul 4)).add
        ((hsi R hRc).const_mul (2 * (T - U) ^ 2)))
      (fun x => by
        change H t x ≤ 4 * Q t x + 4 * P t x + 2 * (T - U) ^ 2 * R t x
        simpa only [H, Q, P, R, u, g, kernelSolitonDefectSq, mul_assoc] using
          normSq_hessTensorAt_kernelPotentialDifference_le hK (has.trans ht.1)
            (ht.2.trans_lt hdT) (ht.2.trans_lt hdU) hTb hUb r p q x)
    change (∫ x, H t x ∂ν t) ≤ ∫ x,
      (4 * Q t x + 4 * P t x) + (2 * (T - U) ^ 2) * R t x ∂ν t at hb
    have hsum : Integrable (fun x => 4 * Q t x + 4 * P t x) (ν t) :=
      ((hsi Q hQc).const_mul 4).add ((hsi P hPc).const_mul 4)
    rwa [integral_add hsum ((hsi R hRc).const_mul (2 * (T - U) ^ 2)),
      integral_add ((hsi Q hQc).const_mul 4) ((hsi P hPc).const_mul 4),
      integral_const_mul 4 (Q t), integral_const_mul 4 (P t),
      integral_const_mul (2 * (T - U) ^ 2) (R t)] at hb
  have hb := intervalIntegral.integral_mono_on hsd (hi H hHc)
    ((((hi Q hQc).const_mul 4).add ((hi P hPc).const_mul 4)).add
      ((hi R hRc).const_mul (2 * (T - U) ^ 2))) hp
  have hsum : IntervalIntegrable
      (fun t => 4 * (∫ x, Q t x ∂ν t) + 4 * ∫ x, P t x ∂ν t) volume s d :=
    ((hi Q hQc).const_mul 4).add ((hi P hPc).const_mul 4)
  rw [intervalIntegral.integral_add hsum ((hi R hRc).const_mul (2 * (T - U) ^ 2)),
    intervalIntegral.integral_add ((hi Q hQc).const_mul 4) ((hi P hPc).const_mul 4),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hb
  refine ⟨(hc H hHc).integrableOn_Icc, hb.trans ?_⟩
  have hb4 : 4 * (∫ t in s..d, ∫ x, Q t x ∂ν t) ≤
      4 * C * ∫ t in s..d, ∫ x, Q t x * e t x ∂conjugateKernelMeasure g K U q t := by
    simpa only [mul_assoc, mul_left_comm, mul_comm] using
      mul_le_mul_of_nonneg_left hcross (by norm_num : (0 : ℝ) ≤ 4)
  exact add_le_add (add_le_add hb4 (le_refl _)) (le_refl _)

end RicciFlow.Bamler.Entropy

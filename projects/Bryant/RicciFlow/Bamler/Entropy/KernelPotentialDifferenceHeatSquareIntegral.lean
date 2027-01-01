/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.KernelPotentialDifferenceHeat
import RicciFlow.Bamler.Entropy.PointedScalarSolitonRegularity
import RicciFlow.Analysis.Heat.Evolving.MomentMeasureTransfer
import RicciFlow.Analysis.Heat.Evolving.MomentComparison

/-! # The actual potential-difference heat-residual second moment -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A genuine measure comparison and the two centered-bracket second moments
control the ordinary heat-residual second moment of the actual potential-difference test.
All time integrability is derived on the original closed band. -/
theorem kernelPotentialDifference_heat_sq_time_integrable_and_le_of_measure_le
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {K : KernelFunction M} {a b s d T U A B C α : ℝ}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (has : a ≤ s) (hsd : s ≤ d)
    (hdT : d < T) (hdU : d < U) (hTb : T ≤ b) (hUb : U ≤ b)
    (hC : 0 ≤ C) (r : ℝ) (p q : M)
    (hmeasure : ∀ t ∈ Icc s d,
      conjugateKernelMeasure S.family.metric K T p t ≤ ENNReal.ofReal C •
        (conjugateKernelMeasure S.family.metric K U q t).withDensity
          (fun x => ENNReal.ofReal (Real.exp (α * kernelPotential S.family.metric K t U q x)))) :
    let g := S.family.metric
    let u := kernelPotentialDifference g K T U r p q
    let V := fun t x => perelmanDifferentialBracket (g t) (U - t)
      (kernelPotential g K t U q) x - pointedNashEntropy g K (U - r ^ 2) U q
    let W := fun t x => perelmanDifferentialBracket (g t) (T - t)
      (kernelPotential g K t T p) x - pointedNashEntropy g K (T - r ^ 2) T p
    (∫ t in s..d, ∫ x, (V t x) ^ 2 * Real.exp (α * kernelPotential g K t U q x)
      ∂conjugateKernelMeasure g K U q t) ≤ A →
    (∫ t in s..d, ∫ x, (W t x) ^ 2 ∂conjugateKernelMeasure g K T p t) ≤ B →
    let R := fun t => ∫ x, (deriv (fun z => u z x) t -
      laplacian (LeviCivita (g t)) (g t) (u t) x) ^ 2 ∂conjugateKernelMeasure g K T p t
    IntegrableOn R (Icc s d) ∧ (∫ t in s..d, R t) ≤ 2 * (C * A + B) := by
  dsimp only
  intro hA hB
  let g := S.family.metric
  let u := kernelPotentialDifference g K T U r p q
  let ν := fun t => conjugateKernelMeasure g K T p t
  let V := fun t x => perelmanDifferentialBracket (g t) (U - t)
    (kernelPotential g K t U q) x - pointedNashEntropy g K (U - r ^ 2) U q
  let W := fun t x => perelmanDifferentialBracket (g t) (T - t)
    (kernelPotential g K t T p) x - pointedNashEntropy g K (T - r ^ 2) T p
  let F := fun t x => (-V t x + W t x) ^ 2
  let R := fun t => ∫ x, (deriv (fun z => u z x) t -
    laplacian (LeviCivita (g t)) (g t) (u t) x) ^ 2 ∂ν t
  have htimeT : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have haT := has.trans_lt (hsd.trans_lt hdT)
  have hVc : ContinuousOn (Function.uncurry V) (Icc s d ×ˢ univ) :=
    (kernelPotential_bracket_contMDiffOn_closed_band hK hg has hdU hUb q).continuousOn.sub
      continuousOn_const
  have hWc : ContinuousOn (Function.uncurry W) (Icc s d ×ˢ univ) :=
    (kernelPotential_bracket_contMDiffOn_closed_band hK hg has hdT hTb p).continuousOn.sub
      continuousOn_const
  have hFc : ContinuousOn (Function.uncurry F) (Icc s d ×ˢ univ) :=
    (hVc.neg.add hWc).pow 2
  have hpotential : ContinuousOn
      (fun z : ℝ × M => kernelPotential g K z.1 U q z.2) (Icc s d ×ˢ univ) :=
    (kernelPotential_contMDiffOn_earlier hK hUb q).continuousOn.mono
      (fun z hz => ⟨⟨has.trans hz.1.1, hz.1.2.trans_lt hdU⟩, hz.2⟩)
  have hRiC := hK.continuousOn_conjugate_moving_integral hg haT hTb p htimeT F hFc
  have heq : (fun t => ∫ x, F t x ∂ν t) =ᵐ[volume.restrict (Icc s d)] R := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    apply integral_congr_ae
    filter_upwards with x
    have he := kernelPotentialDifference_heat_eq_centered_brackets S hS hK hg hflow
      ⟨has.trans_lt ht.1, lt_min (ht.2.trans hdT) (ht.2.trans hdU)⟩ hTb hUb r p q x
    exact congrArg (fun z : ℝ => z ^ 2) he.symm
  have hRint : (∫ t in s..d, ∫ x, F t x ∂ν t) = ∫ t in s..d, R t := by
    simp only [intervalIntegral.integral_of_le hsd, ← integral_Icc_eq_integral_Ioc]
    exact integral_congr_ae heq
  have hV2c : ContinuousOn (Function.uncurry (fun t x => (V t x) ^ 2))
      (Icc s d ×ˢ univ) := by
    change ContinuousOn (fun z : ℝ × M => (V z.1 z.2) ^ 2) (Icc s d ×ˢ univ)
    exact hVc.pow 2
  have hW2c : ContinuousOn (Function.uncurry (fun t x => (W t x) ^ 2))
      (Icc s d ×ˢ univ) := by
    change ContinuousOn (fun z : ℝ × M => (W z.1 z.2) ^ 2) (Icc s d ×ˢ univ)
    exact hWc.pow 2
  have hb := moving_integral_le_const_mul_add hK hg has hsd hdT hTb p F
    (fun t x => (V t x) ^ 2) (fun t x => (W t x) ^ 2) hFc
    hV2c
    hW2c 2
    (fun t _ x => by simpa only [neg_sq] using add_sq_le (a := -V t x) (b := W t x))
  rw [hRint] at hb
  have hcross := moving_integral_integrable_and_le_of_measure_le hK hg has hsd hdT hdU
    hTb hUb p q (fun t x => (V t x) ^ 2)
    (fun t x => Real.exp (α * kernelPotential g K t U q x))
    hV2c
    (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hpotential))
    (fun _ _ _ => sq_nonneg _) (fun _ _ _ => (Real.exp_pos _).le) hC hmeasure
  have hcross' : (∫ t in s..d, ∫ x, (V t x) ^ 2 ∂ν t) ≤ C * A := by
    have hh := hcross.2.2
    simp_rw [mul_comm (Real.exp _) ((V _ _) ^ 2)] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hA hC)
  exact ⟨hRiC.integrableOn_Icc.congr heq,
    hb.trans (mul_le_mul_of_nonneg_left (add_le_add hcross' hB) (by norm_num))⟩

end RicciFlow.Bamler.Entropy

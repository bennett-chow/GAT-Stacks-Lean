/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.PotentialDifferenceHessianError
import RicciFlow.Bamler.Structure.PotentialDifferenceHessianThreshold
import RicciFlow.Bamler.Structure.SelfsimilarRicciEnergy
import RicciFlow.Bamler.Structure.AlmostStaticSubband
import RicciFlow.Bamler.Structure.TwoPoleAlmostStatic

/-! # Small actual Hessian energy from the original two-pole data -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The small-gap and almost-static alternatives close the entire actual
potential-difference Hessian budget on the target band. The positive
threshold depends only on numerical data and the requested error. -/
theorem IsAlmostSelfsimilar.kernelPotentialDifference_hessian_small_on_long_band
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T U δ Y D β θ L w ζ : ℝ} {p q : M}
    (h : IsAlmostSelfsimilar S K T δ 1 p) (hsecond : IsAlmostSelfsimilar S K U δ 1 q)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (ha : a ≤ splittingStart T δ 1) (hTb : T ≤ b) (hUb : U ≤ b)
    (hβ : 0 < β) (hθ : 0 < θ) (hζ : 0 < ζ) (hlength : θ ≤ L) (horder : T ≤ U)
    (hsmall : δ ≤ potentialDifferenceHessianThreshold (Module.finrank ℝ E) Y D β θ L ζ)
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - 1) T p)
    (hanchorU : -Y ≤ pointedNashEntropy S.base.metric K (U - 1) U q)
    (hsep : |T - U| ≤ β⁻¹) (hw : w ∈ Icc (T - β⁻¹) T) :
    let hδcap := hsmall.trans
      (potentialDifferenceHessianThreshold_spec (Module.finrank ℝ E) Y D L hβ hθ hζ).2.1
    let hδtransfer := hδcap.trans (min_le_left _ _)
    let hδtr := hδtransfer.trans (min_le_left _ _)
    let hδβ := (hδtr.trans (min_le_left _ _)).trans
      (crossPoleTransferThreshold_pos_le (Module.finrank ℝ E) (Y + 1) D hβ hθ).2.1
    let hw' := distanceExpansion_initial_time_valid hβ h.epsilon_pos hδβ ha
      (by simpa only [one_pow, mul_one] using hsep)
      (by simpa only [min_eq_left horder, one_pow, mul_one] using hw)
    (riemannianWassersteinOne (S.base.metric w)
      (conjugateKernelProbability S.base.metric K hK hw'.1 hw'.2.1 hTb p)
      (conjugateKernelProbability S.base.metric K hK hw'.1 hw'.2.2 hUb q)).toReal ≤ D →
    let g := S.base.metric
    let u := kernelPotentialDifference g K T U 1 p q
    let H := fun t => ∫ x, normSq0S (g t) x 2 (hessTensorAt (g t) (u t) x)
      ∂conjugateKernelMeasure g K T p t
    IntegrableOn H (Icc (T - L) (T - θ)) ∧
      (∫ t in (T - L)..(T - θ), H t) ≤
        ζ := by
  dsimp only
  intro hD
  let n := Module.finrank ℝ E
  let η := twoPoleInnerBand θ L β⁻¹
  let B := ((n : ℝ) / (2 * θ) + 1) / 2
  let κ := potentialDifferenceRicciGapCutoff β B ζ
  let e := potentialDifferenceStaticTolerance θ L β ζ
  let R := fun t => ∫ x, normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x)
    ∂conjugateKernelMeasure S.base.metric K T p t
  let ER := ∫ t in (T - L)..(T - θ), R t
  have hs := potentialDifferenceHessianThreshold_spec n Y D L hβ hθ hζ
  have hδcap := hsmall.trans hs.2.1
  have hδtransfer : δ ≤ potentialDifferenceTransferThreshold n Y D β θ L :=
    hδcap.trans (min_le_left _ _)
  have hδe : δ ≤ e := (hδcap.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hδstatic : δ ≤ twoPoleAlmostStaticThreshold n Y D κ e :=
    (hδcap.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hnoise := hs.2.2 δ ⟨h.epsilon_pos, hsmall⟩
  have hκ := potentialDifferenceRicciGapCutoff_spec hβ hζ B
  have he := potentialDifferenceStaticTolerance_spec hθ hζ L β
  have hη := twoPoleInnerBand_spec hθ L β⁻¹
  have hδη : δ ≤ η / 2 := hδtransfer.trans (min_le_right _ _)
  have hδε : δ ≤ η := hδη.trans (by linarith only [hη.1.1])
  have hgap : U - T ≤ β⁻¹ := by linarith only [(abs_le.mp hsep).1]
  have hgap0 : 0 ≤ U - T := sub_nonneg.mpr horder
  have hbands := two_pole_long_band_subset_inner_bands (L := L) hθ horder hgap
  have hsd : T - L ≤ T - θ := sub_le_sub_left hlength T
  have hflowT : Ioo a T ⊆ J.regular := fun t ht => hflow ⟨ht.1, ht.2.trans_le hTb⟩
  have hcarrierT : Icc a T ⊆ J.carrier := fun t ht => hcarrier ⟨ht.1, ht.2.trans hTb⟩
  have haη : a ≤ splittingStart T η 1 :=
    ha.trans (sub_le_sub_left (mul_le_mul_of_nonneg_right
      (inv_anti₀ h.epsilon_pos hδε) (sq_nonneg (1 : ℝ))) T)
  have hRic := (h.mono hδε hη.1.2).ricci_energy_on_subband_le hS hK hg haη hTb
    hflowT hcarrierT (NeZero.pos _) hsd hbands.1
  simp only [inv_one, one_pow, mul_one, sub_sub_cancel] at hRic
  have hB : ER ≤ B := hRic.2.trans (by dsimp only [B, n]; linarith only [hη.1.2])
  have hER : 0 ≤ ER := intervalIntegral.integral_nonneg hsd
    (fun t _ => integral_nonneg (fun x => normSq0S_nonneg _ _ _ _))
  have hrem : 2 * (T - U) ^ 2 * ER ≤ ζ / 2 := by
    by_cases hsmallgap : U - T ≤ κ
    · have hsq : (T - U) ^ 2 ≤ κ ^ 2 := by
        have hm := mul_self_le_mul_self hgap0 hsmallgap
        nlinarith only [hm]
      have hm₁ := mul_le_mul_of_nonneg_right hsq hER
      have hm₂ := mul_le_mul_of_nonneg_left hB (sq_nonneg κ)
      nlinarith only [hm₁, hm₂, hκ.2.2.2]
    · have hsepκ : κ ≤ U - T := (lt_of_not_ge hsmallgap).le
      have hinv : β⁻¹ ≤ κ⁻¹ := inv_anti₀ hκ.1 hκ.2.1
      have hwκ : w ∈ Icc (T - κ⁻¹) T :=
        ⟨(sub_le_sub_left hinv T).trans hw.1, hw.2⟩
      have hstatic := h.isAlmostStatic_unit_of_two_poles hsecond hS hK hg hflow hcarrier
        ha hTb hUb hκ.1 he.1 hsepκ (hgap.trans hinv) hδstatic hanchor hwκ hD
      have hae : a ≤ splittingStart T e 1 :=
        ha.trans (sub_le_sub_left (mul_le_mul_of_nonneg_right
          (inv_anti₀ h.epsilon_pos hδe) (sq_nonneg (1 : ℝ))) T)
      have hband₀ := (two_pole_long_band_subset_inner_bands
        (T := T) (U := T) (L := L) (G := 0) hθ le_rfl (by simp)).1
      have hbandE : Icc (T - L) (T - θ) ⊆
          Icc (splittingStart T e 1) (splittingEnd T e 1) :=
        hband₀.trans (Icc_subset_Icc
          (sub_le_sub_left (mul_le_mul_of_nonneg_right
            (inv_anti₀ he.1.1 he.2.1) (sq_nonneg (1 : ℝ))) T)
          (sub_le_sub_left (mul_le_mul_of_nonneg_right he.2.1 (sq_nonneg (1 : ℝ))) T))
      have hstaticR := (hstatic.ricci_energy_on_subband_le hS hK hg hae hTb hflowT
        hsd hbandE).2
      simp only [one_pow, one_mul] at hstaticR
      have hsq : (T - U) ^ 2 ≤ β⁻¹ ^ 2 := by
        have hm := mul_self_le_mul_self hgap0 hgap
        nlinarith only [hm]
      have hm₁ := mul_le_mul_of_nonneg_right hsq hER
      have hm₂ := mul_le_mul_of_nonneg_left hstaticR (sq_nonneg β⁻¹)
      nlinarith only [hm₁, hm₂, he.2.2]
  have hh := h.kernelPotentialDifference_hessian_error_on_long_band hsecond hS hK hg
    hflow hcarrier ha hTb hUb hβ hθ hlength horder hδtransfer hanchor hanchorU hsep hw hD
  exact ⟨hh.1, hh.2.trans (by linarith only [hnoise, hrem])⟩

end RicciFlow.Bamler.Structure

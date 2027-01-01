/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.TwoPoleAlmostStaticParameters
import RicciFlow.Bamler.Structure.InitialCrossPotentialMean
import RicciFlow.Bamler.Structure.CrossPoleMeasureTransfer
import RicciFlow.Bamler.Structure.SelfsimilarCrossErrors
import RicciFlow.Bamler.Structure.CrossSolitonGoodTime

/-! # Almost-staticity from two almost-selfsimilar poles at unit radius -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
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

/-- Bamler III, `Prop_almost_static`, at unit radius on the recorded compact
regular slab. The original two selfsimilar poles, first-pole Nash anchor,
positive terminal separation and initial Wasserstein comparison imply all
three literal almost-static conditions. The threshold depends only on
n,Y,D,β,ε; no cross-pole moment, error or good-time estimate is assumed. -/
theorem IsAlmostSelfsimilar.isAlmostStatic_unit_of_two_poles
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T U δ ε Y D β w : ℝ} {p q : M}
    (h : IsAlmostSelfsimilar S K T δ 1 p) (hsecond : IsAlmostSelfsimilar S K U δ 1 q)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (ha : a ≤ splittingStart T δ 1) (hTb : T ≤ b) (hUb : U ≤ b)
    (hβ : 0 < β) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hsep : β ≤ U - T) (hgap : U - T ≤ β⁻¹)
    (hsmall : δ ≤ twoPoleAlmostStaticThreshold (Module.finrank ℝ E) Y D β ε)
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - 1) T p)
    (hw : w ∈ Icc (T - β⁻¹) T) :
    let horder : T ≤ U := sub_nonneg.mp (hβ.le.trans hsep)
    let hδβ := (hsmall.trans
      (twoPoleAlmostStaticThreshold_le (Module.finrank ℝ E) Y D β ε).1).trans
        (initialCrossPotentialThreshold_pos_le (Module.finrank ℝ E) Y D hβ).2
    let hw' := distanceExpansion_initial_time_valid hβ h.epsilon_pos hδβ ha
      (by
        simp only [one_pow, mul_one, abs_of_nonpos (sub_nonpos.mpr horder)]
        linarith only [hgap])
      (by simpa only [min_eq_left horder, one_pow, mul_one] using hw)
    (riemannianWassersteinOne (S.base.metric w)
      (conjugateKernelProbability S.base.metric K hK hw'.1 hw'.2.1 hTb p)
      (conjugateKernelProbability S.base.metric K hK hw'.1 hw'.2.2 hUb q)).toReal ≤ D →
    IsAlmostStatic S K T ε 1 p := by
  dsimp only
  intro hD
  let n := Module.finrank ℝ E
  let A₀ := initialCrossPotentialBound n Y D β
  let Y₂ := initialCrossEntropyBound n Y D β
  let A := almostStaticPotentialBound n Y D β
  let C := almostStaticScalarCoefficient n Y D β
  let θ := almostStaticGoodTimeCutoff C ε
  let η := crossPoleSolitonBand β
  let Ct := crossPoleTransferBound n Y D β θ
  let α := crossPoleTransferExponent n
  let W := pointedNashEntropy S.base.metric K (U - 1) U q
  have hparts := twoPoleAlmostStaticThreshold_le n Y D β ε
  have hδinit := hsmall.trans hparts.1
  have hδtr := hsmall.trans hparts.2.1
  have hδgood := hsmall.trans hparts.2.2.1
  have hδerr := hsmall.trans hparts.2.2.2
  have hθ := almostStaticGoodTimeCutoff_spec C hε.1
  have hθ1 : θ < 1 := hθ.2.2.1.trans_lt (by norm_num)
  have hη := crossPoleSolitonBand_spec hβ
  have horder : T ≤ U := sub_nonneg.mp (hβ.le.trans hsep)
  have hsepAbs : |T - U| ≤ β⁻¹ := by
    rw [abs_of_nonpos (sub_nonpos.mpr horder)]
    linarith only [hgap]
  obtain ⟨hM₀, hN₂⟩ := h.initial_cross_potential_and_entropy_bounds hS hK hg hflow hcarrier
    ha hTb hUb hβ horder hδinit hanchor hsepAbs hw q hD
  have hν := h.conjugate_measure_le_later_weighted hS hK hg hflow hcarrier ha hTb hUb
    hβ ⟨hθ.1, hθ1⟩ horder hδtr hanchor hsepAbs hw q hD
  have hflowU : Ioo a U ⊆ J.regular := fun t ht => hflow ⟨ht.1, ht.2.trans_le hUb⟩
  have hcarrierU : Icc a U ⊆ J.carrier := fun t ht => hcarrier ⟨ht.1, ht.2.trans hUb⟩
  have haU : a ≤ splittingStart U δ 1 :=
    ha.trans (sub_le_sub_right horder (δ⁻¹ * (1 : ℝ) ^ 2))
  have ha₀ : a < T - 1 := by
    have hi : 1 < δ⁻¹ := (one_lt_inv₀ h.epsilon_pos).mpr h.epsilon_lt_one
    have ha' : a ≤ T - δ⁻¹ := by simpa only [splittingStart, one_pow, mul_one] using ha
    linarith only [ha', hi]
  have hbandη := unit_interval_subset_later_soliton_band hβ hsep hgap
  have hα := crossPoleTransferExponent_spec n
  have hα' : α ∈ Icc (0 : ℝ) (1 / (5120 * ((n : ℝ) + 2))) := ⟨hα.1.1.le, hα.2⟩
  have hCt : 0 < Ct := crossPoleTransferBound_pos _ _ _ _ _
  have herrSpec := crossScalarErrorThreshold_spec n Y₂ Ct hη.1.1 hθ.1
  have hδη : δ ≤ η / 2 := hδerr.trans herrSpec.2.1
  have hnoise : Ct * weightedScalarTraceSolitonError n Y₂ η δ ≤ min 1 θ :=
    herrSpec.2.2 δ ⟨h.epsilon_pos, hδerr⟩
  have htrace : 0 ≤ weightedTraceSolitonError n Y₂ η δ :=
    mul_nonneg (Real.sqrt_nonneg _) (weightedTraceSolitonConstant_pos _ _ _).le
  have hheat : Ct * (η⁻¹ * weightedScalarSolitonError n Y₂ δ) ≤ 1 := by
    have hb : η⁻¹ * weightedScalarSolitonError n Y₂ δ ≤
        weightedScalarTraceSolitonError n Y₂ η δ :=
      le_add_of_nonneg_right (mul_nonneg (by norm_num) htrace)
    exact (mul_le_mul_of_nonneg_left hb hCt.le).trans (hnoise.trans (min_le_left _ _))
  have hcross (u v c : ℝ) (huv : u ≤ v)
      (hsub : Icc u v ⊆ Icc (T - 1) (T - θ)) :
      (∫ t in u..v, ∫ x,
        |perelmanDifferentialBracket (S.base.metric t) (U - t)
          (kernelPotential S.base.metric K t U q) x - W -
            c * kernelSolitonTrace S.base.metric K t U q x|
              ∂conjugateKernelMeasure S.base.metric K T p t) ≤
        Ct * (η⁻¹ * weightedScalarSolitonError n Y₂ δ +
          |c| * weightedTraceSolitonError n Y₂ η δ) := by
    have hvT := (hsub (right_mem_Icc.mpr huv)).2.trans_lt (sub_lt_self T hθ.1)
    have hsub' : Icc u v ⊆ Icc (T - 1) T :=
      hsub.trans (Icc_subset_Icc le_rfl (sub_le_self T hθ.1.le))
    exact (hsecond.cross_scalar_error_integrable_and_le hS hK hg haU hTb hUb hflowU hcarrierU
      hη.1 hδη hα' hN₂ huv hvT (hsub'.trans hbandη) hCt.le p
      (fun t ht => hν t (hsub ht)) c).2
  have hmean (v : ℝ) (hv : v ∈ Icc (T - 1) (T - θ)) :
      (∫ x, kernelPotential S.base.metric K v U q x
        ∂conjugateKernelMeasure S.base.metric K T p v) ≤ A := by
    have he := hcross (T - 1) v 0 hv.1 (Icc_subset_Icc le_rfl hv.2)
    simp only [zero_mul, sub_zero, abs_zero, add_zero] at he
    exact integral_cross_potential_le_of_error_le S hS hflowU hg hK ha₀
      ⟨hv.1, hv.2.trans_lt (sub_lt_self T hθ.1)⟩ hTb hUb hβ hsep hgap
      (initialCrossPotentialBound_pos _ _ _ _).le (initialCrossEntropyBound_nonneg _ _ _ _)
      hN₂ p q hM₀ (he.trans hheat)
  have htwo : 2 * θ ≤ 1 := by linarith only [hθ.2.1, hε.2]
  have hgoodsub : Icc (T - 2 * θ) (T - θ) ⊆ Icc (T - 1) (T - θ) :=
    Icc_subset_Icc (by linarith only [htwo]) le_rfl
  have he := hcross (T - 2 * θ) (T - θ) 2 (by linarith only [hθ.1]) hgoodsub
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)] at he
  change (∫ t in (T - 2 * θ)..(T - θ), ∫ x,
    |perelmanDifferentialBracket (S.base.metric t) (U - t)
      (kernelPotential S.base.metric K t U q) x - W -
        2 * kernelSolitonTrace S.base.metric K t U q x|
          ∂conjugateKernelMeasure S.base.metric K T p t) ≤
      Ct * weightedScalarTraceSolitonError n Y₂ η δ at he
  have hgood := exists_good_time_tau_scalar_le_of_cross_error_le S hS hK hg
    (ha₀.trans_le (by linarith only [htwo])) hTb hUb
    (Ioo_subset_Icc_self.trans hcarrierU) hθ.1 hβ hsep
    (almostStaticPotentialBound_pos n Y D hβ).le (initialCrossEntropyBound_nonneg _ _ _ _)
    hN₂ p q (fun t ht => hmean t (hgoodsub ht)) (he.trans (hnoise.trans (min_le_right _ _)))
  exact h.isAlmostStatic_unit_of_good_time hS hK hg
    (fun t ht => hflow ⟨ht.1, ht.2.trans_le hTb⟩)
    (fun t ht => hcarrier ⟨ht.1, ht.2.trans hTb⟩) ha hTb hε hδgood hanchor hgood

end RicciFlow.Bamler.Structure

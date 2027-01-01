/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.SelfsimilarInnerSlab
import RicciFlow.Bamler.Structure.SelfsimilarExponentialMass
import RicciFlow.Bamler.Entropy.Signs
import RicciFlow.Bamler.Entropy.KernelPotentialRegularity
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity
import RicciFlow.MeasureTheory.Integral.PolynomialFromExponential

/-! # Uniform centered potential moments from almost-selfsimilarity

The original Nash anchor and selfsimilarity assumptions supply all natural
polynomial moments of `f - n / 2 - W`. In particular, the fourth and eighth
moments used in Bamler III `Lem_nabu_almost_constant` require no extra hypothesis.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

/-- A moment bound independent of the selfsimilarity parameter, target band,
radius, pole, and flow. -/
def selfsimilarPotentialMomentBound (n : ℕ) (Y : ℝ) (m : ℕ) : ℝ :=
  (weightedPotentialLowerConstant n (Y + 1) + (n : ℝ) / 2) ^ m +
    (2 : ℝ) ^ m * (m.factorial : ℝ) * Real.exp (Y / 2 + (n : ℝ) + 1)

theorem selfsimilarPotentialMomentBound_nonneg (n : ℕ) (Y : ℝ) (m : ℕ) :
    0 ≤ selfsimilarPotentialMomentBound n Y m := by
  unfold selfsimilarPotentialMomentBound weightedPotentialLowerConstant
  positivity

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Every absolute natural moment of the actual potential centered at the
original Nash anchor is integrable and uniformly bounded on the target band. -/
theorem IsAlmostSelfsimilar.potential_moment_integrable_and_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T δ ε r t Y : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hsmall : δ ≤ ε / 2)
    (hanchor : -Y ≤ pointedNashEntropy S.family.metric K (T - r ^ 2) T p)
    (ht : t ∈ Icc (splittingStart T ε r) (splittingEnd T ε r)) (m : ℕ) :
    let W := pointedNashEntropy S.family.metric K (T - r ^ 2) T p
    let f := fun x => kernelPotential S.family.metric K t T p x -
      ((Module.finrank ℝ E : ℝ) / 2 + W)
    let ν := conjugateKernelMeasure S.family.metric K T p t
    Integrable (fun x => |f x| ^ m) ν ∧
      (∫ x, |f x| ^ m ∂ν) ≤ selfsimilarPotentialMomentBound (Module.finrank ℝ E) Y m := by
  let W := pointedNashEntropy S.family.metric K (T - r ^ 2) T p
  let c := (Module.finrank ℝ E : ℝ) / 2 + W
  let f := kernelPotential S.family.metric K t T p
  let ν := conjugateKernelMeasure S.family.metric K T p t
  let B := weightedPotentialLowerConstant (Module.finrank ℝ E) (Y + 1)
  have hδε : δ ≤ ε := by linarith only [hsmall, hε.1]
  have hstart : splittingStart T δ r ≤ splittingStart T ε r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ h.epsilon_pos hδε)
      (sq_nonneg r)) T
  have hat := ha.trans (hstart.trans ht.1)
  have htT := ht.2.trans_lt (splitting_time_order (T := T) hε.1 hε.2 h.radius_pos).2
  let : IsProbabilityMeasure ν := hK.isProbabilityMeasure_conjugate hat htT.le hTb p
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos h.radius_pos
  have hinv : 1 ≤ δ⁻¹ := (one_le_inv₀ h.epsilon_pos).mpr h.epsilon_lt_one.le
  have hscale : r ^ 2 ∈ Ioc (0 : ℝ) (T - a) := by
    refine ⟨hr2, ?_⟩
    have hh := mul_le_mul_of_nonneg_right hinv hr2.le
    dsimp only [splittingStart] at ha
    linarith only [ha, hh]
  have hW : W ≤ 0 := pointedNashEntropy_nonpos S hS hK hg hTb hflow hcarrier hscale p
  have hn : (0 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_nonneg _
  have hB : 0 ≤ B := by exact le_max_left _ _
  have hfc : Continuous f := continuousOn_univ.mp
    ((kernelPotential_contMDiffOn_earlier hK hTb p).continuousOn.comp
      (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨⟨hat, htT⟩, mem_univ _⟩))
  have hfB (x : M) : -(B + (Module.finrank ℝ E : ℝ) / 2) ≤ f x - c := by
    have hh := h.kernelPotential_ge hS hK hg ha hTb hflow hcarrier hε hsmall hanchor ht x
    dsimp only [c]
    linarith only [hh, hW]
  have hec : Continuous (fun x => Real.exp ((f x - c) / 2)) :=
    Real.continuous_exp.comp ((hfc.sub continuous_const).div_const 2)
  have he : Integrable (fun x => Real.exp ((f x - c) / 2)) ν :=
    hec.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hexp : (∫ x, Real.exp ((f x - c) / 2) ∂ν) ≤
      Real.exp (Y / 2 + (Module.finrank ℝ E : ℝ) + 1) := by
    have hidentity (x : M) : Real.exp ((f x - c) / 2) =
        Real.exp (-c / 2) * Real.exp (f x / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    simp_rw [hidentity]
    rw [integral_const_mul]
    have hc : -c / 2 ≤ Y / 2 := by dsimp only [c, W]; linarith only [hanchor, hn]
    have hm : (∫ x, Real.exp (f x / 2) ∂ν) ≤ Real.exp ((Module.finrank ℝ E : ℝ) + 1) := by
      simpa only [one_div, ← div_eq_mul_inv, mul_comm (2 : ℝ)⁻¹] using
        h.integral_exp_potential_le hS hK hg ha hTb hflow hδε
          (show (1 / 2 : ℝ) ∈ Icc 0 (1 / 2) by norm_num) ht
    calc
      _ ≤ Real.exp (Y / 2) * Real.exp ((Module.finrank ℝ E : ℝ) + 1) :=
        mul_le_mul (Real.exp_le_exp.mpr hc) hm
          (integral_nonneg (fun x => (Real.exp_pos _).le)) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  obtain ⟨hi, hb⟩ := integrable_abs_pow_and_integral_le_of_lower_exp
    (add_nonneg hB (div_nonneg hn (by norm_num))) hfB
    (hfc.sub continuous_const).aestronglyMeasurable he m
  refine ⟨hi, hb.trans ?_⟩
  exact add_le_add_right (mul_le_mul_of_nonneg_left hexp (by positivity)) _

/-- The centered potential moments are time-integrable on every closed
subinterval of the target band, with the actual interval length as factor.
The endpoints may coincide. -/
theorem IsAlmostSelfsimilar.potential_moment_time_integrable_and_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T δ ε r s d Y : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hsmall : δ ≤ ε / 2)
    (hanchor : -Y ≤ pointedNashEntropy S.family.metric K (T - r ^ 2) T p)
    (hsd : s ≤ d)
    (hband : Icc s d ⊆ Icc (splittingStart T ε r) (splittingEnd T ε r)) (m : ℕ) :
    let W := pointedNashEntropy S.family.metric K (T - r ^ 2) T p
    let F := fun t => ∫ x, |kernelPotential S.family.metric K t T p x -
      ((Module.finrank ℝ E : ℝ) / 2 + W)| ^ m
        ∂conjugateKernelMeasure S.family.metric K T p t
    IntegrableOn F (Icc s d) ∧
      (∫ t in s..d, F t) ≤ (d - s) *
        selfsimilarPotentialMomentBound (Module.finrank ℝ E) Y m := by
  let W := pointedNashEntropy S.family.metric K (T - r ^ 2) T p
  let c := (Module.finrank ℝ E : ℝ) / 2 + W
  let F := fun t => ∫ x, |kernelPotential S.family.metric K t T p x - c| ^ m
    ∂conjugateKernelMeasure S.family.metric K T p t
  have hδε : δ ≤ ε := by linarith only [hsmall, hε.1]
  have hstart : splittingStart T δ r ≤ splittingStart T ε r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ h.epsilon_pos hδε)
      (sq_nonneg r)) T
  have has := ha.trans (hstart.trans (hband (left_mem_Icc.mpr hsd)).1)
  have hdT := (hband (right_mem_Icc.mpr hsd)).2.trans_lt
    (splitting_time_order (T := T) hε.1 hε.2 h.radius_pos).2
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have hfc : ContinuousOn
      (fun z : ℝ × M => kernelPotential S.family.metric K z.1 T p z.2 - c)
      (Icc s d ×ˢ univ) :=
    ((kernelPotential_contMDiffOn_earlier hK hTb p).continuousOn.mono
      (fun z hz => ⟨⟨has.trans hz.1.1, hz.1.2.trans_lt hdT⟩, hz.2⟩)).sub
        continuousOn_const
  have hFc : ContinuousOn F (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg (has.trans_lt (hsd.trans_lt hdT)) hTb p
      htime (fun t x => |kernelPotential S.family.metric K t T p x - c| ^ m) (hfc.abs.pow m)
  have hFi : IntervalIntegrable F volume s d :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hsd] using hFc)
  have hb (t : ℝ) (ht : t ∈ Icc s d) :
      F t ≤ selfsimilarPotentialMomentBound (Module.finrank ℝ E) Y m :=
    (h.potential_moment_integrable_and_le hS hK hg ha hTb hflow hcarrier hε hsmall
      hanchor (hband ht) m).2
  refine ⟨hFc.integrableOn_Icc, ?_⟩
  have hh := intervalIntegral.integral_mono_on hsd hFi
    (intervalIntegrable_const (c := selfsimilarPotentialMomentBound (Module.finrank ℝ E) Y m)) hb
  simpa only [intervalIntegral.integral_const, smul_eq_mul] using hh

end RicciFlow.Bamler.Structure

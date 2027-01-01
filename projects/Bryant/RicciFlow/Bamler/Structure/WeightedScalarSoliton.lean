/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.WeightedBracketInterpolation
import RicciFlow.Bamler.Structure.SelfsimilarBounds

/-! # The weighted scalar almost-soliton identity at every target-band time -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology

namespace RicciFlow.Bamler.Structure

/-- A modulus for the weighted scalar bracket error. -/
def weightedScalarSolitonError (n : ℕ) (Y δ : ℝ) : ℝ :=
  Real.sqrt δ * Real.sqrt (weightedBracketScalarTimeConstant n (Y + 1) +
    Y * Real.exp (11 * (n : ℝ)))

/-- The explicit weighted scalar modulus tends to zero. -/
theorem tendsto_weightedScalarSolitonError_zero (n : ℕ) (Y : ℝ) :
    Filter.Tendsto (weightedScalarSolitonError n Y) (𝓝 0) (𝓝 0) := by
  have hh : Continuous (weightedScalarSolitonError n Y) :=
    Real.continuous_sqrt.mul continuous_const
  simpa only [weightedScalarSolitonError, Real.sqrt_zero, zero_mul] using hh.tendsto 0

/-- A positive threshold that fits the enlarged entropy band and makes the
weighted scalar modulus at most the target tolerance. -/
def weightedScalarSolitonThreshold (n : ℕ) (Y ε : ℝ) : ℝ :=
  min (ε / 2) ((ε / (Real.sqrt (weightedBracketScalarTimeConstant n (Y + 1) +
    Y * Real.exp (11 * (n : ℝ))) + 1)) ^ 2)

theorem weightedScalarSolitonThreshold_pos (n : ℕ) (Y : ℝ) {ε : ℝ} (hε : 0 < ε) :
    0 < weightedScalarSolitonThreshold n Y ε := by
  unfold weightedScalarSolitonThreshold
  have hs := Real.sqrt_nonneg (weightedBracketScalarTimeConstant n (Y + 1) +
    Y * Real.exp (11 * (n : ℝ)))
  positivity

/-- The explicit threshold controls the scalar modulus, for every real
input parameter below it. -/
theorem weightedScalarSolitonError_le_of_le_threshold
    (n : ℕ) (Y : ℝ) {δ ε : ℝ} (hε : 0 < ε)
    (hsmall : δ ≤ weightedScalarSolitonThreshold n Y ε) :
    weightedScalarSolitonError n Y δ ≤ ε := by
  let c := Real.sqrt (weightedBracketScalarTimeConstant n (Y + 1) +
    Y * Real.exp (11 * (n : ℝ)))
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hd : 0 < c + 1 := by positivity
  have hsq : δ ≤ (ε / (c + 1)) ^ 2 := hsmall.trans (min_le_right _ _)
  have hroot : Real.sqrt δ ≤ ε / (c + 1) := by
    have hh := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (div_nonneg hε.le hd.le)] at hh
  have hproduct := (le_div_iff₀ hd).mp hroot
  change Real.sqrt δ * c ≤ ε
  nlinarith only [hproduct, Real.sqrt_nonneg δ]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The fifth almost-soliton identity, with an explicit vanishing modulus,
uniformly at every time of the target band. All weighted and outer-entropy
bounds are derived from the actual selfsimilarity and original Nash anchor. -/
theorem IsAlmostSelfsimilar.integral_exp_abs_bracket_sub_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T δ ε r α Y : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hsmall : δ ≤ ε / 2)
    (hα : α ∈ Icc (0 : ℝ) (1 / (5120 * ((Module.finrank ℝ E : ℝ) + 2))))
    (hanchor : -Y ≤ pointedNashEntropy S.family.metric K (T - r ^ 2) T p)
    {t : ℝ} (ht : t ∈ Icc (splittingStart T ε r) (splittingEnd T ε r)) :
    let f := kernelPotential S.family.metric K t T p
    (∫ x, |perelmanDifferentialBracket (S.family.metric t) (T - t) f x -
      pointedNashEntropy S.family.metric K (T - r ^ 2) T p| * Real.exp (α * f x)
        ∂conjugateKernelMeasure S.family.metric K T p t) ≤
      weightedScalarSolitonError (Module.finrank ℝ E) Y δ := by
  let W := pointedNashEntropy S.family.metric K (T - r ^ 2) T p
  let τ := T - t
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos h.radius_pos
  have hδε : δ ≤ ε := by linarith only [hsmall, hε.1]
  have hτlo : ε * r ^ 2 ≤ τ := by
    dsimp only [splittingEnd] at ht
    dsimp only [τ]
    linarith only [ht.2]
  have hτhi : τ ≤ ε⁻¹ * r ^ 2 := by
    dsimp only [splittingStart] at ht
    dsimp only [τ]
    linarith only [ht.1]
  have hτ : 0 < τ := (mul_pos hε.1 hr2).trans_le hτlo
  have htwoinv : 2 * ε⁻¹ ≤ δ⁻¹ := by
    calc
      _ = (ε / 2)⁻¹ := by ring
      _ ≤ _ := inv_anti₀ h.epsilon_pos hsmall
  have h2τhi : 2 * τ ≤ δ⁻¹ * r ^ 2 := by
    have hh := mul_le_mul_of_nonneg_right htwoinv hr2.le
    nlinarith only [hτhi, hh]
  have hδτlo : δ * r ^ 2 ≤ τ :=
    (mul_le_mul_of_nonneg_right hδε hr2.le).trans hτlo
  have hτδhi : τ ≤ δ⁻¹ * r ^ 2 := by linarith only [h2τhi, hτ]
  have htδ : t ∈ Icc (splittingStart T δ r) (splittingEnd T δ r) := by
    dsimp only [splittingStart, splittingEnd]
    dsimp only [τ] at hτδhi hδτlo
    constructor <;> linarith only [hτδhi, hδτlo]
  have h2tδ : T - 2 * τ ∈ Icc (splittingStart T δ r) (splittingEnd T δ r) := by
    dsimp only [splittingStart, splittingEnd]
    constructor <;> linarith only [h2τhi, hδτlo, hτ]
  have hN0 := h.pointedNashEntropy_ge hS hK hg ha hTb hflow hcarrier hanchor h2tδ
  have hN : -(Y + 1) ≤ pointedNashEntropy S.family.metric K (T - 2 * τ) T p :=
    (by linarith only [h.epsilon_lt_one] : -(Y + 1) ≤ -(Y + δ)).trans hN0
  have ha2 : a ≤ T - 2 * τ := ha.trans h2tδ.1
  have hri : r ^ 2 ≤ T - a := by
    have hi : 1 ≤ δ⁻¹ := (one_le_inv₀ h.epsilon_pos).mpr h.epsilon_lt_one.le
    have hh := mul_le_mul_of_nonneg_right hi hr2.le
    dsimp only [splittingStart] at ha
    nlinarith only [hh, ha]
  have hW0 : W ≤ 0 := pointedNashEntropy_nonpos S hS hK hg hTb hflow hcarrier ⟨hr2, hri⟩ p
  have hW : |W| ≤ Y := by rw [abs_of_nonpos hW0]; linarith only [hanchor]
  have hρ : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have hρ2 : (Real.sqrt τ) ^ 2 = τ := Real.sq_sqrt hτ.le
  have hh := integral_exp_abs_bracket_sub_at_scale_le S hS hflow hcarrier hg hK
    (r := Real.sqrt τ) (by simpa only [hρ2] using ha2) hρ hTb p W hα
    (by simpa only [hρ2, SolutionOn.family_metric] using hN)
  dsimp only at hh ⊢
  simp only [hρ2, τ, sub_sub_cancel] at hh
  have hsc := h.integral_abs_bracket_sub_le hK ha hTb htδ
  have hconst : weightedBracketScalarTimeConstant (Module.finrank ℝ E) (Y + 1) +
      |W| * Real.exp (11 * (Module.finrank ℝ E : ℝ)) ≤
      weightedBracketScalarTimeConstant (Module.finrank ℝ E) (Y + 1) +
        Y * Real.exp (11 * (Module.finrank ℝ E : ℝ)) :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_right hW (Real.exp_pos _).le)
  exact hh.trans (mul_le_mul (Real.sqrt_le_sqrt hsc) (Real.sqrt_le_sqrt hconst)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg δ))

/-- The epsilon conclusion of `eq_alm_ss_identity_5`, with the actual
source anchor and an explicit positive smallness threshold. -/
theorem IsAlmostSelfsimilar.integral_exp_abs_bracket_sub_le_of_le_threshold
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T δ ε r α Y : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hsmall : δ ≤ weightedScalarSolitonThreshold (Module.finrank ℝ E) Y ε)
    (hα : α ∈ Icc (0 : ℝ) (1 / (5120 * ((Module.finrank ℝ E : ℝ) + 2))))
    (hanchor : -Y ≤ pointedNashEntropy S.family.metric K (T - r ^ 2) T p)
    {t : ℝ} (ht : t ∈ Icc (splittingStart T ε r) (splittingEnd T ε r)) :
    let f := kernelPotential S.family.metric K t T p
    (∫ x, |perelmanDifferentialBracket (S.family.metric t) (T - t) f x -
      pointedNashEntropy S.family.metric K (T - r ^ 2) T p| * Real.exp (α * f x)
        ∂conjugateKernelMeasure S.family.metric K T p t) ≤ ε :=
  (h.integral_exp_abs_bracket_sub_le hS hK hg ha hTb hflow hcarrier hε
    (hsmall.trans (min_le_left _ _)) hα hanchor ht).trans
      (weightedScalarSolitonError_le_of_le_threshold (Module.finrank ℝ E) Y hε.1 hsmall)

end RicciFlow.Bamler.Structure

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.IntervalAlmostSolitonIdentitiesAllDimensions

/-! # The five weighted identities for every positive target tolerance -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem weightedScalarBoundOfPos
    [NeZero (Module.finrank ℝ E)] [ConnectedSpace M]
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T δ ε r α Y : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hε : 0 < ε) (hsmall : δ ≤ ε / 2)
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
  have hδε : δ ≤ ε := by linarith only [hsmall, hε]
  have hτlo : ε * r ^ 2 ≤ τ := by
    dsimp only [splittingEnd] at ht
    dsimp only [τ]
    linarith only [ht.2]
  have hτhi : τ ≤ ε⁻¹ * r ^ 2 := by
    dsimp only [splittingStart] at ht
    dsimp only [τ]
    linarith only [ht.1]
  have hτ : 0 < τ := (mul_pos hε hr2).trans_le hτlo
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

private theorem singletonTimeEvidence (F : ℝ → ℝ) (a : ℝ) :
    IntegrableOn F {a} ∧ (∫ t in ({a} : Set ℝ), F t) = 0 := by
  simp only [IntegrableOn, Measure.restrict_singleton', integrable_zero_measure,
    integral_zero_measure, and_self]

private theorem targetBand_empty {T ε r : ℝ} (hε : 1 < ε) (hr : 0 < r) :
    Icc (splittingStart T ε r) (splittingEnd T ε r) = ∅ := by
  have hi : ε⁻¹ < 1 := (inv_lt_one₀ (by linarith : 0 < ε)).mpr hε
  have hh := mul_lt_mul_of_pos_right (hi.trans hε) (sq_pos_of_pos hr)
  apply Icc_eq_empty_of_lt
  dsimp only [splittingStart, splittingEnd]
  linarith only [hh]

-- The endpoint case keeps the actual spatial integral and its integrability.
private theorem singletonSpatialBound
    {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D}
    (hinterval : OrdConnected D.carrier) (hregular : interior D.carrier ⊆ D.regular)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernelOn S.base.metric D.carrier K)
    {T δ r α Y : ℝ} {p : M} (h : IsAlmostSelfsimilar S K T δ r p)
    (hsmall : δ ≤ almostSolitonIdentitiesThreshold (Module.finrank ℝ E) Y 1)
    (hα : α ∈ Icc (0 : ℝ) (1 / (5120 * ((Module.finrank ℝ E : ℝ) + 2))))
    (hanchor : -Y ≤ pointedNashEntropy S.family.metric K (T - r ^ 2) T p) :
    let t := T - r ^ 2
    let f := kernelPotential S.family.metric K t T p
    let v := fun x => |perelmanDifferentialBracket (S.family.metric t) (T - t) f x -
      pointedNashEntropy S.family.metric K (T - r ^ 2) T p| * Real.exp (α * f x)
    Integrable v (conjugateKernelMeasure S.family.metric K T p t) ∧
      (∫ x, v x ∂conjugateKernelMeasure S.family.metric K T p t) ≤ 1 := by
  have hdhalf : δ ≤ (1 : ℝ) / 2 :=
    (hsmall.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hi : 1 < δ⁻¹ := (one_lt_inv₀ h.epsilon_pos).mpr h.epsilon_lt_one
  have hat : splittingStart T δ r < T - r ^ 2 := by
    exact sub_lt_sub_left
      (by simpa only [one_mul] using mul_lt_mul_of_pos_right hi (sq_pos_of_pos h.radius_pos)) T
  have htT : T - r ^ 2 < T := sub_lt_self T (sq_pos_of_pos h.radius_pos)
  have haT := hat.trans htT
  have hk := hK (splittingStart T δ r) T haT h.time_domain
  have hf := kernelPotential_contMDiff hk hat.le htT le_rfl p
  let : IsProbabilityMeasure (conjugateKernelMeasure S.family.metric K T p (T - r ^ 2)) :=
    hk.isProbabilityMeasure_conjugate hat.le htT.le le_rfl p
  have hw := (perelmanDifferentialBracket_contMDiff (S.family.metric (T - r ^ 2))
    (T - (T - r ^ 2)) hf).continuous
  refine ⟨((hw.sub continuous_const).abs.mul
    (Real.continuous_exp.comp (continuous_const.mul hf.continuous))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _), ?_⟩
  by_cases hn : Module.finrank ℝ E = 0
  · have hf0 : kernelPotential S.family.metric K (T - r ^ 2) T p = fun _ => 0 :=
      funext (kernelPotential_eq_zero_of_finrank_eq_zero hn hk hat.le htT le_rfl p)
    have hW : pointedNashEntropy S.family.metric K (T - r ^ 2) T p = 0 :=
      pointedNashEntropy_eq_zero_of_finrank_eq_zero_of_compactSpace hn hk hat.le htT le_rfl p
    simp only [hf0, hW, perelmanDifferentialBracket, hn, Nat.cast_zero,
      normGradSqFun_eq_zero_of_finrank_eq_zero hn,
      metricScalarAt_eq_zero_of_finrank_eq_zero (S.family.metric (T - r ^ 2)) hn,
      laplacian_const, mul_zero, zero_mul, add_zero, sub_zero, abs_zero, integral_zero,
      zero_le_one]
  · let : NeZero (Module.finrank ℝ E) := ⟨hn⟩
    have hS : IsSolutionOn S :=
      hflow.isSolutionOn_of_ordConnected hinterval haT h.time_domain
    have hg : MetricFamilyLocallySmoothOn S.base.metric (splittingStart T δ r) T :=
      metricFamilyLocallySmoothOn_of_locallySmoothOn hflow.metric_local_extension h.time_domain
    have hreg : Ioo (splittingStart T δ r) T ⊆ D.regular :=
      ((isOpen_Ioo.subset_interior_iff).mpr
        (Ioo_subset_Icc_self.trans h.time_domain)).trans hregular
    let : PreconnectedSpace M := hk.preconnectedSpace haT
    let : ConnectedSpace M := ⟨⟨p⟩⟩
    have hscalar : δ ≤ weightedScalarSolitonThreshold (Module.finrank ℝ E) Y 1 :=
      hsmall.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    exact (weightedScalarBoundOfPos h hS hk hg le_rfl le_rfl hreg h.time_domain
      (by norm_num : (0 : ℝ) < 1) hdhalf hα hanchor
      (by simp only [splittingStart, splittingEnd, inv_one, one_mul, mem_Icc, le_refl,
        and_self])).trans
      (weightedScalarSolitonError_le_of_le_threshold (Module.finrank ℝ E) Y (by norm_num) hscalar)

/-- All five literal weighted identities for every positive target tolerance.
At tolerance one the fifth spatial estimate uses the actual weighted bracket;
the four time integrals are genuinely integrable over the null singleton. -/
theorem IsAlmostSelfsimilar.almost_soliton_identities_on_interval_of_pos
    {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D}
    (hinterval : OrdConnected D.carrier) (hregular : interior D.carrier ⊆ D.regular)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernelOn S.base.metric D.carrier K)
    {T δ ε r α Y : ℝ} {p : M} (h : IsAlmostSelfsimilar S K T δ r p)
    (hε : 0 < ε)
    (hsmall : δ ≤ almostSolitonIdentitiesThreshold (Module.finrank ℝ E) Y ε)
    (hα : α ∈ Icc (0 : ℝ) (1 / (5120 * ((Module.finrank ℝ E : ℝ) + 2))))
    (hanchor : -Y ≤ pointedNashEntropy S.family.metric K (T - r ^ 2) T p) :
    let f := fun t => kernelPotential S.family.metric K t T p
    let W := pointedNashEntropy S.family.metric K (T - r ^ 2) T p
    let band := Icc (splittingStart T ε r) (splittingEnd T ε r)
    (∫ t in band, ∫ x, (T - t) * kernelSolitonDefectSq S.family.metric K t T p x *
      Real.exp (α * f t x) ∂conjugateKernelMeasure S.family.metric K T p t) ≤ ε ∧
    (r⁻¹ ^ 2 * (∫ t in band, ∫ x,
      |(T - t) * (-normGradSqFun (S.family.metric t) (f t) x +
        laplacian (LeviCivita (S.family.metric t)) (S.family.metric t) (f t) x) +
          f t x - (Module.finrank ℝ E : ℝ) / 2 - W| * Real.exp (α * f t x)
            ∂conjugateKernelMeasure S.family.metric K T p t) ≤ ε) ∧
    (r⁻¹ ^ 2 * (∫ t in band, ∫ x,
      |deriv (fun s => (T - s) * f s x) t -
        sliceLaplacian S.family.metric t (fun y => (T - t) * f t y) x +
          (Module.finrank ℝ E : ℝ) / 2 + W| * Real.exp (α * f t x)
            ∂conjugateKernelMeasure S.family.metric K T p t) ≤ ε) ∧
    (r⁻¹ ^ 2 * (∫ t in band, ∫ x,
      |-(T - t) * (normGradSqFun (S.family.metric t) (f t) x +
        metricScalarAt (S.family.metric t) x) + f t x - W| * Real.exp (α * f t x)
          ∂conjugateKernelMeasure S.family.metric K T p t) ≤ ε) ∧
    ∀ t ∈ band, (∫ x,
      |(T - t) * (2 * laplacian (LeviCivita (S.family.metric t)) (S.family.metric t) (f t) x -
        normGradSqFun (S.family.metric t) (f t) x + metricScalarAt (S.family.metric t) x) +
          f t x - (Module.finrank ℝ E : ℝ) - W| * Real.exp (α * f t x)
            ∂conjugateKernelMeasure S.family.metric K T p t) ≤ ε := by
  by_cases hlt : ε < 1
  · exact h.almost_soliton_identities_on_interval_all_dimensions
      hinterval hregular hflow hK ⟨hε, hlt⟩ hsmall hα hanchor
  by_cases heq : ε = 1
  · subst ε
    have hb : Icc (splittingStart T 1 r) (splittingEnd T 1 r) = {T - r ^ 2} := by
      simp only [splittingStart, splittingEnd, inv_one, one_mul, Icc_self]
    dsimp only
    rw [hb]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [(singletonTimeEvidence _ _).2]
      exact zero_le_one
    · rw [(singletonTimeEvidence _ _).2, mul_zero]
      exact zero_le_one
    · rw [(singletonTimeEvidence _ _).2, mul_zero]
      exact zero_le_one
    · rw [(singletonTimeEvidence _ _).2, mul_zero]
      exact zero_le_one
    · intro t ht
      rw [mem_singleton_iff] at ht
      subst t
      exact (singletonSpatialBound hinterval hregular hflow hK h hsmall hα hanchor).2
  · have hb := targetBand_empty (T := T) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq))
      h.radius_pos
    dsimp only
    simp only [hb, setIntegral_empty, mul_zero]
    exact ⟨hε.le, hε.le, hε.le, hε.le, fun _ ht => False.elim ht⟩

end RicciFlow.Bamler.Structure

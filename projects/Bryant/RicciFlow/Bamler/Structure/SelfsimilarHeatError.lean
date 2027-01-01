/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.DistanceExpansionError
import RicciFlow.Bamler.Structure.WeightedScalarTraceSoliton
import RicciFlow.Bamler.Structure.WeightedHeatSoliton

/-! # The heat-test source budget from almost-selfsimilarity -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- On every ordered subinterval of the target band, the actual source
budget is controlled by the two previously proved vanishing scalar
moduli and the scalar lower-bound cost. No error integral is assumed. -/
theorem IsAlmostSelfsimilar.integral_heat_error_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T δ ε r Y m A κ u v : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hsmall : δ ≤ ε / 2)
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p)
    (hm : 0 < m) (hA : 0 ≤ A) (huv : u ≤ v)
    (hsub : Icc u v ⊆ Icc (splittingStart T ε r) (splittingEnd T ε r)) :
    (∫ t in u..v, selfsimilarHeatErrorIntegral S.base.metric K T p
      (pointedNashEntropy S.base.metric K (T - r ^ 2) T p) m A κ t) ≤
      (r ^ 2 / m) * (ε⁻¹ * weightedScalarSolitonError (Module.finrank ℝ E) Y δ) +
        (A * r ^ 2 / m) * weightedScalarTraceSolitonError (Module.finrank ℝ E) Y ε δ +
        κ * A ^ 2 * (v - u) := by
  let f := fun t => kernelPotential S.base.metric K t T p
  let ν := fun t => conjugateKernelMeasure S.base.metric K T p t
  let W := pointedNashEntropy S.base.metric K (T - r ^ 2) T p
  let F₀ := fun t => ∫ x, |perelmanDifferentialBracket (S.base.metric t) (T - t) (f t) x - W| ∂ν t
  let F₄ := fun t => ∫ x, |-(T - t) * (normGradSqFun (S.base.metric t) (f t) x +
    metricScalarAt (S.base.metric t) x) + f t x - W| ∂ν t
  let band := Icc (splittingStart T ε r) (splittingEnd T ε r)
  have hα : (0 : ℝ) ∈ Icc 0 (1 / (5120 * ((Module.finrank ℝ E : ℝ) + 2))) :=
    ⟨le_rfl, by positivity⟩
  have hP := h.weighted_scalar_error_integrable_and_le hS hK hg ha hTb hflow hcarrier
    hε hsmall hα hanchor
  simp only [zero_mul, Real.exp_zero, mul_one, SolutionOn.family_metric] at hP
  change IntegrableOn F₀ band ∧ r⁻¹ ^ 2 * (∫ t in band, F₀ t) ≤
    ε⁻¹ * weightedScalarSolitonError (Module.finrank ℝ E) Y δ at hP
  have hQi : IntegrableOn F₄ band := by
    have hh := (h.weighted_scalar_trace_error_integrable_and_le hS hK hg ha hTb hflow hcarrier
      hε hsmall hα hanchor 2).1
    simp only [zero_mul, Real.exp_zero, mul_one, SolutionOn.family_metric] at hh
    convert hh using 1
    funext t
    apply integral_congr_ae
    filter_upwards with x
    congr 1
    unfold perelmanDifferentialBracket kernelSolitonTrace
    dsimp only [f, W]
    ring
  have hQb := (h.integral_exp_scalar_soliton_errors_le hS hK hg ha hTb hflow hcarrier
    hε hsmall hα hanchor).2
  simp only [zero_mul, Real.exp_zero, mul_one, SolutionOn.family_metric] at hQb
  change r⁻¹ ^ 2 * (∫ t in band, F₄ t) ≤
    weightedScalarTraceSolitonError (Module.finrank ℝ E) Y ε δ at hQb
  have hmono {F : ℝ → ℝ} (hi : IntegrableOn F band) (h0 : ∀ t, 0 ≤ F t) :
      (∫ t in u..v, F t) ≤ ∫ t in band, F t := by
    rw [intervalIntegral.integral_of_le huv, ← integral_Icc_eq_integral_Ioc]
    apply setIntegral_mono_set hi
    · exact Eventually.of_forall (fun t => h0 t)
    · exact Eventually.of_forall hsub
  have hPsub := mul_le_mul_of_nonneg_left
    (hmono hP.1 (fun t => integral_nonneg fun _ => abs_nonneg _)) (sq_nonneg r⁻¹)
  have hQsub := mul_le_mul_of_nonneg_left
    (hmono hQi (fun t => integral_nonneg fun _ => abs_nonneg _)) (sq_nonneg r⁻¹)
  have hrr : r ^ 2 * r⁻¹ ^ 2 = 1 := by field_simp [h.radius_pos.ne']
  have hPb := mul_le_mul_of_nonneg_left (hPsub.trans hP.2) (sq_nonneg r)
  have hQ := mul_le_mul_of_nonneg_left (hQsub.trans hQb) (sq_nonneg r)
  simp only [← mul_assoc, hrr, one_mul] at hPb hQ
  have hδε : δ < ε := by linarith only [hsmall, hε.1]
  have hs : a < splittingStart T ε r := ha.trans_lt
    (sub_lt_sub_left (mul_lt_mul_of_pos_right
      ((inv_lt_inv₀ hε.1 h.epsilon_pos).mpr hδε) (sq_pos_of_pos h.radius_pos)) T)
  have hend : splittingEnd T ε r < T := (splitting_time_order (T := T) hε.1 hε.2 h.radius_pos).2
  have htime (t : ℝ) (ht : t ∈ Icc u v) : t ∈ Ioo a T :=
    ⟨hs.trans_le (hsub ht).1, (hsub ht).2.trans_lt hend⟩
  have hPi' : IntervalIntegrable F₀ volume u v :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le huv).2 (hP.1.mono_set hsub)
  have hQi' : IntervalIntegrable F₄ volume u v :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le huv).2 (hQi.mono_set hsub)
  have hsplit : (∫ t in u..v, selfsimilarHeatErrorIntegral S.base.metric K T p W m A κ t) =
      (1 / m) * (∫ t in u..v, F₀ t) + (A / m) * (∫ t in u..v, F₄ t) +
        κ * A ^ 2 * (v - u) := by
    calc
      _ = ∫ t in u..v, (1 / m) * F₀ t + (A / m) * F₄ t + κ * A ^ 2 := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le huv]
        intro t ht
        exact selfsimilarHeatErrorIntegral_eq hK (htime t ht).1.le (htime t ht).2 hTb p W m A κ
      _ = _ := by
        rw [intervalIntegral.integral_add ((hPi'.const_mul _).add (hQi'.const_mul _))
          intervalIntegrable_const,
          intervalIntegral.integral_add (hPi'.const_mul _) (hQi'.const_mul _)]
        simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
          smul_eq_mul]
        ring
  rw [hsplit]
  have h₀ := mul_le_mul_of_nonneg_left hPb (one_div_nonneg.mpr hm.le)
  have h₄ := mul_le_mul_of_nonneg_left hQ (div_nonneg hA hm.le)
  simp only [div_eq_mul_inv] at h₀ h₄ ⊢
  nlinarith only [h₀, h₄]

end RicciFlow.Bamler.Structure

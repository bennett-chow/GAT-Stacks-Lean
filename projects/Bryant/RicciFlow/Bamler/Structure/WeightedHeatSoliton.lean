/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.WeightedScalarSoliton
import RicciFlow.Bamler.Entropy.PointedScalarSolitonIntegral
import RicciFlow.Bamler.Entropy.PointedScaledPotential

/-! # The time-integrated weighted bracket and heat-operator errors -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

/-- A threshold for the scale-normalized heat-operator identity. -/
def weightedHeatSolitonThreshold (n : ℕ) (Y ε : ℝ) : ℝ :=
  min (ε / 2) (weightedScalarSolitonThreshold n Y (ε ^ 2))

theorem weightedHeatSolitonThreshold_pos (n : ℕ) (Y : ℝ) {ε : ℝ} (hε : 0 < ε) :
    0 < weightedHeatSolitonThreshold n Y ε :=
  lt_min (div_pos hε (by norm_num))
    (weightedScalarSolitonThreshold_pos n Y (sq_pos_of_pos hε))

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The weighted bracket error is integrable in physical time, and its
scale-normalized integral is controlled by the uniform scalar modulus. -/
theorem IsAlmostSelfsimilar.weighted_scalar_error_integrable_and_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T δ ε r α Y : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hsmall : δ ≤ ε / 2)
    (hα : α ∈ Icc (0 : ℝ) (1 / (5120 * ((Module.finrank ℝ E : ℝ) + 2))))
    (hanchor : -Y ≤ pointedNashEntropy S.family.metric K (T - r ^ 2) T p) :
    let F := fun t =>
      let f := kernelPotential S.family.metric K t T p
      ∫ x, |perelmanDifferentialBracket (S.family.metric t) (T - t) f x -
        pointedNashEntropy S.family.metric K (T - r ^ 2) T p| * Real.exp (α * f x)
          ∂conjugateKernelMeasure S.family.metric K T p t
    IntegrableOn F (Icc (splittingStart T ε r) (splittingEnd T ε r)) ∧
      r⁻¹ ^ 2 * (∫ t in Icc (splittingStart T ε r) (splittingEnd T ε r), F t) ≤
        ε⁻¹ * weightedScalarSolitonError (Module.finrank ℝ E) Y δ := by
  let W := pointedNashEntropy S.family.metric K (T - r ^ 2) T p
  let F := fun t => ∫ x,
    |perelmanDifferentialBracket (S.family.metric t) (T - t)
      (kernelPotential S.family.metric K t T p) x - W| *
        Real.exp (α * kernelPotential S.family.metric K t T p x)
          ∂conjugateKernelMeasure S.family.metric K T p t
  let C := weightedScalarSolitonError (Module.finrank ℝ E) Y δ
  have hC : 0 ≤ C := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hδε : δ < ε := by linarith only [hsmall, hε.1]
  have hs : a < splittingStart T ε r := ha.trans_lt
    (sub_lt_sub_left (mul_lt_mul_of_pos_right
      ((inv_lt_inv₀ hε.1 h.epsilon_pos).mpr hδε) (sq_pos_of_pos h.radius_pos)) T)
  obtain ⟨hsd, hdT⟩ := splitting_time_order (T := T) hε.1 hε.2 h.radius_pos
  have hband : Icc (splittingStart T ε r) (splittingEnd T ε r) ⊆ Ioo a T :=
    fun t ht => ⟨hs.trans_le ht.1, ht.2.trans_lt hdT⟩
  have hc := integral_exp_kernelPotential_scalar_soliton_error_continuousOn S hS hK hg hTb
    (Ioo_subset_Icc_self.trans hcarrier) p W 0 α
  have hFc : ContinuousOn F (Icc (splittingStart T ε r) (splittingEnd T ε r)) := by
    simpa only [F, zero_mul, sub_zero, SolutionOn.family_metric] using hc.mono hband
  have hFi := hFc.integrableOn_Icc (μ := volume)
  refine ⟨hFi, ?_⟩
  have hbound : (∫ t in Icc (splittingStart T ε r) (splittingEnd T ε r), F t) ≤
      (splittingEnd T ε r - splittingStart T ε r) * C := by
    calc
      _ ≤ ∫ _t in Icc (splittingStart T ε r) (splittingEnd T ε r), C := by
        apply integral_mono_ae hFi (integrable_const C)
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        exact h.integral_exp_abs_bracket_sub_le hS hK hg ha hTb hflow hcarrier
          hε hsmall hα hanchor ht
      _ = _ := by rw [setIntegral_const, Real.volume_real_Icc_of_le hsd.le, smul_eq_mul]
  have hlen : splittingEnd T ε r - splittingStart T ε r ≤ ε⁻¹ * r ^ 2 := by
    dsimp only [splittingEnd, splittingStart]
    nlinarith only [mul_nonneg hε.1.le (sq_nonneg r)]
  have hi := mul_le_mul_of_nonneg_left
    (hbound.trans (mul_le_mul_of_nonneg_right hlen hC)) (sq_nonneg r⁻¹)
  have heq : r⁻¹ ^ 2 * (ε⁻¹ * r ^ 2 * C) = ε⁻¹ * C := by
    field_simp [h.radius_pos.ne']
  exact hi.trans_eq heq

/-- The third weighted almost-soliton integrand is the actual heat
operator of `τf`. Its normalized time integral has the same bound as
the bracket error, with no independent evolution or integrability premise. -/
theorem IsAlmostSelfsimilar.integral_exp_scaled_potential_heat_error_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T δ ε r α Y : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hsmall : δ ≤ ε / 2)
    (hα : α ∈ Icc (0 : ℝ) (1 / (5120 * ((Module.finrank ℝ E : ℝ) + 2))))
    (hanchor : -Y ≤ pointedNashEntropy S.family.metric K (T - r ^ 2) T p) :
    r⁻¹ ^ 2 * (∫ t in Icc (splittingStart T ε r) (splittingEnd T ε r),
      ∫ x, |deriv (fun s => (T - s) * kernelPotential S.family.metric K s T p x) t -
        sliceLaplacian S.family.metric t
          (fun y => (T - t) * kernelPotential S.family.metric K t T p y) x +
        (Module.finrank ℝ E : ℝ) / 2 +
          pointedNashEntropy S.family.metric K (T - r ^ 2) T p| *
            Real.exp (α * kernelPotential S.family.metric K t T p x)
              ∂conjugateKernelMeasure S.family.metric K T p t) ≤
      ε⁻¹ * weightedScalarSolitonError (Module.finrank ℝ E) Y δ := by
  have hδε : δ < ε := by linarith only [hsmall, hε.1]
  have hs : a < splittingStart T ε r := ha.trans_lt
    (sub_lt_sub_left (mul_lt_mul_of_pos_right
      ((inv_lt_inv₀ hε.1 h.epsilon_pos).mpr hδε) (sq_pos_of_pos h.radius_pos)) T)
  have hdT := (splitting_time_order (T := T) hε.1 hε.2 h.radius_pos).2
  have hh := (h.weighted_scalar_error_integrable_and_le hS hK hg ha hTb
    hflow hcarrier hε hsmall hα hanchor).2
  convert hh using 1
  congr 1
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  apply integral_congr_ae
  filter_upwards with x
  have he := scaled_kernelPotential_heat_eq_bracket S hS hflow hg hK
    ⟨hs.trans_le ht.1, ht.2.trans_lt hdT⟩ hTb p x
  dsimp only at he
  simp only [SolutionOn.family_metric] at he ⊢
  rw [he]
  congr 1
  rw [show -perelmanDifferentialBracket (S.base.metric t) (T - t)
      (kernelPotential S.base.metric K t T p) x - (Module.finrank ℝ E : ℝ) / 2 +
        (Module.finrank ℝ E : ℝ) / 2 + pointedNashEntropy S.base.metric K (T - r ^ 2) T p =
      -(perelmanDifferentialBracket (S.base.metric t) (T - t)
        (kernelPotential S.base.metric K t T p) x -
          pointedNashEntropy S.base.metric K (T - r ^ 2) T p) by ring, abs_neg]

/-- The exact epsilon bound in `eq_alm_ss_identity_3`, at arbitrary radius
and base time, from an explicit positive threshold. -/
theorem IsAlmostSelfsimilar.integral_exp_scaled_potential_heat_error_le_of_le_threshold
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T δ ε r α Y : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hsmall : δ ≤ weightedHeatSolitonThreshold (Module.finrank ℝ E) Y ε)
    (hα : α ∈ Icc (0 : ℝ) (1 / (5120 * ((Module.finrank ℝ E : ℝ) + 2))))
    (hanchor : -Y ≤ pointedNashEntropy S.family.metric K (T - r ^ 2) T p) :
    r⁻¹ ^ 2 * (∫ t in Icc (splittingStart T ε r) (splittingEnd T ε r),
      ∫ x, |deriv (fun s => (T - s) * kernelPotential S.family.metric K s T p x) t -
        sliceLaplacian S.family.metric t
          (fun y => (T - t) * kernelPotential S.family.metric K t T p y) x +
        (Module.finrank ℝ E : ℝ) / 2 +
          pointedNashEntropy S.family.metric K (T - r ^ 2) T p| *
            Real.exp (α * kernelPotential S.family.metric K t T p x)
              ∂conjugateKernelMeasure S.family.metric K T p t) ≤ ε := by
  have hh := h.integral_exp_scaled_potential_heat_error_le hS hK hg ha hTb hflow hcarrier
    hε (hsmall.trans (min_le_left _ _)) hα hanchor
  have hb := weightedScalarSolitonError_le_of_le_threshold (Module.finrank ℝ E) Y
    (sq_pos_of_pos hε.1) (hsmall.trans (min_le_right _ _))
  have heq : ε⁻¹ * ε ^ 2 = ε := by field_simp [hε.1.ne']
  exact hh.trans ((mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hε.1.le)).trans_eq heq)

end RicciFlow.Bamler.Structure

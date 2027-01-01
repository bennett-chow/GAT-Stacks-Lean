/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Basic
import RicciFlow.Bamler.MetricFlow.GaussianCalculus
import Mathlib.Tactic.FieldSimp

/-!
# Lipschitz preservation under metric-flow heat evolution

Apply Gaussian regularization to the transform Phi(epsilon*u), differentiate
at epsilon=0, and use dominated differentiation by the integrable bound
gaussianSlope*abs(u). No inverse profile or boundedness of u is needed.
-/

open MeasureTheory ProbabilityTheory Set Function Filter Metric
open scoped ENNReal Topology
universe u
namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- Heat evolution of a Gaussian-profile transform preserves its initial Lipschitz upper
bound after multiplication by the maximal profile slope. -/
theorem lipschitzWith_heat_gaussianProfile (F : MetricFlow.{u} I)
    (s t : I) (hst : s < t) {K : NNReal} (hK : 0 < K)
    (u : F.Slice s → ℝ) (hu : LipschitzWith K u) :
    LipschitzWith (gaussianSlope * K)
      (fun x => ∫ y, gaussianProfile (u y) ∂F.kernel s t hst.le x) := by
  have hi : LipschitzWith (NNReal.sqrt (K⁻¹ ^ 2))⁻¹ u := by
    simpa only [NNReal.sqrt_sq,inv_inv] using hu
  rcases F.gaussian_regularization s t hst (K⁻¹ ^ 2) (fun y => gaussianProfile (u y))
    (continuous_gaussianProfile.measurable.comp hu.continuous.measurable)
    (fun y => ⟨(gaussianProfile_mem_Ioo _).1.le,(gaussianProfile_mem_Ioo _).2.le⟩)
    (fun _ => ⟨u,hi,fun _ => rfl⟩) with hc | hf
  · obtain ⟨c,hc⟩ := hc
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [hc,dist_self]
    positivity
  · obtain ⟨f,hf,heq⟩ := hf
    have hroot : K⁻¹ ≤ NNReal.sqrt (Real.toNNReal ((t : ℝ)-(s : ℝ)) + K⁻¹^2) := by
      calc
        K⁻¹ = NNReal.sqrt (K⁻¹^2) := (NNReal.sqrt_sq _).symm
        _ ≤ NNReal.sqrt (Real.toNNReal ((t : ℝ)-(s : ℝ)) + K⁻¹^2) :=
          NNReal.sqrt_le_sqrt.mpr le_add_self
    have hinv : (NNReal.sqrt (Real.toNNReal ((t : ℝ)-(s : ℝ)) + K⁻¹^2))⁻¹ ≤ K := by
      calc
        _ ≤ (K⁻¹)⁻¹ := (inv_le_inv₀ (lt_of_lt_of_le (inv_pos.mpr hK) hroot)
          (inv_pos.mpr hK)).mpr hroot
        _ = K := inv_inv K
    have h := (lipschitzWith_gaussianProfile.comp hf).weaken
      (mul_le_mul_of_nonneg_left hinv (show 0 ≤ gaussianSlope from bot_le))
    simpa only [Function.comp_def,← heq] using h
end Bamler.MetricFlow

namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- Heat evolution preserves a strictly positive Lipschitz constant. -/
theorem lipschitzWith_heat_of_pos (F : MetricFlow.{u} I) (s t : I) (hst : s < t)
    {L : NNReal} (hL : 0 < L) (u : F.Slice s → ℝ) (hu : LipschitzWith L u)
    (hi : ∀ x, Integrable u (F.kernel s t hst.le x)) :
    LipschitzWith L (fun x => ∫ y, u y ∂F.kernel s t hst.le x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hd := (hasDerivAt_integral_gaussianProfile_mul_zero (F.kernel s t hst.le x) u
    hu.continuous.measurable (hi x)).sub
    (hasDerivAt_integral_gaussianProfile_mul_zero (F.kernel s t hst.le y) u
      hu.continuous.measurable (hi y))
  have hlim := (hd.tendsto_slope_zero.mono_left
    (nhdsWithin_mono (0 : ℝ)
      (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun ε hε => ne_of_gt hε))).norm
  have hb : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ‖ε⁻¹ * ((∫ z, gaussianProfile (ε*u z) ∂F.kernel s t hst.le x) -
        (∫ z, gaussianProfile (ε*u z) ∂F.kernel s t hst.le y))‖ ≤
        (gaussianSlope : ℝ) * (L : ℝ) * dist x y := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε' : 0 < ε := hε
    have hK : 0 < ε.toNNReal * L := mul_pos (Real.toNNReal_pos.mpr hε') hL
    have hscaled : LipschitzWith (ε.toNNReal * L) (fun z => ε*u z) := by
      apply LipschitzWith.of_dist_le_mul
      intro a b
      have hh := mul_le_mul_of_nonneg_left (hu.dist_le_mul a b) hε'.le
      simpa only [Real.dist_eq,← mul_sub,abs_mul,abs_of_pos hε',
        NNReal.coe_mul,Real.coe_toNNReal ε hε'.le,mul_assoc] using hh
    have hh := (lipschitzWith_heat_gaussianProfile F s t hst hK _ hscaled).dist_le_mul x y
    rw [NNReal.coe_mul,NNReal.coe_mul,Real.coe_toNNReal ε hε'.le] at hh
    rw [norm_mul,Real.norm_eq_abs,abs_inv,abs_of_pos hε']
    apply (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hε'.le)).trans_eq
    field_simp
  have hbound := le_of_tendsto (by
    simpa [smul_eq_mul] using hlim) hb
  have hc : 0 < (gaussianSlope : ℝ) := gaussianSlope_pos
  have hout : (gaussianSlope : ℝ) *
      |(∫ z, u z ∂F.kernel s t hst.le x) - (∫ z, u z ∂F.kernel s t hst.le y)| ≤
      (gaussianSlope : ℝ) * ((L : ℝ) * dist x y) := by
    simpa only [← mul_sub,norm_mul,Real.norm_eq_abs,abs_mul,abs_of_pos hc,mul_assoc] using hbound
  simpa only [Real.dist_eq] using (mul_le_mul_iff_right₀ hc).mp hout
end Bamler.MetricFlow
namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- Heat evolution preserves every Lipschitz constant, including zero and equal times,
whenever the function is integrable against each transition row. -/
theorem lipschitzWith_heat (F : MetricFlow.{u} I) (s t : I) (hst : s ≤ t)
    {L : NNReal} (u : F.Slice s → ℝ) (hu : LipschitzWith L u)
    (hi : ∀ x, Integrable u (F.kernel s t hst x)) :
    LipschitzWith L (fun x => ∫ y, u y ∂F.kernel s t hst x) := by
  rcases lt_or_eq_of_le hst with hst' | rfl
  · rcases (show 0 ≤ L from bot_le).eq_or_lt with hL | hL
    · apply LipschitzWith.of_dist_le_mul
      intro x y
      obtain ⟨z,_⟩ := (Filter.Eventually.of_forall (fun _ : F.Slice s => True.intro) :
        ∀ᵐ _ ∂F.kernel s t hst x, True).exists
      have hconst (w : F.Slice s) : u w = u z := by
        have hh := hu.dist_le_mul w z
        rw [← hL] at hh
        simpa using hh
      simpa [hconst] using mul_nonneg L.property (dist_nonneg : 0 ≤ dist x y)
    · exact lipschitzWith_heat_of_pos F s t hst' hL u hu hi
  · simpa only [F.kernel_refl,Kernel.id_apply,integral_dirac] using hu
end Bamler.MetricFlow

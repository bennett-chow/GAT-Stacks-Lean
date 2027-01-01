/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.Compactness.StrongL2
import DifferentialGeometry.Analysis.Integration.Integral.LocalIntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # Identifying the strong limits as derivatives of the Lipschitz limit metric -/

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff NNReal
namespace DifferentialGeometry.HarmonicRadius
open Tensor.Coordinates

theorem StrongL2.identify_partial {n : ℕ} {V : Set (Coordinates n)} (hV : IsOpen V)
    {u : ℕ → Coordinates n → ℝ} {f D : Coordinates n → ℝ} {C : ℝ≥0}
    (k : ModelIndex n) (hu : ∀ i, ContDiffOn ℝ ∞ (u i) V) (hf : LipschitzOnWith C f V)
    (H : StrongL2 (volume.restrict V) u f)
    (J : StrongL2 (volume.restrict V) (fun i => partialDeriv k (u i)) D) :
    StrongL2 (volume.restrict V) (fun i => partialDeriv k (u i)) (partialDeriv k f) := by
  let v := modelBasis n k
  obtain ⟨F, hF, heq⟩ := hf.extend_real
  have hline : (fun x => lineDeriv ℝ F x v) =ᵐ[volume.restrict V] partialDeriv k f := by
    filter_upwards [ae_restrict_mem hV.measurableSet,
      ae_restrict_of_ae (μ := volume) (hF.ae_differentiableAt (μ := volume))] with x hx hFx
    rw [hFx.lineDeriv_eq_fderiv]
    exact congrArg (fun L : Coordinates n →L[ℝ] ℝ => L v)
      ((Filter.eventuallyEq_of_mem (hV.mem_nhds hx) heq).fderiv_eq).symm
  have hdl := (hF.memLp_lineDeriv (μ := volume.restrict V) v).locallyIntegrable le_top
  have hweak (φ : Coordinates n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
      (hφs : tsupport φ ⊆ V) :
      (∫ x in V, D x * φ x) = ∫ x in V, lineDeriv ℝ F x v * φ x := by
    have hφm := (hφ.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume) hφc).restrict V
    have hhφ := (hφ.continuous_fderiv (by simp)).clm_apply (continuous_const (y := v))
    have hdφm := (hhφ.memLp_of_hasCompactSupport (p := 2) (μ := volume)
      (hφc.fderiv_apply ℝ v)).restrict V
    have hleft := H.integral_mul (.const hdφm)
    have hright := (J.integral_mul (.const hφm)).neg
    have hsame (i) : (∫ x in V, u i x * fderiv ℝ φ x v) = -∫ x in V, partialDeriv k (u i) x * φ x :=
      Analysis.integral_mul_fderiv_eq_neg_fderiv_mul_of_contDiffOn hV ((hu i).of_le (by simp))
        (hφ.of_le (by simp)) hφc hφs v
    have heq' := tendsto_nhds_unique (hleft.congr hsame) hright
    have hlim := Analysis.integral_mul_fderiv_eq_neg_lineDeriv_mul_of_locallyLipschitzOn
      (μ := volume) (Ω := V) hF.locallyLipschitz.locallyLipschitzOn (hφ.of_le (by simp)) hφc hφs v
    have hh : (∫ x in V, F x * fderiv ℝ φ x v) = ∫ x in V, f x * fderiv ℝ φ x v :=
      setIntegral_congr_fun hV.measurableSet fun x hx => by rw [← heq hx]
    linarith
  apply J.congr (fun _ => .rfl) (EventuallyEq.trans _ hline)
  suffices h : ∀ᵐ x ∂volume.restrict V, D x - lineDeriv ℝ F x v = 0 from
    h.mono fun _ hx => sub_eq_zero.mp hx
  rw [ae_restrict_iff' hV.measurableSet]
  apply hV.ae_eq_zero_of_integral_contDiff_smul_eq_zero (f := fun x => D x - lineDeriv ℝ F x v)
    (locallyIntegrableOn_of_locallyIntegrable_restrict
      ((J.limit.locallyIntegrable (by norm_num)).sub hdl))
  intro φ hφ hφc hφs
  have hs (x : Coordinates n) (hx : x ∉ V) : φ x • (D x - lineDeriv ℝ F x v) = 0 := by
    have hh : φ x = 0 := by_contra fun H => hx (hφs (subset_tsupport φ H))
    rw [hh, zero_smul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs]
  simp only [smul_eq_mul, mul_sub]
  have hInt (G : Coordinates n → ℝ) (h : LocallyIntegrable G (volume.restrict V)) :
      IntegrableOn (fun x => φ x * G x) V :=
    h.integrable_smul_left_of_hasCompactSupport hφ.continuous hφc
  rw [integral_sub (hInt _ (J.limit.locallyIntegrable (by norm_num))) (hInt _ hdl)]
  simpa only [mul_comm, sub_eq_zero] using hweak φ hφ hφc hφs

end DifferentialGeometry.HarmonicRadius

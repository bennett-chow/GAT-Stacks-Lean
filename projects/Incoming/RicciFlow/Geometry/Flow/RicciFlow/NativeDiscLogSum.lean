/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPowerBound

/-! # Levi form of a finite logarithmic sum -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- Positivity on a nonzero finite holomorphic family in the
same real Hessian normalization used by the disc estimate. -/
def nativeDiscLogSumContract : Prop :=
  ∀ {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype ι]
    (a : ι → E → ℂ) (x : E), (∀ j, ContDiffAt ℂ 2 (a j) x) →
    (∃ j, a j x ≠ 0) →
    let u := fun y => Real.log (∑ j, ‖a j y‖ ^ 2)
    ContDiffAt ℝ 2 u x ∧ ∀ v, 0 ≤ nativeDiscLevi u x v

open InnerProductSpace FCapacityCanonicalApproximation
open scoped ComplexConjugate
open private disk_hessian_sum from RicciFlow.Geometry.Flow.RicciFlow.NativeStrictDisk

private lemma disc_log_contact (G : ℂ → ℂ) (u : ℂ → ℝ) (hg : ContDiffAt ℂ 2 G 0)
    (hn : G 0 ≠ 0) (hu : ContDiffAt ℝ 2 u 0)
    (hm : IsLocalMax ((2 : ℝ) • (fun z => Real.log ‖G z‖) + (-1 : ℝ) • u) 0) :
    0 ≤ fderiv ℝ (fderiv ℝ u) 0 1 1 + fderiv ℝ (fderiv ℝ u) 0 Complex.I Complex.I := by
  have he : ∀ᶠ z in 𝓝 0, DifferentiableAt ℂ G z :=
    (hg.eventually (by decide)).mono fun _ h => h.differentiableAt (by decide)
  have ha : AnalyticAt ℂ G 0 :=
    DifferentiableOn.analyticAt (fun _ h => DifferentiableAt.differentiableWithinAt h) he
  let l := fun z => Real.log ‖G z‖
  have hh : HarmonicAt l 0 := ha.harmonicAt_log_norm hn
  have hl := hh.2.eq_of_nhds
  simp only [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at hl
  have hf : ContDiffAt ℝ 2 ((2 : ℝ) • l + (-1 : ℝ) • u) 0 :=
    (hh.1.const_smul (2 : ℝ)).add (hu.const_smul (-1 : ℝ))
  change IsLocalMax ((2 : ℝ) • l + (-1 : ℝ) • u) 0 at hm
  have hx := add_nonpos (fderiv_fderiv_apply_self_nonpos_of_isLocalMax hm hf 1)
    (fderiv_fderiv_apply_self_nonpos_of_isLocalMax hm hf Complex.I)
  rw [disk_hessian_sum 2 (-1) hh.1 hu] at hx
  simp only [add_apply, smul_apply, smul_eq_mul] at hx
  linarith only [hx, hl]

private lemma disc_log_support {ι : Type*} [Fintype ι] (a : ι → ℂ → ℂ)
    (ha : ∀ j, ContDiffAt ℂ 2 (a j) 0) (hp : 0 < ∑ j, ‖a j 0‖ ^ 2)
    (u : ℂ → ℝ) (hu : ContDiffAt ℝ 2 u 0) (he : ∀ z, u z = Real.log (∑ j, ‖a j z‖ ^ 2)) :
    0 ≤ fderiv ℝ (fderiv ℝ u) 0 1 1 + fderiv ℝ (fderiv ℝ u) 0 Complex.I Complex.I := by
  let S := fun z => ∑ j, ‖a j z‖ ^ 2
  let G := fun z => ∑ j, conj (a j 0) * a j z
  have hg : ContDiffAt ℂ 2 G 0 := ContDiffAt.sum fun j _ => contDiffAt_const.mul (ha j)
  have h0 : ‖G 0‖ = S 0 := by
    have h : G 0 = (S 0 : ℂ) := by simp [G, S, Complex.conj_mul']
    rw [h, Complex.norm_real, Real.norm_of_nonneg hp.le]
  have hpos : 0 < S 0 := hp
  have hn := norm_pos_iff.mp (h0.symm ▸ hpos : 0 < ‖G 0‖)
  refine disc_log_contact G u hg hn hu ?_
  have hs : ContinuousAt S 0 :=
    tendsto_finsetSum _ fun j _ => ((ha j).continuousAt.norm.pow 2).tendsto
  filter_upwards [hs.eventually (lt_mem_nhds hpos),
    hg.continuousAt.eventually (eventually_ne_nhds hn)] with z hz hz'
  have ht : ‖G z‖ ≤ ∑ j, ‖a j 0‖ * ‖a j z‖ := by
    simpa [G, norm_mul] using norm_sum_le Finset.univ (fun j => conj (a j 0) * a j z)
  have hl : ‖G z‖ ^ 2 ≤ S 0 * S z := (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq _ (fun j => ‖a j 0‖) (fun j => ‖a j z‖))
  have hb := Real.log_le_log (pow_pos (norm_pos_iff.mpr hz') 2) hl
  rw [Real.log_pow, Real.log_mul hpos.ne' (ne_of_gt hz), Nat.cast_ofNat] at hb
  change 2 * Real.log ‖G z‖ + -1 * u z ≤ 2 * Real.log ‖G 0‖ + -1 * u 0
  rw [he, he, h0]
  change 2 * Real.log ‖G z‖ + -1 * Real.log (S z) ≤ 2 * Real.log (S 0) + -1 * Real.log (S 0)
  linarith only [hb]

/-- On each complex line freeze the scalar projection onto the
center value. The touching logarithm is harmonic there. -/
theorem native_disc_log_sum : nativeDiscLogSumContract := by
  intro E ι _ _ _ a x ha hn u
  obtain ⟨j, hj⟩ := hn
  have hp : 0 < ∑ i, ‖a i x‖ ^ 2 :=
    Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨j, Finset.mem_univ _, by positivity⟩
  have hd : ContDiffAt ℝ 2 (fun y => ∑ i, ‖a i y‖ ^ 2) x :=
    ContDiffAt.sum fun i _ => ((ha i).restrict_scalars ℝ).norm_sq ℂ
  have hu : ContDiffAt ℝ 2 u x := hd.log hp.ne'
  refine ⟨hu, ?_⟩
  intro v
  let T := fun z : ℂ => x + z • v
  have h₀ : x + (0 : ℂ) • v = x := by simp
  have ht (i) : ContDiffAt ℂ 2 (a i ∘ T) 0 :=
    (show ContDiffAt ℂ 2 (a i) (T 0) by simpa [T] using ha i).comp 0 (by unfold T; fun_prop)
  obtain ⟨hc, he⟩ := native_disc_metric u x v 0 (h₀.symm ▸ hu)
  have h := disc_log_support (fun i => a i ∘ T) ht (by simpa [T] using hp) _ hc (fun _ => rfl)
  rw [h₀] at he
  linarith only [h, he]

end DifferentialGeometry.PDE.RicciFlow
end

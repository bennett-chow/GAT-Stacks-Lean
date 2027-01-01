/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Parametrix.ParabolicScaledJets
import RicciFlow.Analysis.Heat.Parametrix.GaussianNormalizedJets

/-! # Sharp Gaussian tensor control after actual parabolic dilation -/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ContDiff Topology
open RicciFlow.Analysis.Calculus
namespace HeatParametrix
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Actual Gaussian amplitude jets after parabolic dilation retain their
principal power and a Gaussian. The assumptions concern only the ordinary
phase and amplitude jets, including the square-root first phase bound. -/
theorem exists_parabolic_gaussian_tensor_bound (a M : ℝ) (hM : 0 ≤ M) (q : ℕ) :
    ∃ C > 0, ∀ (U : Set ((E × ℝ) × ℝ)), IsOpen U →
      ∀ (S A : ((E × ℝ) × ℝ) → ℝ), ContDiffOn ℝ q S U → ContDiffOn ℝ q A U →
      (∀ z ∈ U, 0 < z.2) → ∀ x ∈ U, x.2 ≤ 1 → 0 ≤ S x →
      ‖iteratedFDeriv ℝ 1 S x‖ ≤ M * Real.sqrt (S x) →
      (∀ i, 2 ≤ i → i ≤ q → ‖iteratedFDeriv ℝ i S x‖ ≤ M) →
      (∀ i, i ≤ q → ‖iteratedFDeriv ℝ i A x‖ ≤ M) →
      ‖iteratedFDeriv ℝ q
        ((fun z => z.2 ^ a * Real.exp (-S z / z.2) * A z) ∘ parabolicDilation x.2)
        (parabolicUndilation x.2 x)‖ ≤ C * x.2 ^ a * Real.exp (-S x / (2 * x.2)) := by
  obtain ⟨C, hC, hb⟩ := exists_normalized_gaussian_jet_bound (E := E × ℝ) a M hM q
  refine ⟨C, hC, ?_⟩
  intro U hU S A hS hA htime x hx hx1 hS0 hfirst hSj hAj
  let h := x.2
  have hh : 0 < h := htime x hx
  let T := parabolicDilation (E := E) h
  let y := parabolicUndilation h x
  let V := T ⁻¹' U
  have hV : IsOpen V := hU.preimage T.continuous
  have hTy : T y = x := parabolicDilation_undilation hh x
  have hy : y ∈ V := by change T y ∈ U; rwa [hTy]
  have hy1 : y.2 = 1 := div_self hh.ne'
  have ht (z : (E × ℝ) × ℝ) (hz : z ∈ V) : 0 < z.2 := by
    have hh' := htime (T z) hz
    change 0 < h * z.2 at hh'
    exact (mul_pos_iff_of_pos_left hh).mp hh'
  let S' := fun z => S (T z) / h
  let A' := A ∘ T
  have hS' : ContDiffOn ℝ q S' V :=
    (hS.comp T.contDiff.contDiffOn (fun _ hz => hz)).div_const h
  have hA' : ContDiffOn ℝ q A' V := hA.comp T.contDiff.contDiffOn (fun _ hz => hz)
  have hS'0 : 0 ≤ S' y := by dsimp only [S']; rw [hTy]; exact div_nonneg hS0 hh.le
  have hSj' (i : ℕ) (hi : 1 ≤ i) (hiq : i ≤ q) :
      ‖iteratedFDeriv ℝ i S' y‖ ≤ M * (1 + S' y) := by
    exact parabolic_phase_jet_bound hU hS hh hx1 hy hi hiq
      (hTy.symm ▸ hS0) hM (hTy.symm ▸ hfirst) (hTy.symm ▸ hSj)
  have hAj' (i : ℕ) (hi : i ≤ q) : ‖iteratedFDeriv ℝ i A' y‖ ≤ M :=
    parabolic_amplitude_jet_bound hU hA hh hx1 hy hi hM (hTy.symm ▸ hAj i hi)
  have hb' := hb V hV S' A' hS' hA' ht y hy hy1 hS'0 hSj' hAj'
  let F := fun z : (E × ℝ) × ℝ => z.2 ^ a * Real.exp (-S' z / z.2) * A' z
  have hF : ContDiffOn ℝ q F V :=
    ((contDiffOn_snd.rpow_const_of_ne (fun z hz => (ht z hz).ne')).mul
      ((hS'.neg.div contDiffOn_snd (fun z hz => (ht z hz).ne')).exp)).mul hA'
  have heq : ((fun z : (E × ℝ) × ℝ => z.2 ^ a * Real.exp (-S z / z.2) * A z) ∘ T)
      =ᶠ[𝓝 y] (h ^ a • F) := by
    filter_upwards [hV.mem_nhds hy] with z hz
    change (h * z.2) ^ a * Real.exp (-S (T z) / (h * z.2)) * A (T z) =
      h ^ a * (z.2 ^ a * Real.exp (-(S (T z) / h) / z.2) * A (T z))
    rw [Real.mul_rpow hh.le (ht z hz).le]
    have he : -S (T z) / (h * z.2) = -(S (T z) / h) / z.2 := by ring
    rw [he]
    ring
  rw [(heq.iteratedFDeriv (𝕜 := ℝ) q).self_of_nhds,
    iteratedFDeriv_const_smul_apply (hF.contDiffAt (hV.mem_nhds hy)), norm_smul,
    Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hh a)]
  have hh' := mul_le_mul_of_nonneg_left hb' (Real.rpow_pos_of_pos hh a).le
  have he : -S' y / 2 = -S x / (2 * h) := by dsimp only [S']; rw [hTy]; ring
  rw [he] at hh'
  simpa only [F, mul_comm, mul_left_comm, mul_assoc] using hh'

end HeatParametrix

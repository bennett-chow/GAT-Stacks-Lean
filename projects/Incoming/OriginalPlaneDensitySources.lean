/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativePlaneDensity
import OriginalPathSquareSources

/-! # Uniform projective concentration on all planes -/
noncomputable section
open scoped ComplexConjugate
open Matrix
namespace DifferentialGeometry.PDE.RicciFlow

/-- The first frame vector lifts the evaluation point. The others
span a horizontal tangent plane there. The center w needs no
tangent plane. The chordal distance squared controls the floor. -/
def nativeProjectiveFloorContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {n : ℕ} (v : Fin (n + 2) → E) (w : E), Orthonormal ℂ v → ‖w‖ = 1 →
    ∀ t : ℝ, 0 < t → t ≤ 1 →
    let x := ‖inner ℂ (v 0) w‖ ^ 2
    let u := fun i : Fin (n + 1) => inner ℂ (v i.succ) w
    let δ := 1 - (1 - t ^ 2) * x
    let R := ∑ i, ‖u i‖ ^ 2
    let a := fun s : ℝ => 1 - s + s / δ
    let b := fun s : ℝ => s * (1 - t ^ 2) / δ ^ 2
    let k := fun s : ℝ => a s ^ n * (a s - b s * R)
    t ^ 2 ≤ δ ∧ δ ≤ 1 ∧ 0 ≤ R ∧ t ^ 2 ≤ δ - (1 - t ^ 2) * R ∧
    |Real.log δ| ≤ -2 * Real.log t ∧ k 0 = 1 ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < k s ∧
      ((a s : ℂ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) -
        (b s : ℂ) • vecMulVec u (fun i => conj (u i))).det = (k s : ℂ)) ∧
    ∀ C : ℝ, 0 ≤ C → 1 - x ≤ C * t ^ 2 →
      1 / (1 + C) ^ (n + 2) ≤ t ^ (2 * (n + 1)) * k 1

private theorem endpoint_floor {n : ℕ} {δ t R C : ℝ}
    (ht : 0 < t) (hδ : 0 < δ) (hC : 0 ≤ C)
    (hl : t ^ 2 ≤ δ - (1 - t ^ 2) * R) (hu : δ ≤ (1 + C) * t ^ 2) :
    1 / (1 + C) ^ (n + 2) ≤ t ^ (2 * (n + 1)) *
      ((1 / δ) ^ n * (1 / δ - (1 - t ^ 2) / δ ^ 2 * R)) := by
  have he : (1 / δ) ^ n * (1 / δ - (1 - t ^ 2) / δ ^ 2 * R) =
      (δ - (1 - t ^ 2) * R) / δ ^ (n + 2) := by
    rw [div_pow, one_pow, pow_add]
    field_simp
  rw [he, pow_mul]
  calc
    _ = (t ^ 2) ^ (n + 1) * (t ^ 2 / ((1 + C) * t ^ 2) ^ (n + 2)) := by
      rw [mul_pow, show n + 2 = n + 1 + 1 from rfl, pow_succ (t ^ 2) (n + 1)]
      field_simp
    _ ≤ _ := by
      have := (sq_nonneg t).trans hl
      gcongr

/-- Bessel uses the lift and the horizontal plane together.
In the one-dimensional case the scalar prefactor has exponent
zero and the same lower bound applies. -/
theorem native_projective_floor : nativeProjectiveFloorContract := by
  intro E _ _ n v w hv hw t ht ht1 x u δ R a b k
  have hx : 0 ≤ x := sq_nonneg _
  have hR : 0 ≤ R := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs : x + R ≤ 1 := by
    have hh := hv.sum_inner_products_le (s := Finset.univ) w
    rw [hw, one_pow, Fin.sum_univ_succ] at hh
    exact hh
  have h1 : 0 ≤ 1 - t ^ 2 := sub_nonneg.mpr (pow_le_one₀ ht.le ht1)
  have hl : t ^ 2 ≤ δ - (1 - t ^ 2) * R := by
    unfold δ
    linarith only [mul_nonneg h1 (sub_nonneg.mpr hs)]
  have hd : t ^ 2 ≤ δ := hl.trans (sub_le_self _ (mul_nonneg h1 hR))
  have hd' : 0 < δ := (sq_pos_of_pos ht).trans_le hd
  have hh : δ ≤ 1 := sub_le_self _ (mul_nonneg h1 hx)
  refine ⟨hd, hh, hR, hl, ?_, ?_, ?_, ?_⟩
  · rw [abs_of_nonpos (Real.log_nonpos hd'.le hh)]
    have h := Real.log_le_log (sq_pos_of_pos ht) hd
    rw [Real.log_pow] at h
    norm_num at h
    linarith only [h]
  · simp [k, a, b]
  · intro s hsi
    have hpos (z : ℝ) (hz : 0 < z) : 0 < 1 - s + s * z := by
      rcases hsi.1.eq_or_lt with h | h
      · simp [← h]
      exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hsi.2) (mul_pos h hz)
    have hsa : 0 < a s := by
      simpa only [a, div_eq_mul_inv] using hpos δ⁻¹ (by positivity)
    refine ⟨mul_pos (pow_pos hsa n) ?_, native_plane_density u (a s) (b s) hsa⟩
    have hh' := hpos ((δ - (1 - t ^ 2) * R) / δ ^ 2)
      (div_pos ((sq_pos_of_pos ht).trans_le hl) (by positivity))
    unfold a b
    convert hh' using 1
    field_simp
    ring
  intro C hC hball
  have hu : δ ≤ (1 + C) * t ^ 2 := by
    unfold δ
    linarith only [hball, mul_nonneg (sq_nonneg t)
      (sub_nonneg.mpr (show x ≤ 1 by linarith only [hs, hR]))]
  simpa only [k, a, b, sub_self, zero_add, one_mul] using
    endpoint_floor (n := n) ht hd' hC hl hu

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_projective_floor))

end DifferentialGeometry.PDE.RicciFlow
end

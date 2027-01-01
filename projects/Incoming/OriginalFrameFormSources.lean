/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeFrameForm
import OriginalAffineVolumeSources

/-! # The volume polynomial of the horizontal Levi form -/
noncomputable section
open scoped ComplexConjugate
open Matrix
namespace DifferentialGeometry.PDE.RicciFlow

/-- A single matrix represents all horizontal directions of
the actual logarithm. Its determinant is the two-factor density
for ordinary volume comparison, also in complex dimension one. -/
def nativeProjectiveFrameContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {n : ℕ} (v : Fin (n + 2) → E) (w : E), Orthonormal ℂ v → ‖w‖ = 1 →
    ∀ t : ℝ, 0 < t → t ≤ 1 →
    let x := ‖inner ℂ (v 0) w‖ ^ 2
    let c := 1 - t ^ 2
    let δ := 1 - c * x
    let R := ∑ i : Fin (n + 1), ‖inner ℂ (v i.succ) w‖ ^ 2
    let a := 1 / δ
    let b := (δ - c * R) / δ ^ 2
    let k := fun s : ℝ => (1 - s + s * a) ^ n * (1 - s + s * b)
    0 < a ∧ a ≤ 1 / t ^ 2 ∧ 0 < b ∧ b ≤ 1 / t ^ 2 ∧
    |Real.log δ| ≤ -2 * Real.log t ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1,
      let F := fun y : E => (1 - s) * Real.log (‖y‖ ^ 2) +
        s * Real.log (‖y‖ ^ 2 - c * ‖inner ℂ w y‖ ^ 2)
      let Q := fderiv ℝ (fderiv ℝ F) (v 0)
      ∃ M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
        M.det = (k s : ℂ) ∧ 0 < k s ∧
        ∀ p : Fin (n + 1) → ℂ,
          let d := ∑ i, p i • v i.succ
          let H := (Q d d + Q (Complex.I • d) (Complex.I • d)) / 4
          (fun i => conj (p i)) ⬝ᵥ (M *ᵥ p) = (H : ℂ) ∧
          (1 - s + s * t ^ 2 / δ ^ 2) * ‖d‖ ^ 2 ≤ H) ∧
    ∀ C : ℝ, 0 ≤ C → 1 - x ≤ C * t ^ 2 →
      1 / (1 + C) ^ (n + 2) ≤ t ^ (2 * (n + 1)) * k 1

/-- The first vector lifts the base point. Its orthogonal
complement contains the whole test plane. The very same matrix
works for all vectors and for the volume calculation. -/
theorem native_projective_frame : nativeProjectiveFrameContract := by
  intro E _ _ n v w hv hw t ht ht1 x c δ R a b k
  obtain ⟨hδ, _, hr, hlo, hlog, _, hmat, hball⟩ := native_projective_floor v w hv hw t ht ht1
  have hd : 0 < δ := (sq_pos_of_pos ht).trans_le hδ
  have hc : 0 ≤ c := sub_nonneg.mpr (pow_le_one₀ ht.le ht1)
  have ha : a ≤ 1 / t ^ 2 := one_div_le_one_div_of_le (sq_pos_of_pos ht) hδ
  have hb : b ≤ a := by
    unfold b a
    field_simp
    linarith only [mul_nonneg hc (show 0 ≤ R from hr)]
  have hk (s : ℝ) : k s =
      (1 - s + s / δ) ^ n * (1 - s + s / δ - s * c / δ ^ 2 * R) := by
    unfold k a b
    rw [mul_one_div]
    congr 1
    field_simp
    ring
  refine ⟨one_div_pos.mpr hd, ha, div_pos ((sq_pos_of_pos ht).trans_le hlo)
    (sq_pos_of_pos hd), hb.trans ha, hlog, ?_, ?_⟩
  · intro s hs F Q
    let u := fun i : Fin (n + 1) => inner ℂ (v i.succ) w
    let M := ((1 - s + s / δ : ℝ) : ℂ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) -
      ((s * c / δ ^ 2 : ℝ) : ℂ) • vecMulVec u (fun i => conj (u i))
    obtain ⟨hpos, hdet⟩ := hmat s hs
    refine ⟨M, ?_, ?_, ?_⟩
    · rw [hk]
      exact hdet
    · rw [hk]
      exact hpos
    intro p d H
    have ho : Orthonormal ℂ (fun i : Fin (n + 1) => v i.succ) :=
      hv.comp Fin.succ (Fin.succ_injective _)
    have hz : inner ℂ (v 0) d = 0 := by
      simp [d, orthonormal_iff_ite.mp hv, Ne.symm (Fin.succ_ne_zero _)]
    obtain ⟨_, hh, hl⟩ := native_projective_levi (v 0) d w (hv.1 0) hz hw t ht ht1 s hs
    refine ⟨?_, hl⟩
    change H = (1 - s + s / δ) * ‖d‖ ^ 2 - s * c / δ ^ 2 * ‖inner ℂ d w‖ ^ 2 at hh
    rw [hh]
    exact native_frame_form _ w ho _ _ p
  intro C hC hu
  rw [hk]
  exact hball C hC hu

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_projective_frame))

end DifferentialGeometry.PDE.RicciFlow
end

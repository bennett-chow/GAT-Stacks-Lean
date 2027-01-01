/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Matrix.Order
import RicciFlow.Geometry.Flow.RicciFlow.NativeJetComposition

/-! # Uniform positive range and relative form bounds -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Matrix

/-- Upper bounds and determinant floors at step zero suffice.
No lower bound for the updated determinant is an input. -/
def nativeMatrixStepContract : Prop :=
  ∀ (m : ℕ) (L a : ℝ), 0 < a →
    let Mat := Matrix (Fin m) (Fin m) ℝ
    let D := Mat × (Mat × Mat) × ℝ
    ∃ (C d : ℝ) (K : Set D), 0 ≤ C ∧ 0 < d ∧ d ≤ 1 ∧ IsCompact K ∧
      (∀ z ∈ K, 0 < z.1.det ∧ 0 < z.2.1.1.det ∧ 0 < (z.2.1.1 + z.2.2 • z.2.1.2).det) ∧
      ∀ H A B : Mat, ‖H‖ ≤ L → ‖A‖ ≤ L → ‖B‖ ≤ L →
        a ≤ H.det → a ≤ A.det → A.PosDef →
        (∀ v : Fin m → ℝ, -C * (v ⬝ᵥ (A *ᵥ v)) ≤ v ⬝ᵥ (B *ᵥ v)) ∧
        ∀ s ∈ Icc (0 : ℝ) d, (H, (A, B), s) ∈ K

section MatrixRange

variable {m : ℕ}
local notation "Mat" => Matrix (Fin m) (Fin m) ℝ
local notation "Vec" => Fin m → ℝ

private theorem mat_quad_pos {A : Mat} (h : A.PosDef) {x : Vec} (hx : x ≠ 0) :
    0 < x ⬝ᵥ (A *ᵥ x) := by
  simpa only [star_trivial] using h.dotProduct_mulVec_pos hx

private theorem mat_lower (S : Set (Mat × Mat)) (hs : IsCompact S)
    (hp : ∀ p ∈ S, p.1.PosDef) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ S, ∀ v : Vec, -C * (v ⬝ᵥ (p.1 *ᵥ v)) ≤ v ⬝ᵥ (p.2 *ᵥ v) := by
  let K := S ×ˢ Metric.sphere (0 : Vec) 1
  have hk : IsCompact K := hs.prod (isCompact_sphere _ _)
  let f (z : (Mat × Mat) × Vec) := z.2 ⬝ᵥ (z.1.2 *ᵥ z.2)
  let g (z : (Mat × Mat) × Vec) := z.2 ⬝ᵥ (z.1.1 *ᵥ z.2)
  have hf : Continuous f :=
    continuous_snd.dotProduct ((continuous_snd.comp continuous_fst).matrix_mulVec continuous_snd)
  have hg : Continuous g :=
    continuous_snd.dotProduct ((continuous_fst.comp continuous_fst).matrix_mulVec continuous_snd)
  have hpos : ∀ z ∈ K, 0 < g z := by
    intro z hz
    refine mat_quad_pos (hp _ hz.1) ?_
    intro he
    have he' : dist z.2 0 = 1 := hz.2
    simp [he] at he'
  obtain ⟨C, hc⟩ := hk.exists_bound_of_continuousOn
    (hf.continuousOn.div hg.continuousOn (fun z hz => (hpos z hz).ne'))
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro p h v
  by_cases hv : v = 0
  · simp [hv]
  let w := (‖v‖⁻¹ : ℝ) • v
  have hw : (p, w) ∈ K := by
    refine ⟨h, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right]
    exact norm_smul_inv_norm (𝕜 := ℝ) hv
  have h₁ : |f (p, w) / g (p, w)| ≤ max C 0 :=
    (Real.norm_eq_abs _).symm.le.trans ((hc _ hw).trans (le_max_left _ _))
  have h₂ := (le_div_iff₀ (hpos _ hw)).mp (abs_le.mp h₁).1
  dsimp only [g, f, w] at h₂
  simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at h₂
  have hn : 0 < ‖v‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hv)
  rw [mul_left_comm, mul_left_comm (-max C 0)] at h₂
  exact le_of_mul_le_mul_left (le_of_mul_le_mul_left h₂ hn) hn

private theorem mat_interval (S : Set (Mat × Mat)) (hs : IsCompact S)
    (hp : ∀ p ∈ S, 0 < p.1.det) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ p ∈ S, ∀ s ∈ Icc (0 : ℝ) d, 0 < (p.1 + s • p.2).det := by
  let V := {z : (Mat × Mat) × ℝ | 0 < (z.1.1 + z.2 • z.1.2).det}
  have ho : IsOpen V :=
    isOpen_lt continuous_const
      ((Matrix.contDiff_det (𝕜 := ℝ) (n := 1)).continuous.comp (by fun_prop))
  have hi : S ×ˢ {(0 : ℝ)} ⊆ V := by
    rintro ⟨p, s⟩ ⟨h, he⟩
    change s = 0 at he
    change 0 < (p.1 + s • p.2).det
    simpa [he] using hp p h
  obtain ⟨_, W, _, hw, h₁, h₂, h₃⟩ := generalized_tube_lemma hs isCompact_singleton ho hi
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (hw.mem_nhds (h₂ (mem_singleton 0)))
  refine ⟨min (r / 2) 1, by positivity, min_le_right _ _, ?_⟩
  intro p h s ht
  have hw' : s ∈ W := by
    apply hb
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (ht.2.trans (min_le_left _ _)).trans_lt (half_lt_self hr)
  exact h₃ (show (p, s) ∈ _ ×ˢ W from ⟨h₁ h, hw'⟩)

end MatrixRange

/-- Use the closed positive semidefinite cone with a determinant
floor. Its bounded part is compact and contains no singular matrix. -/
theorem native_matrix_step : nativeMatrixStepContract := by
  intro m L a ha Mat D
  let T := Metric.closedBall (0 : Mat) L
  let Hs := T ∩ {A : Mat | a ≤ A.det}
  let As := Hs ∩ {A : Mat | A.PosSemidef}
  let S := As ×ˢ T
  have ht : IsCompact T := isCompact_closedBall _ _
  have hh : IsCompact Hs := ht.inter_right
    (isClosed_le continuous_const (Matrix.contDiff_det (𝕜 := ℝ) (n := 1)).continuous)
  have hs : IsCompact S := (hh.inter_right Matrix.posSemidef_is_closed).prod ht
  have hp (p : Mat × Mat) (h : p ∈ S) : 0 < p.1.det := ha.trans_le h.1.1.2
  have hpd (p : Mat × Mat) (h : p ∈ S) : p.1.PosDef := by
    have hn : p.1.PosSemidef := h.1.2
    exact hn.posDef_iff_det_ne_zero.mpr (hp p h).ne'
  obtain ⟨C, hc, hl⟩ := mat_lower S hs hpd
  obtain ⟨d, hd, hd', hu⟩ := mat_interval S hs hp
  refine ⟨C, d, Hs ×ˢ (S ×ˢ Icc (0 : ℝ) d), hc, hd, hd', hh.prod (hs.prod isCompact_Icc),
    fun z hz => ⟨ha.trans_le hz.1.2, hp _ hz.2.1, hu _ hz.2.1 _ hz.2.2⟩, ?_⟩
  intro H A B hH hA hB h₁ h₂ h₃
  have hT (X : Mat) (h : ‖X‖ ≤ L) : X ∈ T := by
    unfold T
    rwa [Metric.mem_closedBall, dist_zero_right]
  have hS : (A, B) ∈ S := ⟨⟨⟨hT _ hA, h₂⟩, h₃.posSemidef⟩, hT _ hB⟩
  exact ⟨hl _ hS, fun _ h => ⟨⟨hT _ hH, h₁⟩, hS, h⟩⟩

end DifferentialGeometry.PDE.RicciFlow
end

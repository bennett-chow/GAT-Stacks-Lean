import Continuation.KirbySiebenmannAlexanderScale.Scale

/-! Parameterized Alexander isotopy through genuine, globally invertible original TOP families. -/
noncomputable section
namespace Smoothability.TopologicalHomeomorphismFamily
open AlexanderScale
universe u v
variable {P : Type u} [TopologicalSpace P] {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (g : TopologicalHomeomorphismFamily P F) {C : ℝ} (hg : ∀ p x, ‖g.fiberHomeomorph p x - x‖ ≤ C)

omit [NormedSpace ℝ F] in
include hg in
/-- An original uniform bound on forward displacement also bounds the genuine inverse. -/
theorem inverse_displacement (p : P) (x : F) : ‖(g.fiberHomeomorph p).symm x - x‖ ≤ C := by
  have h := hg p ((g.fiberHomeomorph p).symm x)
  rw [Homeomorph.apply_symm_apply, norm_sub_rev] at h
  exact h

include hg in
/-- Radial conjugation at any real scale, with the actual identity at zero and the original
family at one. Both joint continuities follow from the same uniform displacement bound. -/
def alexanderFamily : TopologicalHomeomorphismFamily (P × ℝ) F := by
  let f (p : P) (x : F) := g.fiberHomeomorph p x
  let k (p : P) (x : F) := (g.fiberHomeomorph p).symm x
  let e : (P × ℝ) × F ≃ₜ (P × ℝ) × F := {
    toFun := fun z => (z.1, scaled f z.1.1 z.1.2 z.2)
    invFun := fun z => (z.1, scaled k z.1.1 z.1.2 z.2)
    left_inv := by
      rintro ⟨⟨p, t⟩, x⟩
      apply Prod.ext
      · rfl
      by_cases ht : t = 0
      · simp [ht, scaled_zero]
      · change scaled k p t (scaled f p t x) = x
        rw [scaled_of_ne ht, scaled_of_ne ht, inv_smul_smul₀ ht]
        exact (congrArg (t • ·) ((g.fiberHomeomorph p).symm_apply_apply _)).trans
          (smul_inv_smul₀ ht x)
    right_inv := by
      rintro ⟨⟨p, t⟩, x⟩
      apply Prod.ext
      · rfl
      by_cases ht : t = 0
      · simp [ht, scaled_zero]
      · change scaled f p t (scaled k p t x) = x
        rw [scaled_of_ne ht, scaled_of_ne ht, inv_smul_smul₀ ht]
        exact (congrArg (t • ·) ((g.fiberHomeomorph p).apply_symm_apply _)).trans
          (smul_inv_smul₀ ht x)
    continuous_toFun := continuous_fst.prodMk (continuous_scaled f g.continuous_evaluation hg)
    continuous_invFun := continuous_fst.prodMk
      (continuous_scaled k g.continuous_inverse_evaluation (inverse_displacement g hg)) }
  refine ⟨e, fun _ => rfl, fun z => Prod.ext rfl ?_⟩
  change scaled f z.1 z.2 0 = 0
  have hz : f z.1 0 = 0 := congrArg Prod.snd (g.zeroSection z.1)
  simp [scaled, hz]

theorem alexanderFamily_apply (p : P) (t : ℝ) (x : F) :
    (alexanderFamily g hg).homeomorph ((p, t), x) =
      ((p, t), scaled (fun z v => g.fiberHomeomorph z v) p t x) :=
  rfl

/-- Every parameter at which the original family is the identity stays fixed throughout. -/
theorem alexanderFamily_fixed (p : P) (hf : ∀ x, g.fiberHomeomorph p x = x) (t : ℝ) (x : F) :
    (alexanderFamily g hg).fiberHomeomorph (p, t) x = x := by
  change scaled (fun z v => g.fiberHomeomorph z v) p t x = x
  simp [scaled, hf]

end Smoothability.TopologicalHomeomorphismFamily

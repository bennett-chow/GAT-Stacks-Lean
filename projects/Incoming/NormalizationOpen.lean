/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted isolated check for the Chow–Lu exceptional-fiber proof.
-/
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Algebra.MvPolynomial

/-! # The principal open in normalization coordinates -/

open Set

namespace MMPCheck

variable {d : ℕ}

/-- The parameters over which all roots are simple and give actual points
will be obtained by choosing a suitable nonzero D. -/
def normalizationOpen (D : MvPolynomial (Fin d) ℂ) : Set (Fin d → ℂ) :=
  {y | MvPolynomial.eval y D ≠ 0}

noncomputable def normalizationLine (x y : Fin d → ℂ) (z : ℂ) (i : Fin d) :=
  x i + z * (y i - x i)

private theorem normalizationLine_zero (x y : Fin d → ℂ) : normalizationLine x y 0 = x := by
  funext i
  simp [normalizationLine]

private theorem normalizationLine_one (x y : Fin d → ℂ) : normalizationLine x y 1 = y := by
  funext i
  simp [normalizationLine]

private theorem normalizationLine_continuous (x y : Fin d → ℂ) :
    Continuous (normalizationLine x y) :=
  continuous_pi fun _ => continuous_const.add (continuous_id.mul continuous_const)

/-- At least one point of the line must avoid the hypersurface. -/
theorem polynomial_nonvanishing_along_line (D : MvPolynomial (Fin d) ℂ)
    (x y : Fin d → ℂ) (hy : y ∈ normalizationOpen D) :
    ((normalizationLine x y ⁻¹' normalizationOpen D)ᶜ).Finite := by
  have poly : ∃ p : Polynomial ℂ,
      ∀ z, p.eval z = MvPolynomial.eval (normalizationLine x y z) D := by
    clear hy
    induction D using MvPolynomial.induction_on with
    | C c => exact ⟨Polynomial.C c, by intro z; simp⟩
    | add f g hf hg =>
      obtain ⟨p, hp⟩ := hf
      obtain ⟨q, hq⟩ := hg
      exact ⟨p + q, fun z => by rw [Polynomial.eval_add, map_add, hp, hq]⟩
    | mul_X f i hf =>
      obtain ⟨p, hp⟩ := hf
      refine ⟨p * (Polynomial.C (x i) + Polynomial.X * Polynomial.C (y i - x i)), ?_⟩
      intro z
      rw [Polynomial.eval_mul, hp, map_mul, MvPolynomial.eval_X]
      simp [normalizationLine]
  obtain ⟨p, hp⟩ := poly
  have hn : p ≠ 0 := by
    intro he
    apply hy
    have h := hp 1
    rw [he, Polynomial.eval_zero, normalizationLine_one] at h
    exact h.symm
  refine (Polynomial.finite_setOfPred_isRoot hn).subset ?_
  intro z hz
  change ¬(MvPolynomial.eval (normalizationLine x y z) D ≠ 0) at hz
  change p.IsRoot z
  rw [Polynomial.IsRoot.def, hp]
  exact not_not.mp hz

theorem normalizationOpen_dense (D : MvPolynomial (Fin d) ℂ) (hd : D ≠ 0) :
    Dense (normalizationOpen D) := by
  have ne : (normalizationOpen D).Nonempty := by
    by_contra h
    apply hd
    apply MvPolynomial.funext
    intro x
    rw [map_zero]
    exact not_not.mp fun hx => h ⟨x, hx⟩
  obtain ⟨y, hy⟩ := ne
  intro x
  have h : Dense (normalizationLine x y ⁻¹' normalizationOpen D) := by
    simpa only [compl_compl] using
      (polynomial_nonvanishing_along_line D x y hy).countable.dense_compl ℝ
  have hx : normalizationLine x y 0 ∈ closure (normalizationOpen D) :=
    (normalizationLine_continuous x y).continuousWithinAt.mem_closure (h 0) (fun _ hz => hz)
  rwa [normalizationLine_zero] at hx

theorem normalizationOpen_preconnected (D : MvPolynomial (Fin d) ℂ) :
    IsPreconnected (normalizationOpen D) := by
  apply isPreconnected_of_forall_pair
  intro x hx y hy
  let U := normalizationLine x y ⁻¹' normalizationOpen D
  have h : IsPathConnected U := by
    have rank : 1 < Module.rank ℝ ℂ := by
      rw [Complex.rank_real_complex]
      exact Cardinal.one_lt_two
    simpa only [compl_compl] using
      (polynomial_nonvanishing_along_line D x y hy).countable.isPathConnected_compl_of_one_lt_rank
        rank
  refine ⟨normalizationLine x y '' U, image_preimage_subset _ _, ?_, ?_,
    h.isConnected.isPreconnected.image _ (normalizationLine_continuous x y).continuousOn⟩
  · exact ⟨0, show normalizationLine x y 0 ∈ normalizationOpen D by
        rwa [normalizationLine_zero], normalizationLine_zero x y⟩
  · exact ⟨1, show normalizationLine x y 1 ∈ normalizationOpen D by
        rwa [normalizationLine_one], normalizationLine_one x y⟩

end MMPCheck

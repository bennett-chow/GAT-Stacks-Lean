/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Local reflection of centralizers under exponentiation

The Banach-algebra exponential has invertible strict derivative at zero. The inverse
function theorem therefore supplies a positive injectivity radius. On any open
injectivity domain, conjugating by `exp (t • a)` and differentiating at zero shows
that commuting with `exp b` implies commuting with `b`. Applying this twice reflects
commutation of two exponentials without constructing a logarithm.

The radius is existential for one fixed Banach algebra. No explicit numerical radius,
or radius uniform across arbitrary Banach algebras, is asserted. For Gromov–Ruh one
can use the fixed operator algebras on Euclidean spaces of dimensions at most `n`;
the dimension-dependent minimum and its quotient consumers are separate adapters.
-/

open Set Filter
open scoped Topology

namespace NormedSpace

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

noncomputable local instance : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A

/-- Exponentiation is injective on some ball about zero in any real Banach algebra. -/
theorem exists_exp_injOn_ball :
    ∃ r : ℝ, 0 < r ∧ Set.InjOn (NormedSpace.exp : A → A) (Metric.ball 0 r) := by
  have hd : HasStrictFDerivAt (NormedSpace.exp : A → A)
      (ContinuousLinearEquiv.refl ℝ A).toContinuousLinearMap 0 :=
    hasStrictFDerivAt_exp_zero
  let e := hd.toOpenPartialHomeomorph (NormedSpace.exp : A → A)
  have hz : (0 : A) ∈ e.source := hd.mem_toOpenPartialHomeomorph_source
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp e.open_source 0 hz
  exact ⟨r, hr, e.injOn.mono hsub⟩

private theorem exp_mul_neg (a : A) :
    NormedSpace.exp a * NormedSpace.exp (-a) = 1 := by
  rw [← NormedSpace.exp_add_of_commute (Commute.refl a).neg_right,
    add_neg_cancel, NormedSpace.exp_zero]

private theorem exp_neg_mul (a : A) :
    NormedSpace.exp (-a) * NormedSpace.exp a = 1 := by
  rw [← NormedSpace.exp_add_of_commute (Commute.refl a).neg_left,
    neg_add_cancel, NormedSpace.exp_zero]

private theorem exp_conj_exp (a b : A) :
    NormedSpace.exp (NormedSpace.exp a * b * NormedSpace.exp (-a)) =
      NormedSpace.exp a * NormedSpace.exp b * NormedSpace.exp (-a) := by
  let u : Aˣ := ⟨NormedSpace.exp a, NormedSpace.exp (-a), exp_mul_neg a, exp_neg_mul a⟩
  exact NormedSpace.exp_units_conj u b

/-- If `b` is in an open injectivity domain for the exponential, then every element
commuting with `exp b` also commutes with `b`. The element `a` need not be small. -/
theorem commute_of_commute_exp_of_injOn {U : Set A} (hU : IsOpen U)
    (hinj : Set.InjOn (NormedSpace.exp : A → A) U) {a b : A}
    (hb : b ∈ U) (hab : Commute a (NormedSpace.exp b)) : Commute a b := by
  let f : ℝ → A := fun t => NormedSpace.exp (t • a) * b * NormedSpace.exp (t • -a)
  have hda : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • a)) a 0 := by
    simpa using hasDerivAt_exp_smul_const a (0 : ℝ)
  have hdna : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • -a)) (-a) 0 := by
    simpa using hasDerivAt_exp_smul_const (-a) (0 : ℝ)
  have hdf : HasDerivAt f (a * b - b * a) 0 := by
    simpa [f, sub_eq_add_neg] using (hda.mul_const b).fun_mul hdna
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), f t ∈ U := by
    have hf0 : f 0 = b := by simp [f]
    exact hdf.continuousAt.eventually (hf0 ▸ hU.mem_nhds hb)
  have heq : f =ᶠ[𝓝 (0 : ℝ)] fun _ => b := by
    filter_upwards [hnear] with t ht
    apply hinj ht hb
    have hc : Commute (NormedSpace.exp (t • a)) (NormedSpace.exp b) :=
      (hab.smul_left t).exp_left
    change NormedSpace.exp (NormedSpace.exp (t • a) * b * NormedSpace.exp (t • -a)) = _
    rw [smul_neg, exp_conj_exp, hc.eq, mul_assoc, exp_mul_neg, mul_one]
  have hdconst : HasDerivAt f 0 0 := (hasDerivAt_const (0 : ℝ) b).congr_of_eventuallyEq heq
  have hz : a * b - b * a = 0 := hdf.unique hdconst
  exact sub_eq_zero.mp hz

/-- Two elements in an open injectivity domain for the exponential commute if their
exponentials commute. -/
theorem commute_of_exp_commute_of_injOn {U : Set A} (hU : IsOpen U)
    (hinj : Set.InjOn (NormedSpace.exp : A → A) U) {a b : A}
    (ha : a ∈ U) (hb : b ∈ U)
    (hab : Commute (NormedSpace.exp a) (NormedSpace.exp b)) : Commute a b := by
  have h := commute_of_commute_exp_of_injOn hU hinj hb hab
  exact (commute_of_commute_exp_of_injOn hU hinj ha h.symm).symm

/-- One positive radius in a fixed real Banach algebra suffices both to reflect the
identity and to reflect commutation under exponentiation. -/
theorem exists_radius_exp_reflects_commute_and_one :
    ∃ r : ℝ, 0 < r ∧
      (∀ a : A, ‖a‖ < r → (NormedSpace.exp a = 1 ↔ a = 0)) ∧
      (∀ a b : A, ‖a‖ < r → ‖b‖ < r →
        (Commute (NormedSpace.exp a) (NormedSpace.exp b) ↔ Commute a b)) := by
  obtain ⟨r, hr, hinj⟩ := exists_exp_injOn_ball (A := A)
  refine ⟨r, hr, ?_, ?_⟩
  · intro a ha
    constructor
    · intro h
      apply hinj (by simpa only [Metric.mem_ball, dist_zero_right] using ha)
        (Metric.mem_ball_self hr)
      simpa only [NormedSpace.exp_zero] using h
    · rintro rfl
      exact NormedSpace.exp_zero
  · intro a b ha hb
    constructor
    · exact commute_of_exp_commute_of_injOn Metric.isOpen_ball hinj
        (by simpa only [Metric.mem_ball, dist_zero_right] using ha)
        (by simpa only [Metric.mem_ball, dist_zero_right] using hb)
    · exact Commute.exp

end NormedSpace

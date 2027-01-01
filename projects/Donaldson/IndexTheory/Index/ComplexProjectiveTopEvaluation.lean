import IndexTheory.Index.ComplexProjectiveHopfNaturality
import Mathlib.Tactic.Linter

/-!
# The top cap power of the Hopf class on complex projective space

Let `e_m = OriginalHopfClassNaturality.projectiveClass 1` be the constructed original
weight-one Hopf class on `CP m`. Then:

* `e_{m+1}` generates `H²(CP (m+1)) ≅ ℤ`. On `CP 1` this is the calibrated identity
  `e_1 = hyperplaneClass`; the induction uses restriction along the hyperplane
  `CP m → CP (m+1)`.
* (hyperplane cap recurrence) for every fundamental class `c` of `CP (m+1)`, the cap
  `e_{m+1} ∩ c` is `± ι_* c'` for a fundamental class `c'` of the hyperplane `CP m`, by
  Poincaré duality.
* (top evaluation) `capPowerEvaluation m e_m c = ±1` for every fundamental class `c`.

The same evaluation holds on the actual reducible link `CircleQuotient K` with
`dim_ℂ K = m + 1`, for the Hopf class transported from the projectivization. Combined
with the existing obstruction `no_extension_of_nonzero_capPowerEvaluation`, the entire
boundary class of an excised moduli space cannot be the link's fundamental class while
the Hopf class extends; producing that boundary class and the extension is separate.
-/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace IndexTheory.Index.ComplexProjectiveTopEvaluation
open DifferentialGeometry.Topology DifferentialGeometry.ProjectiveSpace
open IndexTheory.Donaldson IndexTheory.Donaldson.ComplexProjectiveLink
open OriginalHopfClassNaturality
open IndexTheory.Index.ComplexProjectiveHomology IndexTheory.Index.ComplexProjectiveFundamentalClass
open IndexTheory.Index.ComplexProjectiveAtlas IndexTheory.Index.ComplexProjectiveHopfNaturality

section Generators
variable {A : Type*} [AddCommGroup A]

/-- Two generators of an infinite cyclic group agree up to sign. -/
theorem eq_or_eq_neg_of_generators {x y : A} (hx : Function.Bijective (fun z : ℤ => z • x))
    (hy : Function.Bijective (fun z : ℤ => z • y)) : y = x ∨ y = -x := by
  obtain ⟨k, hk⟩ := hx.2 y
  obtain ⟨l, hl⟩ := hy.2 x
  simp only at hk hl
  have h1 : l * k = 1 := hx.1 (by simp only; rw [mul_smul, hk, hl, one_smul])
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' h1 with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact Or.inl (by rw [← hk, one_smul])
  · exact Or.inr (by rw [← hk, neg_one_smul])

end Generators

/-- The weight-one Hopf class generates `H²(CP (m+1))`. -/
theorem projectiveClass_generator (m : ℕ) :
    Function.Bijective (fun z : ℤ => z • projectiveClass (E := Fin (m + 2) → ℂ) 1) := by
  induction m with
  | zero => exact CP1_generator
  | succ m ih =>
    obtain ⟨x, hx⟩ := exists_generator_H2 (m + 1)
    obtain ⟨n, hn⟩ := hx.2 (projectiveClass (E := Fin (m + 1 + 2) → ℂ) 1)
    simp only at hn
    have hres : projectiveClass (E := Fin (m + 2) → ℂ) 1 =
        n • integralSingularCohomologyMap 2 (hyperplaneEmbedding (m + 1)) x := by
      rw [← hyperplaneEmbedding_projectiveClass (m + 1), ← hn, map_zsmul]
    obtain ⟨k, hk⟩ := ih.2 (integralSingularCohomologyMap 2 (hyperplaneEmbedding (m + 1)) x)
    simp only at hk
    have h1 : n * k = 1 := by
      apply ih.1
      simp only
      rw [one_smul, mul_smul, hk, ← hres]
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h1 with rfl | rfl
    · rw [← hn, one_smul]
      exact hx
    · rw [← hn]
      have : (fun z : ℤ => z • ((-1 : ℤ) • x)) = (fun z : ℤ => z • x) ∘ (fun z : ℤ => -z) := by
        funext z
        simp
      rw [this]
      exact hx.comp (Function.Involutive.bijective neg_neg)

private theorem CP0_aug_eq_or (c : integralSingularHomology 0 (CP 0))
    (hc : Function.Bijective (fun z : ℤ => z • c)) :
    integralZeroAugmentation c = 1 ∨ integralZeroAugmentation c = -1 := by
  have huniq : ∀ p q : CP 0, p = q := fun p q =>
    (homeomorphMap (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ)).injective (Subsingleton.elim _ _)
  have : PathConnectedSpace (CP 0) :=
    { nonempty := ⟨Projectivization.mk ℂ (fun _ => (1 : ℂ)) (by
          intro h; have := congrFun h 0; simp at this)⟩
      joined := fun x y => by rw [huniq x y] }
  obtain ⟨k, hk⟩ := hc.2 ((integralConnectedZeroAugmentationEquiv (X := CP 0)).symm 1)
  simp only at hk
  have h1 : k * integralZeroAugmentation c = 1 := by
    have := congrArg (integralConnectedZeroAugmentationEquiv (X := CP 0)) hk
    rw [LinearEquiv.apply_symm_apply, map_zsmul, smul_eq_mul] at this
    exact this
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' h1 with ⟨-, h⟩ | ⟨-, h⟩
  · exact Or.inl h
  · exact Or.inr h

/-- Hyperplane cap recurrence: capping a fundamental class of `CP (m+1)` with the Hopf
class gives `±` the image of a fundamental class of the hyperplane `CP m`. -/
theorem hyperplane_cap_recurrence (m : ℕ) {c : integralSingularHomology (2 * (m + 1)) (CP (m + 1))}
    (hc : Function.Bijective (fun z : ℤ => z • c)) {c' : integralSingularHomology (2 * m) (CP m)}
    (hc' : Function.Bijective (fun z : ℤ => z • c')) :
    capStepTwo m (projectiveClass (E := Fin (m + 2) → ℂ) 1) c =
        integralSingularHomologyMap (2 * m) (hyperplaneEmbedding m) c' ∨
      capStepTwo m (projectiveClass (E := Fin (m + 2) → ℂ) 1) c =
        -integralSingularHomologyMap (2 * m) (hyperplaneEmbedding m) c' := by
  have hloc := CP_isLocalGenerator_of_generator (m + 1) hc
  have hf := capStepTwo_bijective m hloc
  have hd : Function.Bijective
      (fun z : ℤ => z • capStepTwo m (projectiveClass (E := Fin (m + 2) → ℂ) 1) c) := by
    have h : (fun z : ℤ => z • capStepTwo m (projectiveClass (E := Fin (m + 2) → ℂ) 1) c) =
        (fun α : IntegralH2 (CP (m + 1)) => capStepTwo m α c) ∘
          (fun z : ℤ => z • projectiveClass (E := Fin (m + 2) → ℂ) 1) := by
      funext z
      simp only [Function.comp_apply, capStepTwo_smul]
    rw [h]
    exact hf.comp (projectiveClass_generator m)
  have hι := hyperplaneEmbedding_bijective m (2 * m) le_rfl
  have hg : Function.Bijective
      (fun z : ℤ => z • integralSingularHomologyMap (2 * m) (hyperplaneEmbedding m) c') := by
    have h : (fun z : ℤ => z • integralSingularHomologyMap (2 * m) (hyperplaneEmbedding m) c') =
        integralSingularHomologyMap (2 * m) (hyperplaneEmbedding m) ∘ (fun z : ℤ => z • c') := by
      funext z
      simp only [Function.comp_apply, map_zsmul]
    rw [h]
    exact hι.comp hc'
  exact eq_or_eq_neg_of_generators hg hd

/-- Top evaluation: the `m`-th cap power of the weight-one Hopf class on every fundamental
class of `CP m` is `±1`. -/
theorem capPowerEvaluation_CP (m : ℕ) {c : integralSingularHomology (2 * m) (CP m)}
    (hc : Function.Bijective (fun z : ℤ => z • c)) :
    capPowerEvaluation m (projectiveClass (E := Fin (m + 1) → ℂ) 1) c = 1 ∨
      capPowerEvaluation m (projectiveClass (E := Fin (m + 1) → ℂ) 1) c = -1 := by
  induction m with
  | zero => exact CP0_aug_eq_or c hc
  | succ m ih =>
    obtain ⟨c', hc', -⟩ := exists_fundamentalClass_CP m
    have hstep : capPowerEvaluation (m + 1) (projectiveClass (E := Fin (m + 2) → ℂ) 1) c =
        capPowerEvaluation m (projectiveClass (E := Fin (m + 2) → ℂ) 1)
          (capStepTwo m (projectiveClass (E := Fin (m + 2) → ℂ) 1) c) := rfl
    have hnat : capPowerEvaluation m (projectiveClass (E := Fin (m + 2) → ℂ) 1)
        (integralSingularHomologyMap (2 * m) (hyperplaneEmbedding m) c') =
        capPowerEvaluation m (projectiveClass (E := Fin (m + 1) → ℂ) 1) c' := by
      rw [← capPowerEvaluation_natural, hyperplaneEmbedding_projectiveClass]
    rw [hstep]
    rcases hyperplane_cap_recurrence m hc hc' with h | h
    · rw [h, hnat]
      exact ih hc'
    · rw [h, map_neg, hnat]
      rcases ih hc' with h' | h'
      · right; rw [h']
      · left; rw [h', neg_neg]

/-- In particular the top cap power never vanishes on a fundamental class of `CP m`. -/
theorem capPowerEvaluation_CP_ne_zero (m : ℕ) {c : integralSingularHomology (2 * m) (CP m)}
    (hc : Function.Bijective (fun z : ℤ => z • c)) :
    capPowerEvaluation m (projectiveClass (E := Fin (m + 1) → ℂ) 1) c ≠ 0 := by
  rcases capPowerEvaluation_CP m hc with h | h <;> rw [h] <;> decide

end IndexTheory.Index.ComplexProjectiveTopEvaluation
#lint- only unusedArguments simpNF checkType synTaut

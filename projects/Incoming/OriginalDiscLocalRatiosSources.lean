/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscLocalRatios
import OriginalDiscCurveSources

/-! # Vanishing off the locus of local ratios -/
noncomputable section
open scoped nonZeroDivisors Topology
open Set Filter DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open DifferentialGeometry.ComplexDifferential.RankMass
namespace DifferentialGeometry.PDE.RicciFlow

variable (A : Type*) [CommRing A] {K : Type*} [Field K] [Algebra A K]
variable {ι : Type*}

/-- Failure to extend the projective ratios forces vanishing
for every denominator. Supply both the point and the branch versions. -/
def nativeDiscNoInverseContract {A K : Type} [CommRing A] [Field K] [Algebra A K]
    [Algebra ℂ A] {l : ℕ} (x : Fin l → K) : Prop :=
  (∃ i, x i = 1) →
    (∀ (e : A →ₐ[ℂ] ℂ), ¬ nativeDiscInverseGerm A x (RingHom.ker e) →
      ∀ n : ℕ, Algebra.trdeg ℂ A ≤ ↑n → nativeDiscMissingEvaluation n) ∧
    ∀ {Y : Type*} (L : Filter Y) (e : Y → A →ₐ[ℂ] ℂ),
      (∀ᶠ y in L, ¬ nativeDiscInverseGerm A x (RingHom.ker (e y))) →
      ∀ a ∈ nativeDiscDenominators A x, ∀ j, ∀ b : A, algebraMap A K b = a • x j →
        ∀ᶠ y in L, e y b = 0

/-- The same finite row criterion gives the pointwise obstruction
and all the componentwise germ identities on a parameterized branch. -/
theorem native_disc_no_inverse {A K : Type} [CommRing A] [Field K] [Algebra A K]
    [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A] [IsFractionRing A K]
    [Algebra ℂ A] {l : ℕ} (x : Fin l → K) : nativeDiscNoInverseContract (A := A) x := by
  intro hx
  obtain ⟨_, _, b, _, _, hf, hg⟩ := native_disc_local_ratios A x hx
  have h (e : A →ₐ[ℂ] ℂ) (he : ¬ nativeDiscInverseGerm A x (RingHom.ker e)) :
      nativeDiscEntryIdeal A x ≤ RingHom.ker e := by
    apply (hf _).mpr
    intro k j
    by_contra hn
    exact he ((hg _ (RingHom.ker_isPrime e)).mpr ⟨k, j, hn⟩)
  constructor
  · intro e he n hn
    refine ⟨A, K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, l, x, e, hx, hn, ?_⟩
    intro d hd j z hz
    exact h e he (Ideal.subset_span ⟨d, hd, j, hz⟩)
  intro Y L e he d hd j z hz
  exact he.mono fun y hy => h (e y) hy (Ideal.subset_span ⟨d, hd, j, hz⟩)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_no_inverse))

end DifferentialGeometry.PDE.RicciFlow
end

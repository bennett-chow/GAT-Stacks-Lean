/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscProjEval
import OriginalDiscProjCoverSources

/-! # Missing complex evaluations of a projective model -/
noncomputable section
open CategoryTheory AlgebraicGeometry Filter
namespace DifferentialGeometry.PDE.RicciFlow

variable {σ : Type*} {A : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- Detect missing evaluations and vanishing along every missing
family using the actual morphism and the same rational tuple. -/
def nativeDiscProjectiveEvaluationContract : Prop :=
  ∀ {l : ℕ} (v : Fin l → A), (∀ i, v i ∈ 𝒜 1) →
    Algebra.adjoin (𝒜 0) (Set.range v) = ⊤ →
    ∀ {M X : Scheme.{0}} [IsIntegral M] [IsIntegral X] (p : M ⟶ X)
      (f : X ⟶ Spec (CommRingCat.of (𝒜 0))) [IsSeparated f]
      (i : M ⟶ Proj 𝒜) [IsClosedImmersion i], p ≫ f = i ≫ Proj.toSpecZero 𝒜 →
    ∀ W : X.Opens, Nonempty W → IsIso (p ∣_ W) →
    ∃ x : Fin l → X.functionField, (∃ k, x k = 1) ∧
      ∀ (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U] [IsNoetherianRing Γ(X, U)]
        [IsIntegrallyClosed Γ(X, U)] [Algebra ℂ Γ(X, U)],
        let missing := fun e : Γ(X, U) →ₐ[ℂ] ℂ =>
          ¬ ∃ O : X.Opens, hU.fromSpec ⟨RingHom.ker e, RingHom.ker_isPrime e⟩ ∈ O ∧
            IsIso (p ∣_ O)
        (∀ e, missing e → ∀ n : ℕ, Algebra.trdeg ℂ Γ(X, U) ≤ ↑n →
          nativeDiscMissingEvaluation n) ∧
        ∀ {Y : Type*} (L : Filter Y) (e : Y → Γ(X, U) →ₐ[ℂ] ℂ),
          (∀ᶠ y in L, missing (e y)) →
          ∀ a ∈ nativeDiscDenominators Γ(X, U) x, ∀ j, ∀ b : Γ(X, U),
            algebraMap Γ(X, U) X.functionField b = a • x j → ∀ᶠ y in L, e y b = 0

/-- A fixed normalized tuple works for every affine chart
and for every family staying outside the isomorphism locus. -/
theorem native_disc_projective_evaluation :
    nativeDiscProjectiveEvaluationContract 𝒜 := by
  intro l v h hv M X _ _ p f _ i hi he W hw ho
  obtain ⟨x, hx, _, hloc⟩ := native_disc_projective_locus 𝒜 v h hv p f i he W hw ho
  refine ⟨x, hx, ?_⟩
  intro U hU _ _ _ _ missing
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  have hq := (native_disc_proj_eval p U hU x hx fun t => (hloc U hU t).2).2
  have hn (e : Γ(X, U) →ₐ[ℂ] ℂ) (hm : missing e) :
      ¬ nativeDiscInverseGerm Γ(X, U) x (RingHom.ker e) :=
    fun hr => hm ((hq ⟨RingHom.ker e, RingHom.ker_isPrime e⟩).mp hr)
  obtain ⟨hp, hf⟩ := native_disc_no_inverse (A := Γ(X, U)) x hx
  refine ⟨fun e hmiss => hp e (hn e hmiss), ?_⟩
  intro Y L e hmiss
  exact hf L e (hmiss.mono fun y hy => hn (e y) hy)

run_cmd Lean.Elab.Command.elabCommand (←
  `(command| #print axioms native_disc_projective_evaluation))

end DifferentialGeometry.PDE.RicciFlow
end

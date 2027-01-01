/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscProjBranch
import OriginalDiscProjEvalSources

/-! # Exceptional cover for a projective resolution -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
local notation "Sc" => C^∞⟮II, M; ℝ⟯

variable [T2Space M]
variable {σ : Type*} {A : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- Exceptional regular cover from the given projective model
and center data, with no cleared rows or rank assumption. -/
def nativeDiscProjectiveRankContract (h : SmoothRiemannianMetric II M) : Prop :=
  ∀ {l : ℕ} (v : Fin l → A), (∀ i, v i ∈ 𝒜 1) →
    Algebra.adjoin (𝒜 0) (Set.range v) = ⊤ →
    ∀ {N X : Scheme.{0}} [IsIntegral N] [IsIntegral X] (p : N ⟶ X)
      (f : X ⟶ Spec (CommRingCat.of (𝒜 0))) [IsSeparated f]
      (i : N ⟶ Proj 𝒜) [IsClosedImmersion i], p ≫ f = i ≫ Proj.toSpecZero 𝒜 →
    ∀ W : X.Opens, Nonempty W → IsIso (p ∣_ W) →
  CanonicalKahlerPotential.IsKahler h →
  ∀ (Ω : TopologicalSpace.Opens M) {ι : Type*} [Fintype ι] (r : M → ι → ℝ),
    (∀ p, p ∈ Ω ↔ 0 < ∏ i, r p i) →
    (∀ i, ContMDiff II 𝓘(ℝ) ∞ (fun x => r x i)) →
    ∀ (Θ : Form E M 2) (n : ℕ), IsSemipositive11 Θ →
    (∀ c, nativeDiscProjectedCenter p Ω r Θ n c) →
    ∀ F : C^∞⟮II, Ω; ℝ⟯, (∀ x, F x = 1 - Real.log (∏ i, r x i)) →
      ∀ p : M, ∃ O : Set M, IsOpen O ∧ p ∈ O ∧
        nativeDiscAdaptedPatch F (h.restrictOpen Ω)
          (DifferentialForm.pullback (Subtype.val : Ω → M) contMDiff_subtype_val Θ) n
          {y | (y : M) ∈ O}

/-- Apply the actual projective evaluation criterion to each
center and then the rank and capacity cover for the same forms. -/
theorem native_disc_projective_rank (h : SmoothRiemannianMetric II M) :
    nativeDiscProjectiveRankContract 𝒜 h := by
  intro l v hv hg N X _ _ p f _ i hi he W hw hiW hh Ω ι _ r ho hs Θ n ht hc
  obtain ⟨x, hx, hm⟩ := native_disc_projective_evaluation 𝒜 v hv hg p f i he W hw hiW
  apply native_disc_affine_cover h hh Ω r ho hs Θ n ht
  have hvanish (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U] [IsNoetherianRing Γ(X, U)]
      [IsIntegrallyClosed Γ(X, U)] [Algebra ℂ Γ(X, U)] (e : Γ(X, U) →ₐ[ℂ] ℂ)
      (he : ¬ ∃ O : X.Opens, hU.fromSpec ⟨RingHom.ker e, RingHom.ker_isPrime e⟩ ∈ O ∧
        IsIso (p ∣_ O)) :
      ∀ a ∈ nativeDiscDenominators Γ(X, U) x, ∀ j, ∀ b : Γ(X, U),
        algebraMap Γ(X, U) X.functionField b = a • x j → e b = 0 := by
    intro a ha j b hb
    exact eventually_pure.mp ((hm U hU).2 (pure e) id (eventually_pure.mpr he) a ha j b hb)
  exact fun c => native_disc_proj_branch Θ p x hx hvanish Ω r ho n c (hc c)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_projective_rank))

end DifferentialGeometry.PDE.RicciFlow
end

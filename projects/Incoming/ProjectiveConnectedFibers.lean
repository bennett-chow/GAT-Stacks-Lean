/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import ProjectiveComplexPoints
import Mathlib.AlgebraicGeometry.Birational.Birational
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-! Proposed connected-fiber interface for agreement with Peng. The proof is open. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits
namespace AlgebraicGeometry.ProjectiveConnectedFibers

open ProjectiveComplexPoints AffineComplexCoordinates

local notation "S" => Spec (CommRingCat.of ℂ)

/-- Relative projectivity over a complex projective target, using ℙⁿ ×_ℂ Y. -/
def ProjectiveOver {X Y : Scheme.{0}} (sY : Y ⟶ S) (f : X ⟶ Y) : Prop :=
  ∃ (n : ℕ) (j : X ⟶ pullback (projectiveBase n) sY),
    IsClosedImmersion j ∧ j ≫ pullback.snd (projectiveBase n) sY = f

/-- The given morphism restricts to an isomorphism on dense opens. -/
def BirationalOnDenseOpens {X Y : Scheme.{0}} (f : X ⟶ Y) : Prop :=
  ∃ b : X.PartialIso Y, b.source.ι ≫ f = b.iso.hom ≫ b.target.ι

/-- For an integral target, normality says its local domains are integrally closed. -/
def NormalLocalRings (Y : Scheme.{0}) : Prop :=
  ∀ y : Y, IsDomain (Y.presheaf.stalk y) ∧ IsIntegrallyClosed (Y.presheaf.stalk y)

/-- Compare the scheme fiber to the ordinary subspace using its actual first projection. -/
def FiberHomeomorphStatement : Prop :=
  ∀ {X Y : Scheme.{0}} (sX : X ⟶ S) (sY : Y ⟶ S) (f : X ⟶ Y) (hf : f ≫ sY = sX),
    HasProjectiveEmbedding sX → HasProjectiveEmbedding sY →
    ∀ y : OverPoint sY,
      let sF := pullback.snd f y.1
      letI := ordinaryTopology sX
      letI := ordinaryTopology sF
      ∃ e : OverPoint sF ≃ₜ {x : OverPoint sX // complexPointMap sX sY f hf x = y},
        ∀ p : OverPoint sF, (e p).1.1 = p.1 ≫ pullback.fst f y.1

/-- Every complex point has a nonempty connected inverse image in the ordinary topology. -/
def ConnectedFiberStatement : Prop :=
  ∀ {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    (sX : X ⟶ S) (sY : Y ⟶ S) (f : X ⟶ Y) (hf : f ≫ sY = sX),
    HasProjectiveEmbedding sX → HasProjectiveEmbedding sY →
    ProjectiveOver sY f → BirationalOnDenseOpens f → NormalLocalRings Y →
    ∀ y : OverPoint sY,
      letI := ordinaryTopology sX
      IsConnected ((complexPointMap sX sY f hf) ⁻¹' ({y} : Set (OverPoint sY)))

end AlgebraicGeometry.ProjectiveConnectedFibers

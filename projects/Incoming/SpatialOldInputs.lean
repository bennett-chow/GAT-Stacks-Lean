/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import RegularApproximation

/-! # Smoothing a bounded old potential on the resolution -/

noncomputable section

open Bundle Set Filter Manifold ComplexManifold DifferentialGeometry
open DifferentialGeometry.ComplexDifferential
open scoped Manifold ContDiff Topology

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]

local notation "I" => 𝓘(ℝ, E)

variable [T2Space G] [CompactSpace G]

open ComplexManifold.PotentialCurrent
open FCapacityCanonicalApproximation FCapacityReferenceVolumeRicciProof
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.DifferentialForm (pullback)
local notation "Sc" => C^∞⟮I, G; ℝ⟯

/-- Approximate the old input at the chosen scales. Its derivatives
on compact subsets can be read from eventual equality on a neighborhood.
No uniform convergence on the deleted locus is asserted. -/
def SpatialOld (Ω : TopologicalSpace.Opens G) [SigmaCompactSpace Ω]
    (h : SmoothRiemannianMetric I G) (A : Form E G 2)
    (f L : C^∞⟮I, Ω; ℝ⟯) (δ : ℕ → ℝ) : Prop :=
  let β := canonicalFundamentalForm h
  let p := fun H : Form E G 2 => pullback (Subtype.val : Ω → G) contMDiff_subtype_val H
  Dense (Ω : Set G) → CanonicalKahlerPotential.IsKahler h →
  IsClosedReal11 A → IsSemipositive11 A →
  (∃ B : ℝ, 0 ≤ B ∧ ∀ x, |f x| ≤ B) →
  (∀ x, SemiposAt (p A + manifoldDdc J f f.contMDiff) x) →
  (∀ x, L x ≤ 0) → (∀ z, IsCompact {x | z ≤ L x}) →
  (∀ x, SemiposAt (p β + manifoldDdc J L L.contMDiff) x) →
  (∀ j, 0 < δ j) → Tendsto δ atTop (𝓝 0) →
  ∃ r : ℕ → Sc, (∃ B : ℝ, ∀ j x, |r j x| ≤ B) ∧
    (∀ x : Ω, Tendsto (fun j => r j x.val) atTop (𝓝 (f x))) ∧
    (∀ K : Set Ω, IsCompact K → ∃ U : Set Ω, IsOpen U ∧ K ⊆ U ∧
      ∀ᶠ j in atTop, ∀ x ∈ U, r j x.val = f x + δ j * L x) ∧
    ∀ j x v, 0 ≤ A x ![v, J x v] + δ j * β x ![v, J x v] +
      localDdc (r j) x v (J x v)


end MMPCheck.Projective
end

/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscProjCover
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClockRestriction

/-! # Finite principal descriptions of a prescribed projective open -/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow

universe u
variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

open Filter
open scoped _root_.Topology ContDiff

/-- A quasi-compact open in the given closed immersion has
a finite principal cover on the given standard affine charts. -/
def nativeDiscOpenRowsContract : Prop :=
  ∀ {X : Scheme.{u}} (i : X ⟶ Proj 𝒜) [IsClosedImmersion i] (O : X.Opens),
    IsCompact (O : Set X) →
    ∀ {β : Type*} (v : β → A), (∀ b, v b ∈ 𝒜 1) →
      Algebra.adjoin (𝒜 0) (Set.range v) = ⊤ →
      ∃ (L : Type u) (_ : Fintype L) (a : L → β)
        (d : ∀ r, Γ(X, i ⁻¹ᵁ Proj.basicOpen 𝒜 (v (a r)))),
        ∀ x : X, x ∈ O ↔ ∃ r, x ∈ X.basicOpen (d r)

/-- Choose the principal neighborhoods inside the requested
open before passing to a finite subcover. The empty open is allowed. -/
theorem native_disc_open_rows : nativeDiscOpenRowsContract 𝒜 := by
  classical
  intro X i _ O hk β v hv ha
  let U := fun b => i ⁻¹ᵁ Proj.basicOpen 𝒜 (v b)
  have hu (b) : IsAffineOpen (U b) :=
    (Proj.isAffineOpen_basicOpen 𝒜 (v b) (hv b) Nat.one_pos).preimage i
  have hp (x : O) : ∃ (b : β) (d : Γ(X, U b)), X.basicOpen d ≤ O ∧ x.val ∈ X.basicOpen d := by
    obtain ⟨b, hb⟩ := (native_disc_proj_cover 𝒜 v hv ha).1 (i x.val)
    exact ⟨b, (hu b).exists_basicOpen_le x hb⟩
  choose b d hd using hp
  obtain ⟨s, hs⟩ := hk.elim_finite_subcover
    (fun x : O => (X.basicOpen (d x) : Set X)) (fun x => (X.basicOpen (d x)).isOpen)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, (hd ⟨x, hx⟩).2⟩)
  refine ⟨↥s, inferInstance, fun r => b r.val, fun r => d r.val, ?_⟩
  intro x
  constructor
  · intro hx
    obtain ⟨r, hr, hi⟩ := Set.mem_iUnion₂.mp (hs hx)
    exact ⟨⟨r, hr⟩, hi⟩
  · rintro ⟨r, hr⟩
    exact (hd r.val).1 hr

end DifferentialGeometry.PDE.RicciFlow
end

/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of local Hermitian weights.
-/
import AffineDomainTransfer
import AmbientAtlasSmooth

/-! # Transferring the smooth germ of a Hermitian weight

The preimage of each Zariski open is open in the ordinary topology.
Thus the values of a weight outside the domain of its frame have no
effect on its smooth germs inside that domain.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology
open AlgebraicGeometry.AffineComplexCoordinates AlgebraicGeometry.ProjectiveComplexPoints

namespace MMPCheck

open Projective
local notation "Sℂ" => Spec (CommRingCat.of ℂ)

variable {X : Scheme.{0}}

/-- On each affine chart it suffices to check the inverse images of
principal opens. These are the nonvanishing sets of regular functions. -/
theorem ordinary_underlying_continuous (s : X ⟶ Sℂ) :
    letI := ordinaryTopology s
    Continuous (underlyingPoint s) := by
  apply continuous_sSup_dom.mpr
  rintro t ⟨A, c, ht⟩
  let := c.toAlgebra
  obtain ⟨n, r, P, j, hj, _, rfl⟩ := ht
  apply continuous_coinduced_dom.mpr
  let := affineTopology P
  apply continuous_def.mpr
  intro W hW
  apply isOpen_iff_forall_mem_open.mpr
  intro a ha
  have ho : IsOpen (j ⁻¹' W) := hW.preimage j.continuous
  obtain ⟨_, ⟨f, rfl⟩, haf, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp ho
      (a.val (IsLocalRing.closedPoint ℂ)) ha
  exact ⟨principalDomain f, fun _ hb => hsub hb, principalDomain_isOpen P f, haf⟩

/-- Agreement on the complex points of the open supporting each frame
transfers its ambient smooth representative there. -/
theorem hermitian_germs {κ : Type*} {n : ℕ} (s : X ⟶ Sℂ)
    (U : κ → X.Opens) (w : OverPoint s → Fin (n + 1) → ℂ)
    (S H : κ → (Sℂ ⟶ X) → ℝ) :
    letI := ordinaryTopology s
    (∀ j (y : OverPoint s), y.val (IsLocalRing.closedPoint ℂ) ∈ U j → S j y.val = H j y.val) →
    (∀ j (y : OverPoint s), y.val (IsLocalRing.closedPoint ℂ) ∈ U j →
      AmbientSmoothGerm w y (H j ∘ Subtype.val)) →
    ∀ j (y : OverPoint s), y.val (IsLocalRing.closedPoint ℂ) ∈ U j →
      AmbientSmoothGerm w y (S j ∘ Subtype.val) := by
  let := ordinaryTopology s
  intro h hH j y hy
  obtain ⟨m, C, P, hc, hs, he⟩ := hH j y hy
  refine ⟨m, C, P, hc, hs, ?_⟩
  have ho : IsOpen (underlyingPoint s ⁻¹' (U j : Set X)) :=
    (U j).isOpen.preimage (ordinary_underlying_continuous s)
  filter_upwards [he, ho.mem_nhds hy] with t ht hU
  exact ht.trans (h j t hU).symm

end MMPCheck
end

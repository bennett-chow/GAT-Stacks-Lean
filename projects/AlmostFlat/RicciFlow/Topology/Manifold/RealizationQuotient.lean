/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.Manifold.OrbitIdentificationC1
import RicciFlow.Geometry.Manifold.AtlasIdentity

/-! # The original target of a quotient in a realization atlas

Changing the atlas on the covering space preserves the literal projection
and its orbit fibers. Its local C1 regularity follows from the actual C1
identity between the two atlases. The canonical smooth orbit quotient is
therefore smoothly diffeomorphic to the original smooth compact target.
-/

noncomputable section
open Set Manifold
open scoped Manifold ContDiff
namespace DifferentialGeometry.Topology.Manifold
variable {P Q R H K X Y Γ ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup R] [NormedSpace ℝ R]
  [TopologicalSpace H] {I : ModelWithCorners ℝ P H}
  [TopologicalSpace K] {J : ModelWithCorners ℝ R K} [J.Boundaryless]
  [TopologicalSpace X] [ChartedSpace H X] [T2Space X] [LocallyCompactSpace X]
  [TopologicalSpace Y] [ChartedSpace K Y] [IsManifold J ∞ Y] [T2Space Y]
  [Group Γ] [MulAction Γ X] [ContinuousConstSMul Γ X]
  [ProperlyDiscontinuousSMul Γ X] [IsCancelSMul Γ X]
  [CompactSpace (MulAction.orbitRel.Quotient Γ X)]

/-- The same quotient projection in a coframe realization atlas still
identifies its canonical smooth quotient smoothly with the original target.
Smoothness of the original projection itself is not asserted. -/
theorem nonempty_smooth_orbitQuotient_of_realization
    (f : ι → PartialDiffeomorph I 𝓘(ℝ, Q) X Q 1)
    (hcover : ∀ x : X, ∃ i, x ∈ (f i).source)
    (p : X → Y) (hp : IsLocalDiffeomorph I J 1 p)
    (hsurj : Function.Surjective p)
    (hfiber : ∀ x y : X, p x = p y ↔ x ∈ MulAction.orbit Γ y) :
    let _ := chartedSpaceOfOpenCover (fun i => (f i).toOpenPartialHomeomorph) hcover
    ∀ (_ : IsManifold 𝓘(ℝ, Q) ∞ X) (_ : ContMDiffConstSMul 𝓘(ℝ, Q) ∞ Γ X),
      Nonempty (MulAction.orbitRel.Quotient Γ X ≃ₘ⟮𝓘(ℝ, Q), J⟯ Y) := by
  have hid := exists_identity_diffeomorph_of_partialDiffeomorph_cover f hcover
  let _ := chartedSpaceOfOpenCover (fun i => (f i).toOpenPartialHomeomorph) hcover
  dsimp only
  intro hman haction
  let _ := hman
  let _ := haction
  obtain ⟨e, _, hei⟩ := hid
  have hnew : IsLocalDiffeomorph 𝓘(ℝ, Q) J 1 (p ∘ e.symm) := by
    intro x
    exact (e.symm.isLocalDiffeomorph x).comp J (P := Y) (hp (e.symm x))
  have hpnew : IsLocalDiffeomorph 𝓘(ℝ, Q) J 1 p := by
    simpa only [hei, Function.comp_id] using hnew
  exact MulAction.nonempty_orbitQuotient_smooth_diffeomorph_of_C1 hpnew hsurj hfiber

end DifferentialGeometry.Topology.Manifold

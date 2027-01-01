/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.SmoothSigma
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-! # The second-coordinate map of the original constant-family sigma atlas -/

public section
noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace Smoothability

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {ι : Type*}

/-- On a constant family, projection to the second coordinate is smooth. -/
theorem contMDiff_sigmaSnd : ContMDiff I I ∞ (fun z : Σ _ : ι, M => z.2) :=
  (contMDiff_sigma_iff _).mpr fun _ => contMDiff_id

/-- The original component coordinate is a local diffeomorphism; its inverse locally
is the original component inclusion. -/
theorem isLocalDiffeomorph_sigmaSnd :
    IsLocalDiffeomorph I I ∞ (fun z : Σ _ : ι, M => z.2) := by
  intro x
  let φ : PartialDiffeomorph I I (Σ _ : ι, M) M ∞ :=
    { toFun := fun z => z.2
      invFun := fun y => ⟨x.1, y⟩
      source := range (fun y : M => (⟨x.1, y⟩ : Σ _ : ι, M))
      target := univ
      map_source' := fun _ _ => mem_univ _
      map_target' := fun _ _ => mem_range_self _
      left_inv' := by
        rintro z ⟨y, rfl⟩
        rfl
      right_inv' := fun _ _ => rfl
      open_source := IsOpenEmbedding.sigmaMk.isOpen_range
      open_target := isOpen_univ
      contMDiffOn_toFun := contMDiff_sigmaSnd.contMDiffOn
      contMDiffOn_invFun := (contMDiff_sigmaMk (I := I) (M := fun _ : ι => M) x.1).contMDiffOn }
  exact TauCeti.isLocalDiffeomorphAt_of_eqOn (Φ := φ) ⟨x.2, rfl⟩ (fun _ _ => rfl)

end Smoothability

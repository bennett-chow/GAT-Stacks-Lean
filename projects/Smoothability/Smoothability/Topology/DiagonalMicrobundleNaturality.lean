/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.MicrobundlePullback
public import Smoothability.Topology.MicrobundleNeighborhoodEquiv

/-! # Homeomorphism naturality of the original diagonal microbundle

The actual diagonal on the source is identified with the literal pullback of
that on the target. The comparison uses the given homeomorphism in both old
coordinates, retains the new base coordinate and preserves both original maps.
No atlas, stable classifier or characteristic class is selected.
-/

public section

namespace Smoothability

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- A homeomorphism identifies the original diagonal total space with the
actual pullback of the target diagonal, keeping the source base fixed. -/
@[expose] def diagonalPullbackHomeomorph (e : M ≃ₜ N) :
    (M × M) ≃ₜ MicrobundlePullback.Space (ContinuousMap.ofClass e)
      (topologicalDiagonalProjection (M := N)) where
  toFun z := ⟨(z.1, (e z.1, e z.2)), rfl⟩
  invFun z := (z.val.1, e.symm z.val.2.2)
  left_inv z := Prod.ext rfl (e.symm_apply_apply z.2)
  right_inv z := by
    apply Subtype.ext
    change (z.val.1, (e z.val.1, e (e.symm z.val.2.2))) = z.val
    exact Prod.ext rfl (Prod.ext z.property (e.apply_symm_apply z.val.2.2))
  continuous_toFun :=
    (continuous_fst.prodMk ((e.continuous.comp continuous_fst).prodMk
      (e.continuous.comp continuous_snd))).subtype_mk _
  continuous_invFun :=
    (continuous_fst.comp continuous_subtype_val).prodMk
      (e.symm.continuous.comp (continuous_snd.comp
        (continuous_snd.comp continuous_subtype_val)))

/-- Forward coordinates retain the original base and use the specified map twice. -/
theorem diagonalPullbackHomeomorph_apply (e : M ≃ₜ N) (z : M × M) :
    (diagonalPullbackHomeomorph e z).val = (z.1, (e z.1, e z.2)) := rfl

/-- The inverse uses the original inverse homeomorphism on the second fibre coordinate. -/
theorem diagonalPullbackHomeomorph_symm_apply (e : M ≃ₜ N)
    (z : MicrobundlePullback.Space (ContinuousMap.ofClass e)
      (topologicalDiagonalProjection (M := N))) :
    (diagonalPullbackHomeomorph e).symm z = (z.val.1, e.symm z.val.2.2) := rfl

/-- The comparison preserves the original projection as an equality of continuous maps. -/
theorem diagonalPullbackHomeomorph_projection (e : M ≃ₜ N) :
    (MicrobundlePullback.projection (ContinuousMap.ofClass e)
      (topologicalDiagonalProjection (M := N))).comp
        (ContinuousMap.ofClass (diagonalPullbackHomeomorph e)) =
      topologicalDiagonalProjection (M := M) := rfl

/-- The other side of the pullback square is the given homeomorphism on both factors. -/
theorem diagonalPullbackHomeomorph_lift (e : M ≃ₜ N) :
    (MicrobundlePullback.lift (ContinuousMap.ofClass e)
      (topologicalDiagonalProjection (M := N))).comp
        (ContinuousMap.ofClass (diagonalPullbackHomeomorph e)) =
      ContinuousMap.ofClass (e.prodCongr e) := rfl

/-- The original diagonal maps to the actual pulled-back target diagonal section. -/
theorem diagonalPullbackHomeomorph_section (e : M ≃ₜ N) (x : M) :
    diagonalPullbackHomeomorph e (topologicalDiagonalSection x) =
      MicrobundlePullback.sectionMap (ContinuousMap.ofClass e)
        (topologicalDiagonalSection (M := N))
        (topologicalDiagonalProjection (M := N)) (fun _ => rfl) x := rfl

/-- The original section is recovered by the actual inverse comparison. -/
theorem diagonalPullbackHomeomorph_symm_section (e : M ≃ₜ N) (x : M) :
    (diagonalPullbackHomeomorph e).symm
      (MicrobundlePullback.sectionMap (ContinuousMap.ofClass e)
        (topologicalDiagonalSection (M := N))
        (topologicalDiagonalProjection (M := N)) (fun _ => rfl) x) =
      topologicalDiagonalSection x := by
  exact Prod.ext rfl (e.symm_apply_apply x)

/-- The same global map supplies a full-source section-neighborhood equivalence.
This is the geometric naturality input for an invariant of the original microbundle. -/
@[expose] def diagonalPullbackNeighborhoodEquiv (e : M ≃ₜ N) :
    SectionNeighborhoodEquiv (topologicalDiagonalSection (M := M))
      (topologicalDiagonalProjection (M := M))
      (MicrobundlePullback.sectionMap (ContinuousMap.ofClass e)
        (topologicalDiagonalSection (M := N))
        (topologicalDiagonalProjection (M := N)) (fun _ => rfl))
      (MicrobundlePullback.projection (ContinuousMap.ofClass e)
        (topologicalDiagonalProjection (M := N))) where
  chart := (diagonalPullbackHomeomorph e).toOpenPartialHomeomorph
  source_section := fun _ => trivial
  target_section := fun _ => trivial
  map_section := diagonalPullbackHomeomorph_section e
  map_projection := fun _ _ => rfl

/-- The actual neighborhood map has the original coordinate formula everywhere. -/
theorem diagonalPullbackNeighborhoodEquiv_apply (e : M ≃ₜ N) (z : M × M) :
    ((diagonalPullbackNeighborhoodEquiv e).chart z).val = (z.1, (e z.1, e z.2)) := rfl

/-- The pullback comparison is determined by the two original legs of its square. -/
theorem diagonalPullbackHomeomorph_unique (e : M ≃ₜ N)
    (f : M × M → MicrobundlePullback.Space (ContinuousMap.ofClass e)
      (topologicalDiagonalProjection (M := N)))
    (hp : ∀ z, (f z).val.1 = z.1)
    (hl : ∀ z, (f z).val.2 = (e z.1, e z.2)) :
    f = diagonalPullbackHomeomorph e := by
  funext z
  exact Subtype.ext (Prod.ext (hp z) (hl z))

end Smoothability

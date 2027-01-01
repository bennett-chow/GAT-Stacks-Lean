/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Topology.Homotopy.BallHomotopyExtension
import Mathlib.Topology.Homotopy.Basic

/-!
# Transfer of extensions from a sphere to its ball

The homotopy extension property of a closed ball makes existence of a ball extension
invariant under homotopy of the sphere map. A useful consequence transfers an ambient
deformation through a retraction, provided its terminal slice and boundary cylinder
lie in the domain of that retraction.

The sphere and ball may belong to any real normed space, including the zero space.
No separation or compactness assumption is imposed on the target.
-/

open Set Metric

namespace ContinuousMap

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]

/-- A sphere map homotopic to a map that extends to the closed ball also extends.
The boundary equation uses the canonical sphere-to-ball inclusion. -/
theorem Homotopic.exists_ball_extension
    {f g : C(sphere (0 : E) 1, X)} (h : f.Homotopic g)
    (A : C(closedBall (0 : E) 1, X))
    (hA : ∀ s : sphere (0 : E) 1,
      A ⟨s.val, sphere_subset_closedBall s.property⟩ = g s) :
    ∃ F : C(closedBall (0 : E) 1, X),
      ∀ s : sphere (0 : E) 1, F ⟨s.val, sphere_subset_closedBall s.property⟩ = f s := by
  obtain ⟨B⟩ := h
  obtain ⟨F, _, hF⟩ :=
    DifferentialGeometry.Topology.exists_continuous_ball_homotopy_extension
      A B.symm.toContinuousMap (fun s => (B.symm.apply_zero s).trans (hA s).symm)
  refine ⟨⟨fun x => F (1, x), F.continuous.comp (continuous_const.prodMk continuous_id)⟩, ?_⟩
  intro s
  exact (hF 1 s).trans (B.symm.apply_one s)

/-- Existence of a continuous extension from the unit sphere to the closed unit ball
is invariant under homotopy. -/
theorem Homotopic.ball_extension_iff
    {f g : C(sphere (0 : E) 1, X)} (h : f.Homotopic g) :
    (∃ F : C(closedBall (0 : E) 1, X),
      ∀ s : sphere (0 : E) 1, F ⟨s.val, sphere_subset_closedBall s.property⟩ = f s) ↔
    (∃ G : C(closedBall (0 : E) 1, X),
      ∀ s : sphere (0 : E) 1, G ⟨s.val, sphere_subset_closedBall s.property⟩ = g s) := by
  constructor
  · rintro ⟨F, hF⟩
    exact h.symm.exists_ball_extension F hF
  · rintro ⟨G, hG⟩
    exact h.exists_ball_extension G hG

/-- A ball extension gives a null-homotopy that fixes any prescribed point of the sphere.
The homotopy evaluates the extension on the straight segment from each sphere point
to the prescribed point. -/
theorem homotopicRel_const_of_ball_extension
    {f : C(sphere (0 : E) 1, X)} (F : C(closedBall (0 : E) 1, X))
    (hF : ∀ s : sphere (0 : E) 1,
      F ⟨s.val, sphere_subset_closedBall s.property⟩ = f s)
    (s₀ : sphere (0 : E) 1) :
    f.HomotopicRel (const _ (f s₀)) {s₀} := by
  let N : C(unitInterval × sphere (0 : E) 1, closedBall (0 : E) 1) :=
    ⟨fun p => ⟨(1 - p.1.val) • p.2.val + p.1.val • s₀.val,
      convex_closedBall (0 : E) 1
        (sphere_subset_closedBall p.2.property) (sphere_subset_closedBall s₀.property)
        (sub_nonneg.mpr p.1.property.2) p.1.property.1 (sub_add_cancel _ _)⟩, by fun_prop⟩
  refine ⟨{ toContinuousMap := F.comp N
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro s
    simpa [N] using hF s
  · intro s
    simpa [N] using hF s₀
  · intro t s hs
    obtain rfl := Set.mem_singleton_iff.mp hs
    simpa [N, ← add_smul] using hF s

/-- Transfer an ambient ball deformation through a retraction `Q : Z → Y`.

The initial boundary is `α`; the terminal ball and the entire boundary cylinder
lie in `Z`. The conclusion is a continuous ball extension with boundary exactly `α`.
There is no requirement that intermediate interior points of `H` lie in `Z`.
Both `Y` and `Z` carry the subspace topologies inherited from `X`. -/
theorem exists_ball_extension_of_retraction
    {Y Z : Set X} (hYZ : Y ⊆ Z) (Q : C(Z, Y))
    (hQ : ∀ y : Y, Q ⟨y.val, hYZ y.property⟩ = y)
    (α : C(sphere (0 : E) 1, Y))
    (H : C(unitInterval × closedBall (0 : E) 1, X))
    (hzero : ∀ s : sphere (0 : E) 1,
      H (0, ⟨s.val, sphere_subset_closedBall s.property⟩) = (α s).val)
    (hone : ∀ x : closedBall (0 : E) 1, H (1, x) ∈ Z)
    (hside : ∀ (t : unitInterval) (s : sphere (0 : E) 1),
      H (t, ⟨s.val, sphere_subset_closedBall s.property⟩) ∈ Z) :
    ∃ F : C(closedBall (0 : E) 1, Y),
      ∀ s : sphere (0 : E) 1, F ⟨s.val, sphere_subset_closedBall s.property⟩ = α s := by
  let A : C(closedBall (0 : E) 1, Y) :=
    ⟨fun x => Q ⟨H (1, x), hone x⟩,
      Q.continuous.comp
        ((H.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _)⟩
  let β : C(sphere (0 : E) 1, Y) := A.comp (inclusion sphere_subset_closedBall)
  let B : α.Homotopy β :=
    { toFun := fun p => Q ⟨H (p.1, ⟨p.2.val, sphere_subset_closedBall p.2.property⟩),
        hside p.1 p.2⟩
      continuous_toFun := Q.continuous.comp
        ((H.continuous.comp (continuous_fst.prodMk
          ((continuous_subtype_val.comp continuous_snd).subtype_mk _))).subtype_mk _)
      map_zero_left := fun s =>
        (congrArg Q (Subtype.ext (hzero s))).trans (hQ (α s))
      map_one_left := fun _ => rfl }
  exact (show α.Homotopic β from ⟨B⟩).exists_ball_extension A (fun _ => rfl)

end ContinuousMap

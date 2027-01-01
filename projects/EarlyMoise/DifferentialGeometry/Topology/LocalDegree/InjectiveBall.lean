import DifferentialGeometry.Topology.Homotopy.BallSecant
import DifferentialGeometry.Topology.LocalDegree.Boundary
import Mathlib.Topology.ContinuousMap.Algebra

open Metric
open scoped unitInterval

namespace DifferentialGeometry.LocalDegree

open DifferentialGeometry.Homology (puncturedSpaceSphereHomotopyEquiv
  puncturedSpaceSphereHomotopyEquiv_apply)
open DifferentialGeometry.Topology (sphereAffineHomeomorph sphereAffineHomeomorph_apply
  ballSecantFamily ballSecantFamily_zero ballSecantFamily_one_neg
  ballSecantFamily_ne_zero ballSecantHomotopy)

universe u

section CenterTranslation

variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [AddGroup F] [TopologicalSpace F] [IsTopologicalAddGroup F] {r : ℝ}
  (hr : 0 < r) (f : C(closedBall (0 : E) r, F)) (hf : Function.Injective f)

include hf in
theorem ballMap_sub_center_ne_zero (x : closedBall (0 : E) r)
    (hx : x.val ∈ sphere (0 : E) r) :
    (f - ContinuousMap.const (closedBall (0 : E) r) (f ⟨0, mem_closedBall_self hr.le⟩)) x ≠ 0 := by
  have h := ballSecantFamily_ne_zero f hf hr (0, ⟨x.val, hx⟩)
  simpa only [ballSecantFamily_zero f hr.le, ContinuousMap.sub_apply,
    ContinuousMap.const_apply] using h

end CenterTranslation

section Maps

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℝ}
  (hr : 0 < r) (f : C(closedBall (0 : E) r, F)) (hf : Function.Injective f)

noncomputable def normalizedBallSecantFamily :
    C(I × sphere (0 : E) 1, sphere (0 : F) 1) :=
  (puncturedSpaceSphereHomotopyEquiv F).toFun.comp
    ⟨fun q => ballSecantHomotopy f hf hr
      (q.1, sphereAffineHomeomorph (0 : E) r hr q.2), by fun_prop⟩

theorem normalizedBallSecantFamily_apply (q : I × sphere (0 : E) 1) :
    (normalizedBallSecantFamily hr f hf q : F) =
      let v := ballSecantFamily f (q.1, sphereAffineHomeomorph (0 : E) r hr q.2)
      ‖v‖⁻¹ • v :=
  puncturedSpaceSphereHomotopyEquiv_apply F _

noncomputable def normalizedBallSecantMap : C(sphere (0 : E) 1, sphere (0 : F) 1) :=
  (normalizedBallSecantFamily hr f hf).curry 1

theorem normalizedBallSecantMap_neg (x : sphere (0 : E) 1) :
    normalizedBallSecantMap hr f hf (-x) = -normalizedBallSecantMap hr f hf x := by
  apply Subtype.ext
  change (normalizedBallSecantFamily hr f hf (1, -x) : F) =
    -(normalizedBallSecantFamily hr f hf (1, x) : F)
  rw [normalizedBallSecantFamily_apply, normalizedBallSecantFamily_apply]
  have hanti : sphereAffineHomeomorph (0 : E) r hr (-x) =
      -sphereAffineHomeomorph (0 : E) r hr x := by
    apply Subtype.ext
    simp [sphereAffineHomeomorph_apply]
  simp only [hanti, ballSecantFamily_one_neg, norm_neg, smul_neg]

noncomputable def normalizedBallSecantHomotopy :
    (normalizedBoundaryMap hr
      (f - ContinuousMap.const (closedBall (0 : E) r) (f ⟨0, mem_closedBall_self hr.le⟩))
      (ballMap_sub_center_ne_zero hr f hf)).Homotopy (normalizedBallSecantMap hr f hf) where
  toContinuousMap := normalizedBallSecantFamily hr f hf
  map_zero_left x := by
    apply Subtype.ext
    change (normalizedBallSecantFamily hr f hf (0, x) : F) = _
    rw [normalizedBallSecantFamily_apply, normalizedBoundaryMap_apply,
      ballSecantFamily_zero f hr.le]
    rfl
  map_one_left _ := rfl

end Maps

variable {d : ℕ} {r : ℝ} (hr : 0 < r)
  (f : C(closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) r,
    EuclideanSpace ℝ (Fin (d + 1)))) (hf : Function.Injective f)

theorem euclideanSphereDegree_normalizedBoundaryMap_sub_center :
    euclideanSphereDegree (normalizedBoundaryMap hr
      (f - ContinuousMap.const (closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) r)
        (f ⟨0, mem_closedBall_self hr.le⟩)) (ballMap_sub_center_ne_zero hr f hf)) =
      euclideanSphereDegree (normalizedBallSecantMap hr f hf) :=
  euclideanSphereDegree_eq_of_homotopy (normalizedBallSecantHomotopy hr f hf)

theorem euclideanBallDegree_sub_center_eq_sphereDegree :
    euclideanBallDegree hr
      (f - ContinuousMap.const (closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) r)
        (f ⟨0, mem_closedBall_self hr.le⟩)) (ballMap_sub_center_ne_zero hr f hf) =
      euclideanSphereDegree (normalizedBallSecantMap hr f hf) :=
  (euclideanBallDegree_eq_sphereDegree hr _ _).trans
    (euclideanSphereDegree_normalizedBoundaryMap_sub_center hr f hf)

end DifferentialGeometry.LocalDegree

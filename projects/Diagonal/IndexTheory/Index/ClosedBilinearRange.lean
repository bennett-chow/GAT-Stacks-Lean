import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Group.Submodule
import Mathlib.Topology.DenseEmbedding

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256
set_option synthInstance.maxHeartbeats 400000
namespace IndexTheory.Index.ClosedBilinearRange
open Set
variable {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private local instance subspaceModule (S : Submodule ℝ Z) : Module ℝ S :=
  Submodule.module' S
private local instance subspaceNormedSpace (S : Submodule ℝ Z) : NormedSpace ℝ S :=
  Submodule.normedSpace S

/-- Closed range membership extends from two independently dense input images.
No continuity or norm assumption on the dense parametrizations is needed. -/
theorem mem_of_dense {A D : Type*} (e : A → X) (f : D → Y)
    (he : DenseRange e) (hf : DenseRange f)
    (B : X →L[ℝ] (Y →L[ℝ] Z)) (S : Submodule ℝ Z)
    (hS : IsClosed (S : Set Z)) (h : ∀ a d, B (e a) (f d) ∈ S)
    (x : X) (y : Y) : B x y ∈ S := by
  have hfirst (a : A) : B (e a) y ∈ S :=
    hf.induction_on y (hS.preimage (B (e a)).continuous) (h a)
  exact he.induction_on x
    (hS.preimage ((ContinuousLinearMap.apply ℝ Z y).continuous.comp B.continuous)) hfirst

/-- The original bounded bilinear map, with codomain restricted to its actual
real submodule and the unchanged inherited norm. Closedness is not needed here. -/
def restrict (B : X →L[ℝ] (Y →L[ℝ] Z)) (S : Submodule ℝ Z)
    (h : ∀ x y, B x y ∈ S) : X →L[ℝ] (Y →L[ℝ] S) :=
  let L : X →ₗ[ℝ] (Y →L[ℝ] S) :=
    { toFun := fun x => (B x).codRestrict S (h x)
      map_add' := by
        intro x z
        apply ContinuousLinearMap.ext
        intro y
        apply Subtype.ext
        exact congrArg (fun T : Y →L[ℝ] Z => T y) (B.map_add x z)
      map_smul' := by
        intro r x
        apply ContinuousLinearMap.ext
        intro y
        apply Subtype.ext
        exact congrArg (fun T : Y →L[ℝ] Z => T y) (B.map_smul r x) }
  L.mkContinuous ‖B‖ (fun x => by
    have hinner : ‖L x‖ ≤ ‖B x‖ := by
      apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro y
      exact (B x).le_opNorm y
    exact hinner.trans (B.le_opNorm x))

theorem restrict_apply (B : X →L[ℝ] (Y →L[ℝ] Z)) (S : Submodule ℝ Z)
    (h : ∀ x y, B x y ∈ S) (x : X) (y : Y) :
    (restrict B S h x y : Z) = B x y := rfl

theorem norm_restrict_le (B : X →L[ℝ] (Y →L[ℝ] Z)) (S : Submodule ℝ Z)
    (h : ∀ x y, B x y ∈ S) : ‖restrict B S h‖ ≤ ‖B‖ := by
  refine ContinuousLinearMap.opNorm_le_bound (restrict B S h) (norm_nonneg B) ?_
  intro x
  refine ContinuousLinearMap.opNorm_le_bound (restrict B S h x)
    (mul_nonneg (norm_nonneg B) (norm_nonneg x)) ?_
  intro y
  exact ((B x).le_opNorm y).trans
    (mul_le_mul_of_nonneg_right (B.le_opNorm x) (norm_nonneg y))

/-- The faithful inclusion determines the restricted bilinear map uniquely. -/
theorem restrict_unique (B : X →L[ℝ] (Y →L[ℝ] Z)) (S : Submodule ℝ Z)
    (h : ∀ x y, B x y ∈ S) (T : X →L[ℝ] (Y →L[ℝ] S))
    (hT : ∀ x y, (T x y : Z) = B x y) : T = restrict B S h := by
  apply ContinuousLinearMap.ext
  intro x
  apply ContinuousLinearMap.ext
  intro y
  exact Subtype.ext (hT x y)

end IndexTheory.Index.ClosedBilinearRange

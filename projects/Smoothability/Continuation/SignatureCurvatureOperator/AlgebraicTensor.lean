import Continuation.SignatureCurvatureOperator.AlgebraicForm
import Continuation.SignatureOriginalCurvature.CurvatureSlots

/-! Original curvature operator: AlgebraicTensor declarations and proofs. -/

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open Bundle DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M]

omit [FiniteDimensional Real E] in
private theorem tensor04StandardAt_add_left {x : M}
    (A : Tensor04At (I := I) (M := M) x)
    (x₁ x₂ y z w : TangentSpace I x) :
    tensor04StandardAt (I := I) (M := M) A (x₁ + x₂) y z w =
      tensor04StandardAt (I := I) (M := M) A x₁ y z w +
        tensor04StandardAt (I := I) (M := M) A x₂ y z w := by
  have h := A.map_update_add (vec4 (I := I) 0 y z w) (0 : Fin 4) x₁ x₂
  have hupdate (v : TangentSpace I x) :
      Function.update (vec4 (I := I) 0 y z w) (0 : Fin 4) v =
        vec4 (I := I) v y z w := by
    funext i
    fin_cases i <;> simp [vec4]
  rw [hupdate (x₁ + x₂), hupdate x₁, hupdate x₂] at h
  exact h

omit [FiniteDimensional Real E] in
private theorem tensor04StandardAt_smul_left {x : M}
    (A : Tensor04At (I := I) (M := M) x)
    (a : Real) (v y z w : TangentSpace I x) :
    tensor04StandardAt (I := I) (M := M) A (a • v) y z w =
      a * tensor04StandardAt (I := I) (M := M) A v y z w := by
  have h := A.map_update_smul (vec4 (I := I) 0 y z w) (0 : Fin 4) a v
  have hupdate (u : TangentSpace I x) :
      Function.update (vec4 (I := I) 0 y z w) (0 : Fin 4) u =
        vec4 (I := I) u y z w := by
    funext i
    fin_cases i <;> simp [vec4]
  rw [hupdate (a • v), hupdate v] at h
  change A (vec4 (I := I) (a • v) y z w) =
    a * A (vec4 (I := I) v y z w)
  exact h

noncomputable def algebraicCurvatureTensorSubmodule (x : M) :
    Submodule Real (Tensor04At (I := I) (M := M) x) where
  carrier := {A | IsAlgCurvForm (tensor04StandardAt (I := I) (M := M) A)}
  zero_mem' := by
    change IsAlgCurvForm (fun _ _ _ _ : TangentSpace I x => 0)
    exact IsAlgCurvForm.zero
  add_mem' := by
    intro A B hA hB
    change IsAlgCurvForm (fun x y z w =>
      tensor04StandardAt A x y z w + tensor04StandardAt B x y z w)
    exact hA.add hB
  smul_mem' := by
    intro c A hA
    change IsAlgCurvForm (fun x y z w => c * tensor04StandardAt A x y z w)
    exact hA.smul c

omit [FiniteDimensional Real E] in
@[simp]
theorem mem_algebraicCurvatureTensorSubmodule {x : M}
    {A : Tensor04At (I := I) (M := M) x} :
    A ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x ↔
      IsAlgCurvForm (tensor04StandardAt (I := I) (M := M) A) :=
  Iff.rfl

omit [FiniteDimensional Real E] in
theorem mem_algebraicCurvatureTensorSubmodule_iff_symmetries {x : M}
    {A : Tensor04At (I := I) (M := M) x} :
    A ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x ↔
      (∀ X Y Z W : TangentSpace I x,
        tensor04StandardAt (I := I) (M := M) A X Y Z W =
          -tensor04StandardAt (I := I) (M := M) A Y X Z W) ∧
      (∀ X Y Z W : TangentSpace I x,
        tensor04StandardAt (I := I) (M := M) A X Y Z W =
          -tensor04StandardAt (I := I) (M := M) A X Y W Z) ∧
      (∀ X Y Z W : TangentSpace I x,
        tensor04StandardAt (I := I) (M := M) A X Y Z W +
          tensor04StandardAt (I := I) (M := M) A Y Z X W +
          tensor04StandardAt (I := I) (M := M) A Z X Y W = 0) := by
  constructor
  · intro hA
    have hForm := mem_algebraicCurvatureTensorSubmodule.mp hA
    exact ⟨hForm.anti_first, hForm.anti_last, hForm.bianchi⟩
  · rintro ⟨hFirst, hLast, hBianchi⟩
    apply mem_algebraicCurvatureTensorSubmodule.mpr
    exact
      { add_left := tensor04StandardAt_add_left (I := I) (M := M) A
        smul_left := tensor04StandardAt_smul_left (I := I) (M := M) A
        anti_first := hFirst
        anti_last := hLast
        bianchi := hBianchi }

omit [FiniteDimensional Real E] in
theorem tensor04StandardAt_compContinuousLinearMap
    {x : M} (A : Tensor04At (I := I) (M := M) x)
    (L : TangentSpace I x →L[Real] TangentSpace I x)
    (X Y Z W : TangentSpace I x) :
    tensor04StandardAt (I := I) (M := M)
        (A.compContinuousLinearMap (fun _ : Fin 4 => L)) X Y Z W =
      tensor04StandardAt (I := I) (M := M) A (L X) (L Y) (L Z) (L W) := by
  change (A : ContinuousMultilinearMap Real (fun _ : Fin 4 => TangentSpace I x) Real)
      (fun i : Fin 4 => L (vec4 X Y Z W i)) =
    (A : ContinuousMultilinearMap Real (fun _ : Fin 4 => TangentSpace I x) Real)
      (vec4 (L X) (L Y) (L Z) (L W))
  congr 1
  funext i
  fin_cases i <;> simp [vec4]

omit [FiniteDimensional Real E] in
theorem compContinuousLinearMap_mem_algebraicCurvatureTensorSubmodule
    {x : M} (L : TangentSpace I x →L[Real] TangentSpace I x)
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    (A : Tensor04At (I := I) (M := M) x).compContinuousLinearMap
        (fun _ : Fin 4 => L) ∈
      algebraicCurvatureTensorSubmodule (I := I) (M := M) x := by
  have hA : IsAlgCurvForm
      (tensor04StandardAt (I := I) (M := M)
        (A : Tensor04At (I := I) (M := M) x)) :=
    mem_algebraicCurvatureTensorSubmodule.mp A.2
  change IsAlgCurvForm (fun X Y Z W =>
    tensor04StandardAt (I := I) (M := M)
      ((A : Tensor04At (I := I) (M := M) x).compContinuousLinearMap
        (fun _ : Fin 4 => L)) X Y Z W)
  simp_rw [tensor04StandardAt_compContinuousLinearMap]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X₁ X₂ Y Z W
    rw [map_add]
    exact hA.add_left _ _ _ _ _
  · intro a X Y Z W
    rw [map_smul]
    exact hA.smul_left _ _ _ _ _
  · exact fun X Y Z W => hA.anti_first _ _ _ _
  · exact fun X Y Z W => hA.anti_last _ _ _ _
  · exact fun X Y Z W => hA.bianchi _ _ _ _

omit [FiniteDimensional Real E] in
theorem tensor04StandardAt_pair_swap_of_mem_algebraicCurvatureTensorSubmodule
    {x : M} {A : Tensor04At (I := I) (M := M) x}
    (hA : A ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (X Y Z W : TangentSpace I x) :
    tensor04StandardAt (I := I) (M := M) A X Y Z W =
      tensor04StandardAt (I := I) (M := M) A Z W X Y :=
  (mem_algebraicCurvatureTensorSubmodule.mp hA).pair_swap X Y Z W

end DifferentialGeometry.Geometry.Curvature

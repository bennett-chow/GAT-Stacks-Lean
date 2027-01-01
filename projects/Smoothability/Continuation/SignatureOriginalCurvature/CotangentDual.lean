import Continuation.SignatureTensorFibers.All

/-! Original cotangent-to-dual conversions on the original tensor fiber. -/

namespace DifferentialGeometry
namespace Tensor0SBundle

noncomputable section


open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance (y : M) : NormedAddCommGroup (TangentSpace I y) :=
  tangentSpaceNormedAddCommGroup y

private local instance (y : M) : NormedSpace ℝ (TangentSpace I y) :=
  tangentSpaceNormedSpace y

def cotangentToCLM {x : M} (α : Tensor0SSpace 1 I x) :
    TangentSpace I x →L[Real] Real where
  toFun X := α (fun _ => X)
  map_add' X Y := by
    have h := α.toMultilinearMap.map_update_add (fun _ => 0) 0 X Y
    change α.toMultilinearMap (fun _ => X + Y) =
      α.toMultilinearMap (fun _ => X) + α.toMultilinearMap (fun _ => Y)
    rw [show (fun _ : Fin 1 => X + Y) = Function.update (fun _ => 0) 0 (X + Y) by
      funext i; fin_cases i; simp]
    rw [show (fun _ : Fin 1 => X) = Function.update (fun _ => 0) 0 X by
      funext i; fin_cases i; simp]
    rw [show (fun _ : Fin 1 => Y) = Function.update (fun _ => 0) 0 Y by
      funext i; fin_cases i; simp]
    exact h
  map_smul' c X := by
    have h := α.toMultilinearMap.map_update_smul (fun _ => 0) 0 c X
    change α.toMultilinearMap (fun _ => c • X) = c • α.toMultilinearMap (fun _ => X)
    rw [show (fun _ : Fin 1 => c • X) = Function.update (fun _ => 0) 0 (c • X) by
      funext i; fin_cases i; simp]
    rw [show (fun _ : Fin 1 => X) = Function.update (fun _ => 0) 0 X by
      funext i; fin_cases i; simp]
    exact h
  cont := α.cont.comp (continuous_pi fun _ => continuous_id)

def cotangentToDual {x : M} (α : Tensor0SSpace 1 I x) :
    Module.Dual Real (TangentSpace I x) :=
  (cotangentToCLM (I := I) α).toLinearMap

omit [FiniteDimensional ℝ E] in
@[simp] theorem cotangentToDual_apply {x : M}
    (α : Tensor0SSpace 1 I x) (X : TangentSpace I x) :
    cotangentToDual (I := I) α X = α (fun _ : Fin 1 => X) := by
  rfl

def cotangentToDualLinear {x : M} :
    Tensor0SSpace 1 I x →ₗ[Real] Module.Dual Real (TangentSpace I x) where
  toFun := cotangentToDual (I := I)
  map_add' α β := by
    ext X
    rfl
  map_smul' c α := by
    ext X
    rfl

omit [FiniteDimensional ℝ E] in
@[simp] theorem cotangentToDualLinear_apply {x : M}
    (α : Tensor0SSpace 1 I x) :
    cotangentToDualLinear (I := I) α = cotangentToDual (I := I) α := by
  rfl

omit [FiniteDimensional ℝ E] in
theorem cotangentToDualLinear_injective {x : M} :
    Function.Injective (cotangentToDualLinear (I := I) (x := x)) := by
  intro α β h
  ext v
  have hv :
      (fun _ : Fin 1 => v 0) = v := by
    funext i
    fin_cases i
    rfl
  have h0 := congrArg (fun L : Module.Dual Real (TangentSpace I x) => L (v 0)) h
  simpa [cotangentToDualLinear, cotangentToDual_apply, hv] using h0

private noncomputable def tangentDualToCLM {x : M}
    (α : Module.Dual Real (TangentSpace I x)) : TangentSpace I x →L[Real] Real :=
  LinearMap.toContinuousLinearMap α

def dualToCotangent {x : M} (α : Module.Dual Real (TangentSpace I x)) :
    Tensor0SSpace 1 I x :=
  Tensor0SSpace.ofModel (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
    ((continuousMultilinearCurryFin1 Real (TangentSpace I x) Real).symm
      (tangentDualToCLM (I := I) α))

@[simp] theorem dualToCotangent_apply {x : M}
    (α : Module.Dual Real (TangentSpace I x)) (X : TangentSpace I x) :
    dualToCotangent (I := I) α (fun _ : Fin 1 => X) = α X := by
  change
    ((continuousMultilinearCurryFin1 Real (TangentSpace I x) Real).symm
        (tangentDualToCLM (I := I) α)) (fun _ : Fin 1 => X) = α X
  unfold tangentDualToCLM
  rfl

@[simp] theorem cotangentToDual_dualToCotangent {x : M}
    (α : Module.Dual Real (TangentSpace I x)) :
    cotangentToDual (I := I) (dualToCotangent (I := I) α) = α := by
  ext X
  simp

theorem dualToCotangent_cotangentToDual {x : M} (α : Tensor0SSpace 1 I x) :
    dualToCotangent (I := I) (cotangentToDual (I := I) α) = α := by
  apply cotangentToDualLinear_injective
  change cotangentToDual (dualToCotangent (cotangentToDual α)) = cotangentToDual α
  exact cotangentToDual_dualToCotangent _

end
end Tensor0SBundle
end DifferentialGeometry

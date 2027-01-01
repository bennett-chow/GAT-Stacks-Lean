/-
Authors: Jack McCarthy
-/
import Continuation.SignatureTensorFibers.BundleDefs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Dimension of scalar-valued continuous multilinear maps in every degree. -/

namespace DifferentialGeometry.Tensor.Multilinear


noncomputable section

open _root_.Bundle Set

open scoped Manifold Topology Bundle ContDiff BigOperators

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]

local notation "MLF" s => ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜

noncomputable instance multilinearMap_finiteDimensional (s : ℕ) :
    FiniteDimensional 𝕜 (MultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜) := by
  have : Module.Finite 𝕜 F := inferInstance
  have : Module.Free 𝕜 F := inferInstance
  have : Module.Finite 𝕜 𝕜 := inferInstance
  have : Module.Free 𝕜 𝕜 := inferInstance
  infer_instance

noncomputable instance continuousMultilinearMap_finiteDimensional (s : ℕ) :
    FiniteDimensional 𝕜 (MLF s) := by
  have : FiniteDimensional 𝕜 (MultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜) :=
    multilinearMap_finiteDimensional s
  exact FiniteDimensional.of_injective
    ContinuousMultilinearMap.toMultilinearMapLinear
    ContinuousMultilinearMap.toMultilinearMap_injective

theorem finrank_continuousMultilinearMap (s : ℕ) :
    Module.finrank 𝕜 (MLF s) = (Module.finrank 𝕜 F) ^ s := by
  induction s with
  | zero =>
    have e := continuousMultilinearCurryFin0 𝕜 F 𝕜
    rw [e.toLinearEquiv.finrank_eq]
    simp [pow_zero, Module.finrank_self]
  | succ s ih =>
    have e := continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin (s + 1) => F) 𝕜
    rw [e.toLinearEquiv.finrank_eq]
    have : FiniteDimensional 𝕜 (MLF s) := continuousMultilinearMap_finiteDimensional s
    have : Module.Free 𝕜 F := inferInstance
    have : Module.Free 𝕜 (MLF s) := inferInstance
    have e2 : (F →L[𝕜] MLF s) ≃ₗ[𝕜] (F →ₗ[𝕜] MLF s) := LinearMap.toContinuousLinearMap.symm
    rw [e2.finrank_eq, Module.finrank_linearMap 𝕜 𝕜, ih]
    ring

end

end DifferentialGeometry.Tensor.Multilinear

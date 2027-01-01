/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Bundle.Hom.Trace

/-! Relative smoothness of the intrinsic trace of a bundle endomorphism.
The parameter space can differ from the base, and the domain need not be open. -/

noncomputable section
open Bundle Filter Set
open scoped Manifold ContDiff Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace 𝕜 EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners 𝕜 EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)]
  {n : ℕ∞ω} {b : P → M} {A : ∀ p : P, V (b p) →L[𝕜] V (b p)} {p : P} {s : Set P}

/-- The intrinsic trace preserves relative smoothness, including closed
parameter domains and one-sided endpoints. -/
theorem ContMDiffWithinAt.trace_bundle
    (hA : ContMDiffWithinAt IP (I.prod 𝓘(𝕜, F →L[𝕜] F)) n
      (fun q => (⟨b q, A q⟩ : TotalSpace (F →L[𝕜] F)
        (fun y : M => V y →L[𝕜] V y))) s p) :
    ContMDiffWithinAt IP 𝓘(𝕜) n
      (fun q => LinearMap.trace 𝕜 (V (b q)) (A q).toLinearMap) s p := by
  have hcoord := (contMDiffWithinAt_hom_bundle
    (f := fun q => (⟨b q, A q⟩ : TotalSpace (F →L[𝕜] F)
      (fun y : M => V y →L[𝕜] V y)))).mp hA
  let tr : (F →L[𝕜] F) →L[𝕜] 𝕜 :=
    LinearMap.toContinuousLinearMap
      ((LinearMap.trace 𝕜 F).comp
        (LinearMap.toContinuousLinearMap :
          (F →ₗ[𝕜] F) ≃ₗ[𝕜] F →L[𝕜] F).symm.toLinearMap)
  have hsmooth : ContMDiffWithinAt IP 𝓘(𝕜) n
      (fun q => tr (ContinuousLinearMap.inCoordinates
        F V F V (b p) (b q) (b p) (b q) (A q))) s p :=
    tr.contMDiff.contMDiffAt.comp_contMDiffWithinAt p hcoord.2
  let e := trivializationAt F V (b p)
  have hxbase : b p ∈ e.baseSet := mem_baseSet_trivializationAt F V (b p)
  have heq (q : P) (hq : b q ∈ e.baseSet) :
      LinearMap.trace 𝕜 (V (b q)) (A q).toLinearMap =
        tr (ContinuousLinearMap.inCoordinates F V F V (b p) (b q) (b p) (b q) (A q)) := by
    change LinearMap.trace 𝕜 (V (b q)) (A q).toLinearMap =
      LinearMap.trace 𝕜 F
        (ContinuousLinearMap.inCoordinates F V F V (b p) (b q) (b p) (b q) (A q)).toLinearMap
    rw [ContinuousLinearMap.inCoordinates_eq hq hq]
    exact (LinearMap.trace_conj' (A q).toLinearMap
      (e.continuousLinearEquivAt 𝕜 (b q) hq).toLinearEquiv).symm
  apply hsmooth.congr_of_eventuallyEq
  · filter_upwards [hcoord.1.continuousWithinAt
      (e.open_baseSet.mem_nhds hxbase)] with q hq
    exact heq q hq
  · exact heq p hxbase

/-- Setwise relative smoothness of the intrinsic bundle trace. -/
theorem ContMDiffOn.trace_bundle
    (hA : ContMDiffOn IP (I.prod 𝓘(𝕜, F →L[𝕜] F)) n
      (fun q => (⟨b q, A q⟩ : TotalSpace (F →L[𝕜] F)
        (fun y : M => V y →L[𝕜] V y))) s) :
    ContMDiffOn IP 𝓘(𝕜) n
      (fun q => LinearMap.trace 𝕜 (V (b q)) (A q).toLinearMap) s :=
  fun p hp => (hA p hp).trace_bundle

module

public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Analysis.Normed.Module.Alternating.Basic
public import Mathlib.LinearAlgebra.Determinant
public import TauCeti.Topology.Algebra.Module.FiniteDimension

/-! Regularity of scalar top forms is detected by evaluation on any fixed basis. -/
public section
noncomputable section
open Filter Set
open scoped Manifold ContDiff Topology

namespace ContinuousAlternatingMap
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {ι : Type*} [Fintype ι]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners 𝕜 EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {n : WithTop ℕ∞} {f : M → E [⋀^ι]→L[𝕜] 𝕜} {s : Set M} {x : M}

/-- A scalar top-form family has relative regularity exactly when its coefficient on
one basis does. The basis supplies the dimension, including the empty-basis case. -/
theorem contMDiffWithinAt_iff_apply_basis (b : Module.Basis ι 𝕜 E) :
    ContMDiffWithinAt IM 𝓘(𝕜, E [⋀^ι]→L[𝕜] 𝕜) n f s x ↔
      ContMDiffWithinAt IM 𝓘(𝕜) n (fun y => f y b) s x := by
  classical
  constructor
  · intro h
    exact (ContinuousAlternatingMap.apply 𝕜 E 𝕜 b).contDiff.comp_contMDiffWithinAt h
  · intro h
    let _ : FiniteDimensional 𝕜 E := b.finiteDimensional_of_finite
    let d : E [⋀^ι]→L[𝕜] 𝕜 :=
      { b.det with cont := b.det.toMultilinearMap.continuous_of_finiteDimensional }
    have he (y : M) : f y = f y b • d := by
      apply ContinuousAlternatingMap.toAlternatingMap_injective
      exact (f y).toAlternatingMap.eq_smul_basis_det b
    let L : 𝕜 →L[𝕜] (E [⋀^ι]→L[𝕜] 𝕜) :=
      (ContinuousLinearMap.id 𝕜 𝕜).smulRight d
    exact (L.contDiff.comp_contMDiffWithinAt h).congr_of_eventuallyEq
      (Filter.Eventually.of_forall he) (he x)

/-- The pointwise version of top-form coefficient regularity. -/
theorem contMDiffAt_iff_apply_basis (b : Module.Basis ι 𝕜 E) :
    ContMDiffAt IM 𝓘(𝕜, E [⋀^ι]→L[𝕜] 𝕜) n f x ↔
      ContMDiffAt IM 𝓘(𝕜) n (fun y => f y b) x :=
  contMDiffWithinAt_iff_apply_basis (s := univ) b

/-- The version on arbitrary sets of top-form coefficient regularity. -/
theorem contMDiffOn_iff_apply_basis (b : Module.Basis ι 𝕜 E) :
    ContMDiffOn IM 𝓘(𝕜, E [⋀^ι]→L[𝕜] 𝕜) n f s ↔
      ContMDiffOn IM 𝓘(𝕜) n (fun y => f y b) s := by
  simp only [ContMDiffOn, contMDiffWithinAt_iff_apply_basis b]

/-- The global version of top-form coefficient regularity. -/
theorem contMDiff_iff_apply_basis (b : Module.Basis ι 𝕜 E) :
    ContMDiff IM 𝓘(𝕜, E [⋀^ι]→L[𝕜] 𝕜) n f ↔
      ContMDiff IM 𝓘(𝕜) n (fun y => f y b) := by
  simp only [ContMDiff, contMDiffAt_iff_apply_basis b]

end ContinuousAlternatingMap

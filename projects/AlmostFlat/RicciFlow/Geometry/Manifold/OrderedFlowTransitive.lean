/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.OrderedFlowCoordinates
import RicciFlow.Analysis.ODE.OrderedFlowHomeomorph
import RicciFlow.Topology.GroupAction.OpenOrbits
import Mathlib.Topology.Algebra.ConstMulAction

/-! # Transitivity of actual complete-coframe flow transformations -/

noncomputable section
open Set Manifold DifferentialGeometry.Analysis.ODE DifferentialGeometry.Topology.Manifold
open scoped Topology ContDiff Manifold
namespace LocalCoframe
variable {Q E F H M ι κ : Type*}
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [CompleteSpace F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [PreconnectedSpace M] [Fintype κ]
  (f : ι → PartialDiffeomorph I 𝓘(ℝ, Q) M Q ∞)
  (hcover : ∀ y : M, ∃ i, y ∈ (f i).source)
  (theta : Q → Q →L[ℝ] E) (htheta : ContDiff ℝ ∞ theta)
  (omega : ∀ y : M, TangentSpace I y ≃L[ℝ] E)
  (hinverse : ∀ i, ∀ y ∈ (f i).target, (theta y).IsInvertible)
  (hf : ∀ i, ∀ y ∈ (f i).source,
    (theta (f i y)).comp (mfderiv I 𝓘(ℝ, Q) (f i) y) =
      (omega y).toContinuousLinearMap)
  (B : E →L[ℝ] E →L[ℝ] E)
  (hMC : ∀ i, ∀ y ∈ (f i).target, ∀ a b : Q,
    fderiv ℝ theta y a b - fderiv ℝ theta y b a + B (theta y a) (theta y b) = 0)
  (b : Module.Basis κ ℝ E)
  (hcomplete : ∀ i, ∀ y : M, ∃ γ : ℝ → M, γ 0 = y ∧
    IsMIntegralCurve γ (fun z => (omega z).symm (b i)))

include hcover htheta hinverse hf hMC

/-- On a connected base, actual complete ordered inverse-coframe flows
act transitively. Their computed local coordinate charts make every orbit
open; no global group topology or covering is assumed. -/
theorem isPretransitive_orderedFlowSubgroup :
    let V : κ → ∀ y : M, TangentSpace I y := fun i y => (omega y).symm (b i)
    let hV := fun i => contMDiff_inverse_coframe_of_charts
      f hcover theta htheta omega hinverse hf (b i)
    MulAction.IsPretransitive (orderedFlowSubgroup V hV hcomplete Finset.univ.toList) M := by
  classical
  let V : κ → ∀ y : M, TangentSpace I y := fun i y => (omega y).symm (b i)
  let hV := fun i => contMDiff_inverse_coframe_of_charts
    f hcover theta htheta omega hinverse hf (b i)
  let l : List κ := Finset.univ.toList
  let G := orderedFlowSubgroup V hV hcomplete l
  apply MulAction.isPretransitive_of_orbit_mem_nhds
  intro p
  obtain ⟨e, hzero, he⟩ := isLocalDiffeomorphAt_orderedFlow_basis_zero f hcover theta
    htheta omega hinverse hf B hMC b hcomplete p
  have hezero : e 0 = p := by
    rw [← he hzero]
    exact orderedFlow_zero V hcomplete l p
  have hp : p ∈ e.target := hezero ▸ e.toPartialEquiv.map_source hzero
  apply Filter.mem_of_superset (e.open_target.mem_nhds hp)
  intro q hq
  let t := e.symm q
  refine ⟨(⟨orderedFlowHomeomorph V hV hcomplete l t,
    orderedFlowHomeomorph_mem_orderedFlowSubgroup V hV hcomplete l t⟩ : G), ?_⟩
  change (orderedFlowHomeomorph V hV hcomplete l t) p = q
  rw [orderedFlowHomeomorph_apply]
  exact (he (e.toPartialEquiv.map_target hq)).trans (e.toPartialEquiv.right_inv hq)

end LocalCoframe

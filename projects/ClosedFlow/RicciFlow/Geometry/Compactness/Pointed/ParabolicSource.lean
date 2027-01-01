/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.Defs
import DifferentialGeometry.Geometry.Flow.RicciFlow.Scaling.Parabolic
import RicciFlow.Geometry.Flow.RicciFlow.ParabolicScaling
import RicciFlow.Analysis.Calculus.PositiveAffineTime

/-!
# Parabolic scaling of the original pointed source

The existing pointed-flow data are rescaled on the exact inverse-affine
image of their original carrier and regular set. The source manifold is
unchanged and the pole is explicitly chosen. No common past restriction
or replacement flow is introduced.
-/

set_option autoImplicit false
noncomputable section

open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow

/-- Positive parabolic scaling preserves order-connectedness of the
original time carrier, with all included and excluded faces unchanged. -/
theorem parabolicInterval_ordConnected {D : RealTimeInterval}
    (hD : OrdConnected D.carrier) (τ c : ℝ) (hc : 0 < c) (hτ : τ ∈ D.carrier) :
    OrdConnected (parabolicInterval D τ c hτ).carrier :=
  hD.preimage_mono (RicciFlow.Analysis.Calculus.parabolicTime c hc τ).symm.monotone

/-- Every interior point of the rescaled original carrier is regular
when that is true of the original domain. No endpoint is added. -/
theorem parabolicInterval_interior_subset_regular {D : RealTimeInterval}
    (hreg : interior D.carrier ⊆ D.regular)
    (τ c : ℝ) (hc : 0 < c) (hτ : τ ∈ D.carrier) :
    interior (parabolicInterval D τ c hτ).carrier ⊆
      (parabolicInterval D τ c hτ).regular := by
  let e : ℝ ≃ₜ ℝ := {
    toEquiv := (RicciFlow.Analysis.Calculus.parabolicTime c hc τ).symm.toEquiv
    continuous_toFun := (RicciFlow.Analysis.Calculus.parabolicTime_symm_contDiff c hc τ).continuous
    continuous_invFun := (RicciFlow.Analysis.Calculus.parabolicTime_contDiff c hc τ).continuous }
  change interior (e ⁻¹' D.carrier) ⊆ e ⁻¹' D.regular
  rw [← e.preimage_interior]
  exact preimage_mono hreg

/-- A closed rescaled time window is admitted when the whole physical
window between its inverse-affine endpoints lies in the original carrier.
This assertion does not extend the flow at either endpoint. -/
theorem parabolicInterval_Icc_subset_carrier {D : RealTimeInterval}
    (τ c : ℝ) (hc : 0 < c) (hτ : τ ∈ D.carrier) {s t : ℝ}
    (hsub : Icc (τ + s / c) (τ + t / c) ⊆ D.carrier) :
    Icc s t ⊆ (parabolicInterval D τ c hτ).carrier := by
  intro u hu
  apply hsub
  exact ⟨add_le_add le_rfl (div_le_div_of_nonneg_right hu.1 hc.le),
    add_le_add le_rfl (div_le_div_of_nonneg_right hu.2 hc.le)⟩

end DifferentialGeometry.PDE.RicciFlow

universe u uE uH

namespace DifferentialGeometry.CheegerGromovCompactness.PointedFlowData

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {D : RealTimeInterval}

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle

/-- Scale and recenter an actual pointed source on its entire original
domain. The manifold is identical and the solution is exactly the pinned
`parabolicSolution`, with the supplied new spatial pole. -/
def parabolicAt (F : PointedFlowData.{u, uE, uH} I D) (p : F.M)
    (τ c : ℝ) (hc : 0 < c) (hτ : τ ∈ D.carrier) :
    PointedFlowData.{u, uE, uH} I (parabolicInterval D τ c hτ) where
  M := F.M
  topology := F.topology
  charted := F.charted
  smooth := F.smooth
  sigmaCompact := F.sigmaCompact
  t2 := F.t2
  t2TangentBundle := F.t2TangentBundle
  basepoint := p
  S := parabolicSolution F.S τ c hc hτ
  isSolution := parabolicSolution_isSolutionOn F.S F.isSolution τ c hc hτ

/-- The rescaled original source retains exactly the specified pole. -/
@[simp] theorem parabolicAt_basepoint (F : PointedFlowData.{u, uE, uH} I D)
    (p : F.M) (τ c : ℝ) (hc : 0 < c) (hτ : τ ∈ D.carrier) :
    (F.parabolicAt p τ c hc hτ).basepoint = p := rfl

/-- The metric is the original metric at the inverse-affine time, scaled
by exactly the supplied positive factor. -/
@[simp] theorem parabolicAt_metric (F : PointedFlowData.{u, uE, uH} I D)
    (p : F.M) (τ c : ℝ) (hc : 0 < c) (hτ : τ ∈ D.carrier) (t : ℝ) :
    (F.parabolicAt p τ c hc hτ).S.base.metric t =
      scaleMetric c hc (F.S.base.metric (τ + t / c)) := rfl

/-- Original endpoint-smooth Ricci regularity scales to the same exact
pointed source; it is not inferred from a weaker solution predicate. -/
theorem parabolicAt_isRicciFlowOn [I.Boundaryless]
    (F : PointedFlowData.{u, uE, uH} I D) (p : F.M)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn F.S.base.metric D.carrier)
    (τ c : ℝ) (hc : 0 < c) (hτ : τ ∈ D.carrier) :
    RicciFlow.Geometry.Flow.IsRicciFlowOn (F.parabolicAt p τ c hc hτ).S.base.metric
      (parabolicInterval D τ c hτ).carrier :=
  hflow.parabolic c hc τ

end DifferentialGeometry.CheegerGromovCompactness.PointedFlowData

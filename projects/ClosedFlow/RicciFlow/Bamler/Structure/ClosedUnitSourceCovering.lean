/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostStaticLocalPullback
import RicciFlow.Bamler.Structure.StrongSplittingLocalPullback
import RicciFlow.Bamler.Structure.SplitStaticCounterexamples
import RicciFlow.Analysis.Heat.Evolving.CompactKernel
import RicciFlow.Bamler.Entropy.CoveringNashLocalIsometry
import RicciFlow.Bamler.Regularity.CurvatureRadiusCovering
import RicciFlow.Geometry.Flow.RicciFlow.HeatKernel

/-! # Actual closed source rows under compact Riemannian covers

The target manifold may lie in a different universe. Its Ricci solution is the
canonical pullback on the full original carrier; its kernel is constructed on
the genuine regular slab. Kernel probabilities, entropy comparison, all split
and literal static tests, and original curvature-radius transport are derived.
-/
set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal
universe u v uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {N : Type v} [topN : TopologicalSpace N] [chartN : ChartedSpace E N]
  [smoothN : IsManifold 𝓘(ℝ, E) ∞ N] [t2N : T2Space N]
  [compactN : CompactSpace N] [connectedN : ConnectedSpace N]

/-- Construct the actual pullback source and kernel, with source and target
universes independent. No lifted kernel is supplied as a hypothesis. -/
def ClosedUnitRicciSource.coverOnRegularSlab (X : ClosedUnitRicciSource.{u} E)
    (π : N → X.data.M) (hp : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π) (q : N)
    (hab : X.kernelStart < X.time)
    (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular) : ClosedUnitRicciSource.{v} E := by
  let S := X.data.S.localPullback π hp
  have hS : IsSolutionOn S := X.data.isSolution.localPullback π hp
  have hg := hS.smoothMetric.locallySmoothOn_of_subset_regular hJ
  exact {
    domain := X.domain
    data := {
      M := N
      topology := topN
      charted := chartN
      smooth := smoothN
      sigmaCompact := inferInstance
      t2 := inferInstance
      t2TangentBundle := inferInstance
      basepoint := q
      S := S
      isSolution := hS }
    compact := inferInstance
    connected := inferInstance
    interval := X.interval
    regular := X.regular
    kernel := compactHeatKernel S.base.metric hab hg
    kernelStart := X.kernelStart
    time := X.time
    isKernel := isEvolvingHeatKernel_compactHeatKernel S.base.metric hab hg }

/-- The original radius is transported on the entire original carrier. -/
theorem ClosedUnitRicciSource.coverOnRegularSlab_radius
    (X : ClosedUnitRicciSource.{u} E) (π : N → X.data.M)
    (hp : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π) (hcover : IsCoveringMap π)
    (q : N) (hpole : π q = X.data.basepoint) (hab : X.kernelStart < X.time)
    (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular) :
    (X.coverOnRegularSlab π hp q hab hJ).radius = X.radius := by
  simpa only [ClosedUnitRicciSource.radius, ClosedUnitRicciSource.coverOnRegularSlab,
    hpole] using
    RicciFlow.Bamler.Regularity.curvatureRadius_localPullback X.data.S π hp hcover q X.time

/-- The actual constructed lifted pole preserves the original entropy budget;
there is no identification of base and lifted numerical entropies. -/
theorem ClosedUnitRicciSource.entropy_le_coverOnRegularSlab
    (X : ClosedUnitRicciSource.{u} E) (π : N → X.data.M)
    (hp : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π) (q : N)
    (hpole : π q = X.data.basepoint) (hab : X.kernelStart < X.time)
    (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular)
    (hunit : X.kernelStart ≤ X.time - 1) :
    X.entropy ≤ (X.coverOnRegularSlab π hp q hab hJ).entropy := by
  let Y := X.coverOnRegularSlab π hp q hab hJ
  have hLift : IsEvolvingHeatKernel (X.data.S.localPullback π hp).base.metric
      X.kernelStart X.time Y.kernel := by
    simpa only [Y, ClosedUnitRicciSource.coverOnRegularSlab] using Y.isKernel
  have hh := pointedNashEntropy_le_of_timewise_local_isometry X.isKernel hLift hunit
    (sub_lt_self _ (by norm_num : (0 : ℝ) < 1)) le_rfl hp
    (fun r _ => localPullMetric_inner (X.data.S.base.metric r) π hp) q
  simpa only [ClosedUnitRicciSource.entropy, Y, ClosedUnitRicciSource.coverOnRegularSlab,
    hpole] using hh

/-- A genuine bad row transports to the constructed compact covered source
with the same δ and A, including all static fields and its original radius. -/
def UnitOneSplitStaticCounterexample.coverOnRegularSlab
    {A : ℝ} (C : UnitOneSplitStaticCounterexample.{u} E A)
    (π : N → C.source.data.M) (hp : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π)
    (hcover : IsCoveringMap π) (q : N) (hpole : π q = C.source.data.basepoint)
    (hJ : Icc C.source.kernelStart C.source.time ⊆ C.source.domain.regular) :
    UnitOneSplitStaticCounterexample.{v} E A := by
  let X := C.source
  have hab : X.kernelStart < X.time :=
    C.kernel_start_before_unit.trans_lt (sub_lt_self _ (by norm_num : (0 : ℝ) < 1))
  let Y := X.coverOnRegularSlab π hp q hab hJ
  have hsplitBase : IsStronglySplit X.data.S.base.metric X.kernel X.time C.tolerance 1 (π q) 1 := by
    simpa only [X, ClosedUnitRicciSource.oneSplit, hpole] using C.split
  have hstaticBase : IsAlmostStatic X.data.S X.kernel X.time C.tolerance 1 (π q) := by
    simpa only [X, ClosedUnitRicciSource.almostStatic, hpole] using C.static
  have hLift : IsEvolvingHeatKernel (X.data.S.localPullback π hp).base.metric
      X.kernelStart X.time Y.kernel := by
    simpa only [Y, ClosedUnitRicciSource.coverOnRegularSlab] using Y.isKernel
  have hsplit : Y.oneSplit C.tolerance := by
    change IsStronglySplit (fun t => localPullMetric (X.data.S.base.metric t) π hp)
      Y.kernel X.time C.tolerance 1 q 1
    exact IsStronglySplit.localPullback π hp X.isKernel hLift C.kernel_start_before
        le_rfl ⟨C.positive, C.small⟩ (by norm_num) hsplitBase
  have hstatic : Y.almostStatic C.tolerance := by
    simpa only [Y, ClosedUnitRicciSource.almostStatic, ClosedUnitRicciSource.coverOnRegularSlab]
      using IsAlmostStatic.localPullback π hp hstaticBase X.isKernel hLift
        C.kernel_start_before le_rfl
  have hstart : Y.kernelStart ≤ splittingStart Y.time C.tolerance 1 := by
    simpa only [Y, ClosedUnitRicciSource.coverOnRegularSlab] using C.kernel_start_before
  refine ⟨C.tolerance, C.positive, C.small, Y, hstart,
    C.entropy_lower.trans (X.entropy_le_coverOnRegularSlab π hp q hpole hab hJ
        C.kernel_start_before_unit),
    hsplit, hstatic, ?_⟩
  rw [X.coverOnRegularSlab_radius π hp hcover q hpole hab hJ]
  exact C.bad_radius

end RicciFlow.Bamler.Structure

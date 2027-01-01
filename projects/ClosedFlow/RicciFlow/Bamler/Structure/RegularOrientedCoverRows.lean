/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.ClosedUnitSourceCovering
import RicciFlow.Analysis.Heat.Evolving.KernelDiffeomorphIdentity
import RicciFlow.Analysis.Heat.Evolving.OrientationCoverKernel
import DifferentialGeometry.Topology.Manifold.OrientationCoverOriented
import DifferentialGeometry.Topology.Manifold.ULift

/-! # Internally oriented actual regular counterexample rows

Source and model universes are independent. An orientable source is copied by
an actual diffeomorphism to the common larger universe; a nonorientable source
uses its canonical connected tangent-orientation double cover. The actual
Ricci solution, kernel, tests and entropy budget are constructed, with the
ordinary-volume one- or two-pole density identity on that same source.
-/
set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Manifold
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
attribute [local instance] DifferentialGeometry.VectorBundle.orientationTopology
attribute [local instance] uliftChartedSpace isManifold_ulift
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- An actual internally constructed oriented row, together with its geometric
cover and the density identity for its own constructed kernel. The universe
increase changes no geometric quantity; the double cover can increase entropy. -/
structure OrientedRegularCoveredCounterexample {A : ℝ}
    (C : UnitOneSplitStaticCounterexample.{u} E A) where
  row : UnitOneSplitStaticCounterexample.{max u uE} E A
  tolerance_eq : row.tolerance = C.tolerance
  orientation : ManifoldOrientation 𝓘(ℝ, E) row.source.data.M 4
  regular_slab : Icc row.source.kernelStart row.source.time ⊆ row.source.domain.regular
  cover : row.source.data.M → C.source.data.M
  localDiffeomorph : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ cover
  covering : IsCoveringMap cover
  pole : cover row.source.data.basepoint = C.source.data.basepoint
  start_eq : row.source.kernelStart = C.source.kernelStart
  time_eq : row.source.time = C.source.time
  domain_eq : row.source.domain = C.source.domain
  metric : ∀ t y v w, (row.source.data.S.base.metric t).inner y v w =
    (C.source.data.S.base.metric t).inner (cover y)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) cover y v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) cover y w)
  radius_eq : row.source.radius = C.source.radius
  entropy_le : C.source.entropy ≤ row.source.entropy
  kernel_lift_law :
    (∀ s ∈ Ico C.source.kernelStart C.source.time, ∀ y,
      row.source.kernel row.source.data.basepoint row.source.time y s =
        C.source.kernel C.source.data.basepoint C.source.time (cover y) s) ∨
    (∃ q₂ : row.source.data.M, q₂ ≠ row.source.data.basepoint ∧
      cover q₂ = C.source.data.basepoint ∧
      ∀ s ∈ Ico C.source.kernelStart C.source.time, ∀ y,
        row.source.kernel row.source.data.basepoint row.source.time y s +
          row.source.kernel q₂ row.source.time y s =
          C.source.kernel C.source.data.basepoint C.source.time (cover y) s)

/-- Every actual regular-slab bad row has an internally oriented cover row.
No lifted flow, kernel, orientation, test transport or density law is an input. -/
theorem exists_oriented_regular_covered_counterexample
    (hdim : Module.finrank ℝ E = 4) {A : ℝ}
    (C : UnitOneSplitStaticCounterexample.{u} E A)
    (hJ : Icc C.source.kernelStart C.source.time ⊆ C.source.domain.regular) :
    Nonempty (OrientedRegularCoveredCounterexample C) := by
  classical
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let X := C.source
  have hab : X.kernelStart < X.time :=
    C.kernel_start_before_unit.trans_lt (sub_lt_self _ (by norm_num : (0 : ℝ) < 1))
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  by_cases ho : Nonempty (ManifoldOrientation 𝓘(ℝ, E) X.data.M 4)
  · let N := ULift.{uE} X.data.M
    let Φ : N ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ X.data.M := (uliftDiffeomorph 𝓘(ℝ, E) X.data.M).symm
    let : ConnectedSpace N :=
      (Homeomorph.ulift : N ≃ₜ X.data.M).connectedSpace_iff.mpr inferInstance
    let q := Φ.symm X.data.basepoint
    have hq : Φ q = X.data.basepoint := Φ.apply_symm_apply _
    have hcover : IsCoveringMap Φ :=
      isLocalHomeomorph_iff_isCoveringMap.mp Φ.isLocalDiffeomorph.isLocalHomeomorph
    let Y := C.coverOnRegularSlab Φ Φ.isLocalDiffeomorph hcover q hq hJ
    refine ⟨{
      row := Y
      tolerance_eq := rfl
      orientation := uliftOrientation 𝓘(ℝ, E) X.data.M ho.some
      regular_slab := hJ
      cover := Φ
      localDiffeomorph := Φ.isLocalDiffeomorph
      covering := hcover
      pole := hq
      start_eq := rfl
      time_eq := rfl
      domain_eq := rfl
      metric := fun t => localPullMetric_inner (X.data.S.base.metric t) Φ Φ.isLocalDiffeomorph
      radius_eq := X.coverOnRegularSlab_radius Φ Φ.isLocalDiffeomorph hcover q hq hab hJ
      entropy_le := X.entropy_le_coverOnRegularSlab Φ Φ.isLocalDiffeomorph q hq hab hJ
        C.kernel_start_before_unit
      kernel_lift_law := Or.inl ?_ }⟩
    intro s hs y
    have hh := X.isKernel.one_pole_eq_of_diffeomorph hg hab Φ Y.source.isKernel
      hs.1 hs.2 le_rfl q y
    change Y.source.kernel q X.time y s = X.kernel X.data.basepoint X.time (Φ y) s
    simpa only [hq] using hh
  · let N := tangentOrientationCover (M := X.data.M) hdim
    let : ChartedSpace E N := tangentOrientationChartedSpace hdim
    let : IsManifold 𝓘(ℝ, E) ∞ N := tangentOrientation_isManifold hdim
    let : T2Space N := tangentOrientationCover_t2Space hdim
    let : CompactSpace N := tangentOrientationCover_compactSpace hdim
    let : ConnectedSpace N := tangentOrientationCover_connected_of_nonorientable hdim
      (fun h => ho ((nonempty_manifoldOrientation_iff_exists_compatibleOrientation hdim).mpr h))
    let π := tangentOrientationProjection (M := X.data.M) hdim
    let hp := tangentOrientationProjection_isLocalDiffeomorph (M := X.data.M) hdim
    have hcover : IsCoveringMap π := tangentOrientationProjection_isCoveringMap hdim
    let q : N := ⟨X.data.basepoint, ((Module.finBasis ℝ E).reindex (finCongr hdim)).orientation⟩
    let Y := C.coverOnRegularSlab π hp hcover q rfl hJ
    refine ⟨{
      row := Y
      tolerance_eq := rfl
      orientation := Classical.choice (exists_manifoldOrientation_of_compatibleOrientation hdim
        (tangentOrientationCanonical hdim) (tangentOrientationCanonical_compatible hdim))
      regular_slab := hJ
      cover := π
      localDiffeomorph := hp
      covering := hcover
      pole := rfl
      start_eq := rfl
      time_eq := rfl
      domain_eq := rfl
      metric := fun t => localPullMetric_inner (X.data.S.base.metric t) π hp
      radius_eq := X.coverOnRegularSlab_radius π hp hcover q rfl hab hJ
      entropy_le := X.entropy_le_coverOnRegularSlab π hp q rfl hab hJ C.kernel_start_before_unit
      kernel_lift_law := Or.inr ⟨tangentOrientationDeck hdim q,
        tangentOrientationDeck_ne_self hdim q, rfl, ?_⟩ }⟩
    intro s hs y
    exact IsEvolvingHeatKernel.two_pole_sum_orientation_cover hdim X.isKernel Y.source.isKernel
      hs.1 hs.2 le_rfl q y

end RicciFlow.Bamler.Structure

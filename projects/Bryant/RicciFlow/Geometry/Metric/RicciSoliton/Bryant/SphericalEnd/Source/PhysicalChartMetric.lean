/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalChartKernel
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ChartScalarConvergence
import RicciFlow.Geometry.Metric.OpenDistanceEmbedding

/-! # Geometry of arbitrary supported charts in original manifold coordinates

Every chart in a closed physical source has a canonical slice map into the
original manifold. Its local distance isometry, and the original identity
chart fixing the dimension, determine the pullback of the Riemannian tensor.
-/
noncomputable section
open Set Filter Topology Bamler Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian RicciFlow.Geometry
open Bamler.MetricFlow
open scoped Topology ENNReal Manifold ContDiff
namespace BryantBlueprint.PhysicalSourceSlabs
universe u
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
variable {S : ClosedFlowSource.{u}} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {R : PhysicalTangentSequence S Q} (B : PhysicalSourceSlabs R)

/-- Every strict-past chart projects to the original physical manifold by a
smooth local diffeomorphism and pulls back its metric exactly. -/
theorem supportedChart_pullMetric (j : ℕ) (φ : (B.supportedPair j).flow.RegularChart)
    (t : φ.times) (ht : (t : ℝ) < 0) (p : φ.Carrier) :
    let π : φ.Carrier → S.Space := fun y => (φ.slice t y).val
    φ.dim = 4 ∧ ∃ h : IsLocalDiffeomorph (𝓡 φ.dim) (𝓘(ℝ, Euc 4)) ∞ π,
      localPullMetric (R.physicalMetricFamily (B.index j) t) π h = φ.metric t := by
  let π : φ.Carrier → S.Space := fun y => (φ.slice t y).val
  let ψ := B.supportedPhysicalChart j
  have hdim : φ.dim = 4 := φ.dim_eq_of_toSpaceTime_eq ψ t.2
    (show (t : ℝ) ∈ ψ.times from ⟨φ.times_subset t.2, ht⟩) (y := p) (z := π p) rfl
  let : NeZero (Module.finrank ℝ (Euc φ.dim)) := ⟨by simp [hdim,Euc]⟩
  let : NeZero (Module.finrank ℝ (Euc 4)) := ⟨by simp [Euc]⟩
  let g := R.physicalMetricFamily (B.index j) t
  have hloc : ∀ x ∈ (univ : Set φ.Carrier), ∃ V ∈ 𝓝 x, ∀ a ∈ V, ∀ b ∈ V,
      riemannianEDistOf g (π a) (π b) = riemannianEDistOf (φ.metric t) a b := by
    intro x _
    exact φ.localIsometry t x
  have hrank : Module.finrank ℝ (Euc φ.dim) = Module.finrank ℝ (Euc 4) := by rw [hdim]
  have hD := isLocalDiffeomorph_iff_isLocalDiffeomorphOn_univ.mpr
    (isLocalDiffeomorphOn_of_locally_riemannianEDistOf_eq (φ.metric t) g hrank isOpen_univ hloc)
  refine ⟨hdim,hD,?_⟩
  ext x v w
  exact (localPullMetric_inner g π hD x v w).trans
    ((contMDiffOn_and_inner_mfderiv_eq_of_locally_riemannianEDistOf_eq (φ.metric t) g
      hloc).2 x (mem_univ _) v w)

/-- Chart scalar curvature is the scalar curvature of the original Ricci flow
at the actual physical point in its supported slice. -/
theorem supportedChart_scalar (j : ℕ) (φ : (B.supportedPair j).flow.RegularChart)
    (t : φ.times) (ht : (t : ℝ) < 0) (p : φ.Carrier) :
    metricScalarAt (φ.metric t) p =
      metricScalarAt (R.physicalMetricFamily (B.index j) t) (φ.slice t p).val := by
  obtain ⟨hdim,h,hg⟩ := B.supportedChart_pullMetric j φ t ht p
  let : NeZero (Module.finrank ℝ (Euc φ.dim)) := ⟨by simp [hdim,Euc]⟩
  let : NeZero (Module.finrank ℝ (Euc 4)) := ⟨by simp [Euc]⟩
  rw [← hg]
  exact metricScalarAt_localPull _ _ h p

end BryantBlueprint.PhysicalSourceSlabs

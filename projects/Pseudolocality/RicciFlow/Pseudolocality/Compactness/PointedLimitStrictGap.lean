/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Compactness.PointedLimitHarnackIdentity
import RicciFlow.Pseudolocality.Rigidity.StrictGap
import RicciFlow.Analysis.Entropy.PerelmanEvolution
import RicciFlow.Analysis.Entropy.SlicePerelmanRegularity
import RicciFlow.Analysis.Entropy.SlicePerelmanPullback
import RicciFlow.Geometry.Flow.RicciFlow.BackwardRegularity
import RicciFlow.Pseudolocality.Compactness.PointedKernelBounds
import RicciFlow.Geometry.Manifold.CountableBufferedCover
import RicciFlow.Analysis.Parabolic.LocalCylinder.SmoothChartLimits
import RicciFlow.Geometry.Operator.IntrinsicFromParabolicChart
import DifferentialGeometry.Geometry.Operator.Restriction
import RicciFlow.Pseudolocality.Compactness.PointedEuclideanBounds
import RicciFlow.Pseudolocality.Compactness.PointedKernelEquation
import RicciFlow.Pseudolocality.Compactness.PointedKernelMass
import RicciFlow.Geometry.Operator.ParabolicChartSmoothness
import RicciFlow.Analysis.Parabolic.LocalCylinder.UniformSliceMass

/-! # The actual local Harnack identities of the same positive density limit -/
set_option autoImplicit false
noncomputable section
open Set Filter Manifold TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Schauder
open DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Parabolic.LocalCylinder RicciFlow.Geometry.Manifold
open scoped Manifold ContDiff ENNReal Topology BigOperators NNReal
namespace RicciFlow.Pseudolocality.Compactness
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
variable {X : PointedRiemannianSeq.{u, uE, uH} I}
  {g : ∀ i, ℝ → SmoothRiemannianMetric I (X.obj i).M} {T : ℝ} {hT : 0 < T}
private local instance (P : PointedRiemannianManifold I) : MeasurableSpace P.M := borel P.M
private local instance (P : PointedRiemannianManifold I) : BorelSpace P.M := ⟨rfl⟩

private local instance (L : ClosedPointedFlowLimit X g T hT) (k : ℕ) :
    SigmaCompactSpace (L.domain k) := isSigmaCompact_iff_sigmaCompactSpace.mp
  (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I (L.domain k).isOpen)
private local instance (L : ClosedPointedFlowLimit X g T hT) (k : ℕ) :
    MeasurableSpace (L.domain k) := borel (L.domain k)
private local instance (L : ClosedPointedFlowLimit X g T hT) (k : ℕ) :
    BorelSpace (L.domain k) := ⟨rfl⟩

private abbrev Ec := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

open DifferentialGeometry.PDE.RicciFlow.Entropy RicciFlow.Analysis.Entropy
namespace ClosedPointedFlowLimit

variable [NeZero (Module.finrank ℝ E)]

/-- Either original retained terminal defect forces a strict negative value
inside the prescribed limit ball. The same positive adjoint density is used. -/
theorem exists_negative_limit_harnack_in_base_ball
    (L : ClosedPointedFlowLimit X g T hT) (v : ℝ × L.space.M → ℝ)
    (hv : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ v (Ioo 0 T ×ˢ univ))
    (hpos : ∀ z ∈ Ioo 0 T ×ˢ univ, 0 < v z)
    (heq : ∀ t ∈ Ioo 0 T, ∀ x : L.space.M,
      HasDerivAt (fun s => v (s, x))
        (laplacian (LeviCivita (L.flow (-t))) (L.flow (-t)) (fun y => v (t, y)) x -
          metricScalarAt (L.flow (-t)) x * v (t, x)) t)
    (hV : ∀ t ∈ Ioo 0 T, ∀ x,
      slicePerelmanV (L.flow (-t)) (fun y => v (t, y)) t x ≤ 0)
    {b rho R : ℝ} (hb : 0 < b) (hbrho : b < rho) (hrhoT : rho ≤ T)
    (hcurv : ∀ t ∈ Icc (-rho) 0, ∀ x : L.space.M,
      normSq0S (L.flow t) x 4 (metricRm04At (L.flow t) x) ≤ R)
    (hdefect : Real.sqrt (normSq0S (L.flow 0) L.space.basepoint 4
        (metricRm04At (L.flow 0) L.space.basepoint)) = 1 ∨
      ¬ ∃ Phi : L.space.M ≃ₘ⟮I, 𝓘(ℝ, E)⟯ E,
        Diffeomorph.pullbackMetricCross euclideanMetric Phi = L.flow 0) :
    ∃ x ∈ riemannianBallOf (L.flow (-b)) L.space.basepoint (Real.sqrt b),
      slicePerelmanV (L.flow (-b)) (fun y => v (b, y)) b x < 0 := by
  let : ConnectedSpace L.space.M := L.connected
  let S : SolutionOn (I := I) (M := L.space.M)
    (RealTimeInterval.closed (-T) 0 (by linarith)) := { base.metric := L.flow }
  let Dr := RealTimeInterval.openInterval 0 T (T / 2) ⟨by linarith, by linarith⟩
  have hheat : DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn Dr
      (reverseFamily (flowG S) 0) (fun t x => -S.scalar (0 - t) x)
      (fun t x => v (t, x)) := L.isHeatPotOn_density_limit v hv heq
  have hp : ∀ t ∈ Dr.regular ∩ Ioi (0 : ℝ), ∀ x, 0 < v (t, x) :=
    fun t ht x => hpos _ ⟨ht.1, mem_univ x⟩
  have hheatreg : Ioc 0 b ⊆ Dr.regular := by
    intro t ht
    change 0 < t ∧ t < T
    exact ⟨ht.1, lt_of_le_of_lt ht.2 (hbrho.trans_le hrhoT)⟩
  have hsign : ∀ t ∈ Ioc 0 b, ∀ x,
      slicePerelmanV (S.base.metric (0 - t)) (fun y => v (t, y)) t x ≤ 0 := by
    intro t ht x
    simpa only [S, zero_sub] using hV t (hheatreg ht) x
  have hcarrier : Icc (0 - rho) 0 ⊆
      (RealTimeInterval.closed (-T) 0 (by linarith)).carrier := by
    intro t ht
    change -T ≤ t ∧ t ≤ 0
    exact ⟨by linarith [ht.1], ht.2⟩
  have hregular : Ioo (0 - rho) 0 ⊆
      (RealTimeInterval.closed (-T) 0 (by linarith)).regular := by
    intro t ht
    change -T < t ∧ t < 0
    exact ⟨by linarith [ht.1], ht.2⟩
  have hc : ∀ t ∈ Icc (0 - rho) 0, ∀ x,
      normSq0S (S.base.metric t) x 4 (metricRm04At (S.base.metric t) x) ≤ R := by
    simpa only [S, zero_sub] using hcurv
  have hh := RicciFlow.Pseudolocality.Rigidity.exists_negative_perelman_density_in_base_ball
    S L.solution 0 (fun t x => v (t, x)) hheat hp hb hbrho hheatreg hsign
    hcarrier hregular hc (L.slice_complete 0 ⟨by linarith, le_rfl⟩)
    L.space.basepoint hdefect
  simpa only [S, zero_sub] using hh

end ClosedPointedFlowLimit
end RicciFlow.Pseudolocality.Compactness

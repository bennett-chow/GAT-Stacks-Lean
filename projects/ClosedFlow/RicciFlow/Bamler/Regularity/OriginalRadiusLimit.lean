/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Regularity.Forward
import RicciFlow.Bamler.Regularity.CurvatureRadius
import RicciFlow.Geometry.Compactness.Pointed.FlatCylinder
import RicciFlow.Geometry.Metric.EuclideanModelIdentification
import RicciFlow.Pseudolocality.Compactness.ClosedPointedSubsequence

/-!
# Original two-sided curvature radius near a stationary Euclidean limit

The past estimate comes from the same smooth pointed flow convergence.
The future estimate comes from actual pseudolocality on the original
source time domains. Their combination controls the original two-sided
radius, including existing endpoint times and excluding nonexistent times.
This is the final geometric contradiction in Bamler I, Theorem 10.2;
source point selection and normalization remain separate producers.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Parabolic
open RicciFlow.Pseudolocality RicciFlow.Pseudolocality.Compactness
open RicciFlow.Geometry.Metric RicciFlow.Geometry.Metric.Family
open scoped Manifold ContDiff Topology ENNReal

universe u uE uH
namespace RicciFlow.Bamler.Regularity

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

/-- Smooth convergence to one stationary Euclidean past slab and actual
forward pseudolocality give admissibility of the prescribed radius on
the ORIGINAL source domains, along the SAME strict subsequence. -/
theorem eventually_isCurvatureRadius_of_stationary_euclidean_limit
    (D : ℕ → RealTimeInterval) (F : ∀ i, PointedFlowData.{u, uE, uH} I (D i))
    [∀ i, CompactSpace (F i).M]
    (hzero : ∀ i, 0 ∈ (D i).carrier)
    (hinterval : ∀ i, OrdConnected (D i).carrier)
    (hregular : ∀ i, interior (D i).carrier ⊆ (D i).regular)
    (hloc : ∀ i b, 0 < b → b ∈ (D i).carrier →
      LocallySmoothOn (F i).S.base.metric (Icc 0 b))
    {T : ℝ} {hT : 0 < T}
    (L : ClosedPointedFlowLimit
      ({ obj := fun i => (F i).atTime 0 } : PointedRiemannianSeq I)
      (fun i => (F i).S.base.metric) T hT)
    {R : ℝ} (hR : 0 < R) (hRT : R ^ 2 ≤ T)
    (Phi : L.space.M ≃ₘ⟮I, 𝓘(ℝ, E)⟯ E)
    (hPhi : ∀ t ∈ Icc (-(R ^ 2)) 0,
      Diffeomorph.pullbackMetricCross euclideanMetric Phi = L.flow t) :
    ∀ᶠ i in atTop,
      IsCurvatureRadius (F (L.subseq i)).S (F (L.subseq i)).basepoint 0 R := by
  have hη : 0 < R⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr hR)
  have hpast := L.eventually_curvature_small_on_terminal_cylinder_of_euclidean_model
    (fun _ => rfl) (sq_nonneg R) hRT Phi hPhi hR.le hη
  have hzeroPhi : Diffeomorph.pullbackMetricCross euclideanMetric Phi = L.space.metric := by
    simpa only [L.terminal] using hPhi 0 ⟨neg_nonpos.mpr (sq_nonneg R), le_rfl⟩
  have hmodel := EuclideanMetricModel.ofEuclideanDiffeomorph L.space.metric Phi hzeroPhi
  let : ∀ i, CompactSpace (F (L.subseq i)).M := fun _ => inferInstance
  obtain ⟨N, hfuture⟩ := forward_flat_control
    (fun i => D (L.subseq i)) (fun i => F (L.subseq i))
    (fun i => hzero (L.subseq i)) (fun i => hinterval (L.subseq i))
    (fun i => hregular (L.subseq i)) (fun i => hloc (L.subseq i))
    L.space L.reindexSource.maps L.reindexSource.metricConvergence
    L.reindexSource.canonical hmodel hR (sq_pos_of_pos hR) hη
  filter_upwards [hpast, eventually_ge_atTop N] with i hi hiN
  refine ⟨hR, ?_⟩
  intro t ht htime x hx
  have habs : |t| ≤ R ^ 2 := by simpa only [sub_zero] using htime
  have hb : x ∈ riemannianBallOf ((F (L.subseq i)).S.base.metric 0)
      (F (L.subseq i)).basepoint R := hx
  by_cases ht0 : t ≤ 0
  · have hc := (hi t ⟨(abs_le.mp habs).1, ht0⟩ x hx.le).le
    exact hc
  · have hc := hfuture i hiN t ⟨⟨le_of_not_ge ht0, (abs_le.mp habs).2⟩, ht⟩ x hb
    exact hc

/-- In particular, a normalized ORIGINAL radius of one is incompatible
with a stationary Euclidean limit on the closed past interval[-4,0]. -/
theorem not_unit_curvatureRadius_of_stationary_euclidean_limit
    (D : ℕ → RealTimeInterval) (F : ∀ i, PointedFlowData.{u, uE, uH} I (D i))
    [∀ i, CompactSpace (F i).M]
    (hzero : ∀ i, 0 ∈ (D i).carrier)
    (hinterval : ∀ i, OrdConnected (D i).carrier)
    (hregular : ∀ i, interior (D i).carrier ⊆ (D i).regular)
    (hloc : ∀ i b, 0 < b → b ∈ (D i).carrier →
      LocallySmoothOn (F i).S.base.metric (Icc 0 b))
    {T : ℝ} {hT : 0 < T}
    (L : ClosedPointedFlowLimit
      ({ obj := fun i => (F i).atTime 0 } : PointedRiemannianSeq I)
      (fun i => (F i).S.base.metric) T hT)
    (hT4 : 4 ≤ T)
    (Phi : L.space.M ≃ₘ⟮I, 𝓘(ℝ, E)⟯ E)
    (hPhi : ∀ t ∈ Icc (-4) 0,
      Diffeomorph.pullbackMetricCross euclideanMetric Phi = L.flow t)
    (hnormalized : ∀ i, curvatureRadius (F i).S (F i).basepoint 0 = 1) : False := by
  have he := eventually_isCurvatureRadius_of_stationary_euclidean_limit
    D F hzero hinterval hregular hloc L (R := 2) (by norm_num)
    (by norm_num; exact hT4) Phi (by simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using hPhi)
  obtain ⟨i, hi⟩ := he.exists
  have hb := hi.le_radius
  change ENNReal.ofReal (2 : ℝ) ≤ curvatureRadius (F (L.subseq i)).S
    (F (L.subseq i)).basepoint 0 at hb
  rw [hnormalized] at hb
  norm_num at hb

end RicciFlow.Bamler.Regularity

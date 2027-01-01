/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.CurvatureVolume.ClosedReceiverReduction
import RicciFlow.Pseudolocality.CurvatureVolume.InitialConvergence
import RicciFlow.Pseudolocality.CurvatureVolume.ForwardScale
import RicciFlow.Pseudolocality.CurvatureVolume.FixedBall
import RicciFlow.Pseudolocality.CurvatureVolume.Restriction
import RicciFlow.Pseudolocality.CurvatureVolume.LowDimension
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.Defs

/-!
# The actual forward convergence consumer, as a modular provider reduction

This is a modular reduction; Regularity.Forward supplies the proved producer. The
curvature-volume theorem is an explicit premise here. Every other geometric
input comes from genuine time-zero Euclidean convergence and actual solutions.
The time domains may vary with the sequence and may have open terminal faces.
-/
set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Pseudolocality RicciFlow.Geometry.Metric
open RicciFlow.Geometry.Metric.Family
open scoped Manifold ContDiff Topology
universe u uE uH
namespace RicciFlow.Bamler.Regularity
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

/-- The zero- and one-dimensional cases require no provider theorem, no
future convergence and no geometric hypotheses on the initial balls. -/
theorem forward_flat_control_low_dimension
    (hdim : Module.finrank ℝ E ≤ 1)
    (D : ℕ → RealTimeInterval) (F : ∀ i, PointedFlowData.{u, uE, uH} I (D i))
    {R T η : ℝ} (hη : 0 ≤ η) :
    ∃ N : ℕ, ∀ i ≥ N, ∀ t ∈ Icc (0 : ℝ) T ∩ (D i).carrier,
      ∀ x ∈ riemannianBallOf ((F i).S.base.metric 0) (F i).basepoint R,
        curvatureNorm ((F i).S.base.metric t) x ≤ η := by
  refine ⟨0, fun i _ t _ x _ => ?_⟩
  rw [curvatureNorm_zero_of_finrank_le_one _ hdim]
  exact hη


/-- One index controls all initial-ball points and all actually existing
times in the fixed window, including zero and any included terminal time.
Connectedness is handled by the provider's checked component adapter. -/
theorem forward_flat_control_of_curvatureVolume_provider
    (hprovider : 2 ≤ Module.finrank ℝ E →
      ClosedCurvatureVolumePseudolocality.{u, uE, uH} (Module.finrank ℝ E))
    (D : ℕ → RealTimeInterval) (F : ∀ i, PointedFlowData.{u, uE, uH} I (D i))
    [∀ i, CompactSpace (F i).M]
    (hzero : ∀ i, 0 ∈ (D i).carrier)
    (hinterval : ∀ i, OrdConnected (D i).carrier)
    (hregular : ∀ i, interior (D i).carrier ⊆ (D i).regular)
    (hloc : ∀ i b, 0 < b → b ∈ (D i).carrier →
      LocallySmoothOn (F i).S.base.metric (Icc 0 b))
    (P : PointedRiemannianManifold.{u, uE, uH} I)
    (Phi : PointedRiemannianConvergenceMaps
      ({ obj := fun i => (F i).atTime 0 } : PointedRiemannianSeq I) P id)
    (C : MetricConvergenceData Phi)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData Phi i)
    (hEucl : EuclideanMetricModel P.metric (Module.finrank ℝ E))
    {R T η : ℝ} (hR : 0 < R) (hT : 0 < T) (hη : 0 < η) :
    ∃ N : ℕ, ∀ i ≥ N, ∀ t ∈ Icc (0 : ℝ) T ∩ (D i).carrier,
      ∀ x ∈ riemannianBallOf ((F i).S.base.metric 0) (F i).basepoint R,
        curvatureNorm ((F i).S.base.metric t) x ≤ η := by
  by_cases hdim : Module.finrank ℝ E ≤ 1
  · exact forward_flat_control_low_dimension hdim D F hη.le
  have hn : 2 ≤ Module.finrank ℝ E := by omega
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨ε, δ, hε, hε1, hδ, hδ1, hsolve⟩ :=
    closed_solution_curvatureVolume_of_provider (hprovider hn)
  obtain ⟨r, hr, hTscale, hQη, hbuffer⟩ :=
    exists_forward_control_radius (Module.finrank ℝ E) hε hR hT hη
  have hinit := initialCurvatureVolume_eventually_of_euclidean_convergence_deficit
    Phi C hcanonical hEucl hr hδ hδ1
  obtain ⟨N, hN⟩ := eventually_atTop.mp hinit
  refine ⟨N, ?_⟩
  intro i hi t ht x hx
  have hi0 : InitialCurvatureVolume ((F i).S.base.metric 0) (F i).basepoint r δ := hN i hi
  have hslab : Icc 0 t ⊆ (D i).carrier := (hinterval i).out (hzero i) ht.2
  have hreg : Ioo 0 t ⊆ (D i).regular :=
    (isOpen_Ioo.subset_interior_iff.mpr (Ioo_subset_Icc_self.trans hslab)).trans (hregular i)
  have hest : CurvatureVolumeEstimate (F i).S.base.metric (F i).basepoint 0 t r ε := by
    rcases eq_or_lt_of_le ht.1.1 with hzt | hpos
    · subst t
      exact curvatureVolumeEstimate_zero_of_initial_bound hr hε hε1 hi0.1
    · exact hsolve E H I (F i).M rfl (D i) (F i).S (F i).isSolution
        (F i).basepoint 0 t r hpos hr
        (by simpa only [zero_add] using hloc i t hpos ht.2)
        (by simpa only [zero_add] using hslab)
        (by simpa only [zero_add] using hreg) hi0
  have hfixed := fixed_ball_bound_of_curvatureVolumeEstimate (F i).S (F i).isSolution
    (F i).basepoint hr hε (ht.1.2.trans hTscale) (hbuffer t ht.1)
    (by simpa only [zero_add] using hslab) (by simpa only [zero_add] using hreg) hest
  exact (hfixed t ⟨ht.1.1, by simp⟩ x hx).trans hQη


/-- Checked receiving specialization to varying half-open flow intervals;
no extension to their missing terminal faces is assumed. -/
theorem forward_flat_control_closedOpen_of_provider
    (hprovider : 2 ≤ Module.finrank ℝ E →
      ClosedCurvatureVolumePseudolocality.{u, uE, uH} (Module.finrank ℝ E))
    (b : ℕ → ℝ) (hb : ∀ i, 0 < b i)
    (F : ∀ i, PointedFlowData.{u, uE, uH} I (RealTimeInterval.closedOpen 0 (b i) (hb i)))
    [∀ i, CompactSpace (F i).M]
    (hloc : ∀ i s, 0 < s → s < b i →
      LocallySmoothOn (F i).S.base.metric (Icc 0 s))
    (P : PointedRiemannianManifold.{u, uE, uH} I)
    (Phi : PointedRiemannianConvergenceMaps
      ({ obj := fun i => (F i).atTime 0 } : PointedRiemannianSeq I) P id)
    (C : MetricConvergenceData Phi)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData Phi i)
    (hEucl : EuclideanMetricModel P.metric (Module.finrank ℝ E))
    {R T η : ℝ} (hR : 0 < R) (hT : 0 < T) (hη : 0 < η) :
    ∃ N : ℕ, ∀ i ≥ N, ∀ t ∈ Icc (0 : ℝ) T ∩ Ico 0 (b i),
      ∀ x ∈ riemannianBallOf ((F i).S.base.metric 0) (F i).basepoint R,
        curvatureNorm ((F i).S.base.metric t) x ≤ η := by
  exact forward_flat_control_of_curvatureVolume_provider hprovider
    (fun i => RealTimeInterval.closedOpen 0 (b i) (hb i)) F
    (fun i => ⟨le_rfl, hb i⟩) (fun _ => ordConnected_Ico)
    (fun _ => by change interior (Ico _ _) ⊆ Ioo _ _; rw [interior_Ico])
    (fun i s hs hsi => hloc i s hs hsi.2) P Phi C hcanonical hEucl hR hT hη

/-- Checked receiving specialization to varying closed flow intervals, including
zero-length intervals and all included terminal faces. -/
theorem forward_flat_control_closed_of_provider
    (hprovider : 2 ≤ Module.finrank ℝ E →
      ClosedCurvatureVolumePseudolocality.{u, uE, uH} (Module.finrank ℝ E))
    (b : ℕ → ℝ) (hb : ∀ i, 0 ≤ b i)
    (F : ∀ i, PointedFlowData.{u, uE, uH} I (RealTimeInterval.closed 0 (b i) (hb i)))
    [∀ i, CompactSpace (F i).M]
    (hloc : ∀ i s, 0 < s → s ≤ b i →
      LocallySmoothOn (F i).S.base.metric (Icc 0 s))
    (P : PointedRiemannianManifold.{u, uE, uH} I)
    (Phi : PointedRiemannianConvergenceMaps
      ({ obj := fun i => (F i).atTime 0 } : PointedRiemannianSeq I) P id)
    (C : MetricConvergenceData Phi)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData Phi i)
    (hEucl : EuclideanMetricModel P.metric (Module.finrank ℝ E))
    {R T η : ℝ} (hR : 0 < R) (hT : 0 < T) (hη : 0 < η) :
    ∃ N : ℕ, ∀ i ≥ N, ∀ t ∈ Icc (0 : ℝ) T ∩ Icc 0 (b i),
      ∀ x ∈ riemannianBallOf ((F i).S.base.metric 0) (F i).basepoint R,
        curvatureNorm ((F i).S.base.metric t) x ≤ η := by
  exact forward_flat_control_of_curvatureVolume_provider hprovider
    (fun i => RealTimeInterval.closed 0 (b i) (hb i)) F
    (fun i => ⟨le_rfl, hb i⟩) (fun _ => ordConnected_Icc)
    (fun _ => by change interior (Icc _ _) ⊆ Ioo _ _; rw [interior_Icc])
    (fun i s hs hsi => hloc i s hs hsi.2) P Phi C hcanonical hEucl hR hT hη

end RicciFlow.Bamler.Regularity

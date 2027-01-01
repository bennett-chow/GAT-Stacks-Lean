/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Regularity.EntropyCurvatureVanishing
import RicciFlow.Bamler.Regularity.Forward
import RicciFlow.Geometry.Metric.EuclideanModelIdentification
import RicciFlow.Pseudolocality.Compactness.ClosedPointedSubsequence
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Restriction

/-!
# Future curvature vanishing on the original source domains

The actual original-reference entropy constructs a stationary Euclidean past
limit. Only extraction uses a common past restriction; its canonical kernel is
identified with the original kernel at the original entropy reference. Forward
pseudolocality is applied to the original flows and their original varying time
domains. One eventual index controls the whole closed terminal ball and every
admitted future time in the prescribed window.

This is a sequence-level curvature dependency for Bamler I Theorem 10.3. No
original-reference spatial entropy conclusion or uniform delta is asserted.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Pseudolocality RicciFlow.Pseudolocality.Compactness
open RicciFlow.Geometry.Metric RicciFlow.Geometry.Metric.Family
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlow.Bamler.Regularity
universe u uE
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

/-- Original basepoint entropy for the actual full-domain canonical kernels
forces curvature to vanish uniformly on every fixed closed terminal ball and
all existing times of every fixed future window. The domains may vary and may
end at time zero. No kernel law, curvature, compactness limit, future convergence
or Euclidean model is supplied as an additional hypothesis. -/
theorem eventually_curvature_small_on_original_future_cylinder_of_nash
    (D : ℕ → RealTimeInterval)
    (F : ∀ i, PointedFlowData.{u, uE, uE} 𝓘(ℝ, E) (D i))
    [∀ i, CompactSpace (F i).M] [∀ i, ConnectedSpace (F i).M]
    (hinterval : ∀ i, OrdConnected (D i).carrier)
    (hregular : ∀ i, interior (D i).carrier ⊆ (D i).regular)
    (hflow : ∀ i, RicciFlow.Geometry.Flow.IsRicciFlowOn
      (F i).S.base.metric (D i).carrier) :
    let K : ∀ i, KernelFunction (F i).M := fun i =>
      intervalHeatKernel (F i).S.base.metric (hinterval i) (hflow i).metric_local_extension
    ∀ ρ : ℝ, ρ < 0 → (∀ i, Icc ρ 0 ⊆ (D i).carrier) →
      Tendsto (fun i => pointedNashEntropy (F i).S.base.metric (K i) ρ 0
        (F i).basepoint) atTop (𝓝 0) →
      ∀ R T η : ℝ, 0 ≤ R → 0 < T → 0 < η →
        ∀ᶠ i in atTop, ∀ v ∈ Icc (0 : ℝ) T ∩ (D i).carrier,
          ∀ x ∈ riemannianClosedBallOf ((F i).S.base.metric 0) (F i).basepoint R,
            curvDerivNorm 0 ((F i).S.base.metric v) x < η := by
  intro K ρ hρ hwindow hN R T η hR hT hη
  classical
  by_contra hnot
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hnot)
  let J := RealTimeInterval.closed ρ 0 hρ.le
  let X : PointedRiemannianSeq.{u, uE, uE} 𝓘(ℝ, E) :=
    { obj := fun i => (F (φ i)).atTime 0 }
  let S : ∀ i, SolutionOn (I := 𝓘(ℝ, E)) (M := (X.obj i).M) J :=
    fun i => (F (φ i)).S.timeRestrict J
  let : ∀ i, CompactSpace (X.obj i).M := fun i =>
    inferInstanceAs (CompactSpace (F (φ i)).M)
  let : ∀ i, ConnectedSpace (X.obj i).M := fun i =>
    inferInstanceAs (ConnectedSpace (F (φ i)).M)
  have hreg (i : ℕ) : Ioo ρ 0 ⊆ (D (φ i)).regular :=
    (isOpen_Ioo.subset_interior_iff.mpr
      (Ioo_subset_Icc_self.trans (hwindow (φ i)))).trans (hregular (φ i))
  have hS (i : ℕ) : IsSolutionOn (S i) :=
    isSolutionOn_timeRestrict (F (φ i)).isSolution (hwindow (φ i)) (hreg i)
  have hflowPast (i : ℕ) : RicciFlow.Geometry.Flow.IsRicciFlowOn
      (S i).base.metric J.carrier := (hflow (φ i)).mono (hwindow (φ i))
  let Kpast : ∀ i, KernelFunction (X.obj i).M := fun i =>
    intervalHeatKernel (S i).base.metric ordConnected_Icc (hflowPast i).metric_local_extension
  have hentropy (i : ℕ) :
      pointedNashEntropy (S i).family.metric (Kpast i) ρ 0 (X.obj i).basepoint =
        pointedNashEntropy (F (φ i)).S.base.metric (K (φ i)) ρ 0 (F (φ i)).basepoint := by
    have hpair (y : (X.obj i).M) :
        Kpast i (X.obj i).basepoint 0 y ρ = K (φ i) (F (φ i)).basepoint 0 y ρ := by
      have hh := intervalHeatKernel_eq_on_restrict (F (φ i)).S.base.metric
        (hinterval (φ i)) ordConnected_Icc (hflow (φ i)).metric_local_extension
        (hwindow (φ i))
        (show ((0, (F (φ i)).basepoint), (ρ, y)) ∈
          kernelDomainOn (F (φ i)).M (Icc ρ 0) from
            ⟨⟨le_rfl, hρ.le⟩, ⟨hρ.le, le_rfl⟩, hρ⟩)
      exact hh.symm
    simp only [pointedNashEntropy, hpair]
    rfl
  have hNpast : Tendsto (fun i =>
      pointedNashEntropy (S i).family.metric (Kpast i) ρ 0 (X.obj i).basepoint)
      atTop (𝓝 0) := by
    simp_rw [hentropy]
    exact hN.comp hφ.tendsto_atTop
  obtain ⟨L, Phi, hPhi⟩ := exists_canonical_stationary_euclidean_past_limit
    ρ (ρ/2) 0 (by linarith) (by linarith) X S hS (fun _ => inferInstance)
    (fun _ => inferInstance) ordConnected_Icc
    (by change interior (Icc ρ 0) ⊆ Ioo ρ 0; rw [interior_Icc])
    hflowPast ρ 0 (fun _ h => h) le_rfl le_rfl (fun _ => rfl) hNpast
  have hPhi0 : Diffeomorph.pullbackMetricCross euclideanMetric Phi = L.space.metric := by
    simpa only [L.terminal] using hPhi 0 ⟨by linarith, le_rfl⟩
  have hmodel := EuclideanMetricModel.ofEuclideanDiffeomorph L.space.metric Phi hPhi0
  let : ∀ i, CompactSpace (F (φ (L.subseq i))).M := fun _ => inferInstance
  have hzero (i : ℕ) : 0 ∈ (D i).carrier := hwindow i ⟨hρ.le, le_rfl⟩
  have hloc : ∀ i b, 0 < b → b ∈ (D i).carrier →
      LocallySmoothOn (F i).S.base.metric (Icc 0 b) := by
    intro i b _ hb
    exact (hflow i).metric_local_extension.mono ((hinterval i).out (hzero i) hb)
  obtain ⟨N, hfuture⟩ := forward_flat_control
    (fun i => D (φ (L.subseq i))) (fun i => F (φ (L.subseq i)))
    (fun i => hzero (φ (L.subseq i))) (fun i => hinterval (φ (L.subseq i)))
    (fun i => hregular (φ (L.subseq i))) (fun i => hloc (φ (L.subseq i)))
    L.space L.reindexSource.maps L.reindexSource.metricConvergence
    L.reindexSource.canonical hmodel (show 0 < R+1 by linarith) hT (half_pos hη)
  apply hbad (L.subseq N)
  intro v hv x hx
  have hx' : x ∈ riemannianBallOf ((F (φ (L.subseq N))).S.base.metric 0)
      (F (φ (L.subseq N))).basepoint (R+1) :=
    hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
  exact (hfuture N le_rfl v hv x hx').trans_lt (by linarith)

end RicciFlow.Bamler.Regularity

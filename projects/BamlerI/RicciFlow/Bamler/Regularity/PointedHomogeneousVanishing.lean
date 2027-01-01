/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.PointedNonnegativeVanishing
import RicciFlow.Bamler.Regularity.CollarReferenceNashBound
import RicciFlow.Pseudolocality.Compactness.PointedCollarConvergence
import RicciFlow.Geometry.Flow.RicciFlow.Interval

/-!
# Vanishing of the actual homogeneous entropy evolution

Original-reference basepoint entropy convergence and actual pointed flow
convergence force the later-reference homogeneous part to tend to zero on
compact sets through the original terminal face. Every further subsequence
has a smooth nonnegative heat limit with terminal basepoint value zero; the
terminal strong maximum principle makes that limit zero. The resulting
convergence holds along the entire sequence already selected by the geometric
limit, with the same original kernels, maps, times and source volumes.

This does not control the recent production term or assert uniformity as the
later entropy reference approaches the original reference.
-/
set_option autoImplicit false
noncomputable section

open Bundle Set Filter TopologicalSpace Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Parabolic
open RicciFlow.Bamler.Entropy RicciFlow.Bamler.Regularity
open scoped ContDiff Topology NNReal

namespace RicciFlow.Pseudolocality.Compactness.ClosedPointedFlowLimit

universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle
  PointedFlowData.topology PointedFlowData.charted PointedFlowData.smooth
  PointedFlowData.t2 PointedFlowData.sigmaCompact PointedFlowData.t2TangentBundle

variable {X : PointedRiemannianSeq.{u, uE, uH} I}
  [∀ i, CompactSpace (X.obj i).M] [∀ i, ConnectedSpace (X.obj i).M]
  {g : ∀ i, ℝ → SmoothRiemannianMetric I (X.obj i).M}
  {T : ℝ} {hT : 0 < T}

/-- The entire sequence selected by the actual geometric limit converges to
zero on each compact set through terminal time zero. The input entropy uses
its original reference `-T`; the homogeneous data use the fixed later `σ`.
No local heat bound, PDE, limit function or production estimate is a premise. -/
theorem homogeneousNashEvolution_tendstoUniformlyOn_zero
    (L : ClosedPointedFlowLimit X g T hT)
    (hflow : ∀ i, RicciFlow.Geometry.Flow.IsRicciFlowOn (g i) (Icc (-T) 0))
    (K : ∀ i, KernelFunction (X.obj i).M)
    (hK : ∀ i, IsEvolvingHeatKernel (g i) (-T) 0 (K i))
    {σ η cut : ℝ} (hTσ : -T < σ) (hση : σ < η) (hηcut : η ≤ cut) (hcut : cut < 0)
    (hentropy : Tendsto (fun i => pointedNashEntropy (g i) (K i) (-T) 0
      (X.obj i).basepoint) atTop (𝓝 0)) :
    ∀ Q : Set (ℝ × L.space.M), Q ⊆ Ioc cut 0 ×ˢ univ → IsCompact Q →
      TendstoUniformlyOn
        (fun n z => kernelEvolution (g (L.subseq n)) (K (L.subseq n)) η
          (fun y => -pointedNashEntropy (g (L.subseq n)) (K (L.subseq n)) σ η y)
          z.1 (L.maps.map n z.2)) (fun _ => 0) atTop Q := by
  have hη : η < 0 := hηcut.trans_lt hcut
  have hg : ∀ i, IsSolutionOn ({ base.metric := g i } :
      SolutionOn (I := I) (M := (X.obj i).M)
        (RealTimeInterval.closed (-T) 0 (by linarith))) := fun i =>
    (hflow i).isSolutionOn (uniqueDiffOn_Icc (neg_lt_zero.mpr hT))
  let Y := X.withFlow (fun i => ({ base.metric := g i } :
    SolutionOn (I := I) (M := (X.obj i).M)
      (RealTimeInterval.closed (-T) 0 (by linarith)))) hg
  let : ∀ i, CompactSpace (Y.term (L.subseq i)).M :=
    fun i => inferInstanceAs (CompactSpace (X.obj (L.subseq i)).M)
  let : ∀ i, PreconnectedSpace (Y.term (L.subseq i)).M :=
    fun i => inferInstanceAs (PreconnectedSpace (X.obj (L.subseq i)).M)
  let Φ := L.collarMaps hg
  let : ConnectedSpace L.space.M := L.connected
  let f : ∀ i, (X.obj i).M → ℝ := fun i y => -pointedNashEntropy (g i) (K i) σ η y
  have hf (i : ℕ) : Continuous (f i) :=
    (pointedNashEntropy_contMDiff (hK i) hTσ.le hση hη.le).continuous.neg
  have hf0 (i : ℕ) (y : (X.obj i).M) : 0 ≤ f i y := by
    have h := pointedNashEntropy_nonpos
      ({ base.metric := g i } : SolutionOn (I := I) (M := (X.obj i).M)
        (RealTimeInterval.closed (-T) 0 (by linarith))) (hg i) (hK i)
      (hflow i).metric_local_extension hη.le
      (fun _ h => ⟨h.1, h.2.trans hη⟩) (fun _ h => ⟨h.1, h.2.trans hη.le⟩)
      (τ := η - σ) ⟨sub_pos.mpr hση, by linarith⟩ y
    exact neg_nonneg.mpr (by simpa only [sub_sub_cancel] using! h)
  have hselected : Tendsto (fun i => pointedNashEntropy (g (L.subseq i))
      (K (L.subseq i)) (-T) 0 (X.obj (L.subseq i)).basepoint) atTop (𝓝 0) :=
    hentropy.comp L.strictMono.tendsto_atTop
  have hbound : ∀ c, cut < c → c < 0 → ∀ Q : Set L.space.M, IsCompact Q →
      ∃ C : ℝ≥0, ∀ᶠ n in atTop, ∀ t ∈ Icc c 0, ∀ x ∈ Q,
        |compactDataEvolution (g (L.subseq n)) (K (L.subseq n)) η
          (f (L.subseq n)) t (L.maps.map n x)| ≤ C := by
    intro c hcutc hc Q hQ
    have hηc : η < c := hηcut.trans_lt hcutc
    have hG : tensor0SFamilyContinuousOnSet (I := I) (M := L.space.M) 2 (Icc c 0)
        (fun t x => metricTensorField (L.flow t) x) :=
      L.solution.smoothMetric.metricTensor_cont.mono (fun t ht =>
        ⟨(hTσ.trans (hση.trans hηc)).le.trans ht.1, ht.2⟩)
    obtain ⟨C, hC, hU⟩ :=
      exists_uniform_homogeneousNash_bound_of_collar_convergence_from_reference
        Φ L.space.metric L.flow (L.sourceSpacetimeConvergence hg)
        le_rfl hTσ hση hηc hc le_rfl (Subset.refl _) (Subset.refl _)
        (fun i => (hflow (L.subseq i)).metric_local_extension) hG
        (fun i => K (L.subseq i)) (fun i => hK (L.subseq i)) hQ hselected
    refine ⟨⟨C, hC⟩, Eventually.of_forall ?_⟩
    intro n t ht x hx
    have h := hU n t ht x hx
    change compactDataEvolution (g (L.subseq n)) (K (L.subseq n)) η
      (f (L.subseq n)) t (L.maps.map n x) ∈ Icc 0 C at h
    exact (abs_of_nonneg h.1).le.trans h.2
  have hbase := homogeneousNashEvolution_base_tendsto_zero_from_reference
    (X := Y) (subseq := L.subseq) le_rfl hTσ hση hη le_rfl
    (Subset.refl _) (Subset.refl _)
    (fun i => (hflow (L.subseq i)).metric_local_extension)
    (fun i => K (L.subseq i)) (fun i => hK (L.subseq i)) hselected
  exact L.compactDataEvolution_tendstoUniformlyOn_zero_of_bound hg K hK f hf hf0
    (hTσ.trans hση).le hηcut hcut hbound hbase

end RicciFlow.Pseudolocality.Compactness.ClosedPointedFlowLimit

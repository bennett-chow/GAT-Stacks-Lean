/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Regularity.CollarShiftedNashBound
import RicciFlow.Bamler.Entropy.HomogeneousEvolution
import RicciFlow.Bamler.Entropy.NashRicci
import RicciFlow.Bamler.Entropy.Signs
import RicciFlow.Geometry.Metric.WassersteinMoments
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Actual homogeneous entropy evolution on convergent collars

The exact Duhamel bound and completed collar entropy estimate provide one
local bound for all indices, including the finite prefix and terminal face.
Original-reference entropy convergence at the basepoint also forces the
homogeneous part to vanish there. Neither conclusion asserts original-reference
entropy propagation to other points.
-/

set_option autoImplicit false
noncomputable section

open Set Filter TopologicalSpace Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped ContDiff Topology

namespace RicciFlow.Bamler.Regularity

universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle
  PointedFlowData.topology PointedFlowData.charted PointedFlowData.smooth
  PointedFlowData.t2 PointedFlowData.sigmaCompact PointedFlowData.t2TangentBundle

variable {X : PointedFlowSeq.{u, uE, uH} I}
  {P : PointedRiemannianManifold.{u, uE, uH} I} {subseq : ℕ → ℕ}
  [PreconnectedSpace P.M] [∀ i, CompactSpace (X.term (subseq i)).M]
  [∀ i, PreconnectedSpace (X.term (subseq i)).M]

private local instance (i : ℕ) : MeasurableSpace (X.term (subseq i)).M :=
  borel (X.term (subseq i)).M
private local instance (i : ℕ) : BorelSpace (X.term (subseq i)).M := ⟨rfl⟩
private local instance (i : ℕ) : Nonempty (X.term (subseq i)).M :=
  ⟨(X.term (subseq i)).basepoint⟩
private local instance (i : ℕ) : ConnectedSpace (X.term (subseq i)).M := ⟨inferInstance⟩

/-- Actual collar geometry bounds the homogeneous evolution at every index,
using the same kernel, fixed positive entropy reference and later heat cutoff.
No global bound on the cutoff data or local solution bound is assumed. -/
theorem exists_uniform_homogeneousNash_bound_of_collar_convergence
    (Φ : PointedCGHMaps X P subseq) (R : SmoothRiemannianMetric I P.M)
    (G : ℝ → SmoothRiemannianMetric I P.M)
    (hc : SourceSpacetimeConvergenceData Φ (Φ.fixedReferenceMetricData R G))
    {a₀ b₀ σ η θ b : ℝ} (ha : a₀ ≤ 0) (hσ : 0 < σ) (hση : σ < η)
    (hηθ : η < θ) (hgap : θ < b) (hb : b ≤ b₀)
    (hslab : Icc a₀ b₀ ⊆ X.D.carrier) (hreg : Ioo a₀ b₀ ⊆ X.D.regular)
    (hg : ∀ i, MetricFamilyLocallySmoothOn (X.term (subseq i)).S.family.metric a₀ b₀)
    (hG : tensor0SFamilyContinuousOnSet (I := I) (M := P.M) 2 (Icc θ b)
      (fun t x => metricTensorField (G t) x))
    (kernel : ∀ i, KernelFunction (X.term (subseq i)).M)
    (hkernel : ∀ i, IsEvolvingHeatKernel (X.term (subseq i)).S.family.metric a₀ b₀ (kernel i))
    {K : Set P.M} (hK : IsCompact K)
    (hentropy : Tendsto (fun i => pointedNashEntropy (X.term (subseq i)).S.family.metric
      (kernel i) 0 b (X.term (subseq i)).basepoint) atTop (𝓝 0)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ t ∈ Icc θ b, ∀ p ∈ K,
      kernelEvolution (X.term (subseq i)).S.family.metric (kernel i) η
        (fun y => -pointedNashEntropy (X.term (subseq i)).S.family.metric (kernel i) σ η y)
        t (Φ.map i p) ∈ Icc 0 C := by
  obtain ⟨C, hC, hbound⟩ := exists_uniform_shiftedNash_bound_of_collar_convergence
    Φ R G hc ha hσ (hση.trans hηθ) hgap hb hslab hreg hg hG kernel hkernel hK hentropy
  refine ⟨C, hC, ?_⟩
  intro i t ht p hp
  have htb : t ≤ b₀ := ht.2.trans hb
  have he := homogeneousNashEvolution_mem_Icc (X.term (subseq i)).S
    (X.term (subseq i)).isSolution (hkernel i) (hg i) (ha.trans hσ.le)
    hση (hηθ.trans_le ht.1) htb
    (fun q hq => hreg ⟨hq.1, hq.2.trans_le htb⟩)
    (fun q hq => hslab ⟨hq.1, hq.2.trans htb⟩) (Φ.map i p)
  exact ⟨he.1, he.2.trans (neg_le_of_neg_le (hbound i t ht p hp).1)⟩

omit [∀ i, PreconnectedSpace (X.term (subseq i)).M] in
/-- Original-reference basepoint entropy convergence forces the actual
positive-reference homogeneous evolution to vanish at that same basepoint.
The reference is not changed in either displayed entropy expression. -/
theorem homogeneousNashEvolution_base_tendsto_zero
    {a₀ b₀ σ η b : ℝ} (ha : a₀ ≤ 0) (hσ : 0 < σ) (hση : σ < η)
    (hηb : η < b) (hb : b ≤ b₀)
    (hslab : Icc a₀ b₀ ⊆ X.D.carrier) (hreg : Ioo a₀ b₀ ⊆ X.D.regular)
    (hg : ∀ i, MetricFamilyLocallySmoothOn (X.term (subseq i)).S.family.metric a₀ b₀)
    (kernel : ∀ i, KernelFunction (X.term (subseq i)).M)
    (hkernel : ∀ i, IsEvolvingHeatKernel (X.term (subseq i)).S.family.metric a₀ b₀ (kernel i))
    (hentropy : Tendsto (fun i => pointedNashEntropy (X.term (subseq i)).S.family.metric
      (kernel i) 0 b (X.term (subseq i)).basepoint) atTop (𝓝 0)) :
    Tendsto (fun i => kernelEvolution (X.term (subseq i)).S.family.metric (kernel i) η
      (fun y => -pointedNashEntropy (X.term (subseq i)).S.family.metric (kernel i) σ η y)
      b (X.term (subseq i)).basepoint) atTop (𝓝 0) := by
  have he i := homogeneousNashEvolution_mem_Icc (X.term (subseq i)).S
    (X.term (subseq i)).isSolution (hkernel i) (hg i) (ha.trans hσ.le)
    hση hηb hb (fun q hq => hreg ⟨hq.1, hq.2.trans_le hb⟩)
    (fun q hq => hslab ⟨hq.1, hq.2.trans hb⟩) (X.term (subseq i)).basepoint
  have hupper i :
      -pointedNashEntropy (X.term (subseq i)).S.family.metric (kernel i) σ b
        (X.term (subseq i)).basepoint ≤
      -pointedNashEntropy (X.term (subseq i)).S.family.metric (kernel i) 0 b
        (X.term (subseq i)).basepoint := by
    have hm := pointedNashEntropy_antitoneOn_scale (X.term (subseq i)).S
      (X.term (subseq i)).isSolution (hkernel i) (hg i) hb
      (fun q hq => hreg ⟨hq.1, hq.2.trans_le hb⟩)
      (fun q hq => hslab ⟨hq.1, hq.2.trans hb⟩)
      (Nat.pos_of_ne_zero (NeZero.ne _)) (X.term (subseq i)).basepoint
    have hh := hm
      (show b - σ ∈ Ioc 0 (b - a₀) from ⟨sub_pos.mpr (hση.trans hηb), by linarith⟩)
      (show b ∈ Ioc 0 (b - a₀) from ⟨hσ.trans (hση.trans hηb), by linarith⟩)
      (show b - σ ≤ b by linarith)
    exact neg_le_neg (by simpa only [sub_self, sub_sub_cancel] using hh)
  exact squeeze_zero (fun i => (he i).1) (fun i => (he i).2.trans (hupper i))
    (by simpa only [neg_zero] using hentropy.neg)

end RicciFlow.Bamler.Regularity

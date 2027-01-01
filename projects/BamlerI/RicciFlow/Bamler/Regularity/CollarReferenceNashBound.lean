/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Regularity.CollarMomentConvergence
import RicciFlow.Bamler.Entropy.HomogeneousEvolution
import RicciFlow.Bamler.Entropy.NashRicci
import RicciFlow.Bamler.Entropy.Signs
import RicciFlow.Geometry.Metric.WassersteinMoments
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Collar Nash bounds from an arbitrary original reference

The actual original entropy reference may be any admitted `ρ < σ`.
Collar convergence supplies an all-index moment bound, and scalar evolution
from `ρ` supplies the lower bound at `σ`. The same supplied kernel and actual
time coordinates are retained throughout.

These are bounds for a fixed later reference `σ`. No uniformity as `σ` tends
to `ρ`, and no original-reference spatial entropy propagation, is asserted.
-/

set_option autoImplicit false
noncomputable section

open Set Filter TopologicalSpace Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped ContDiff Topology

namespace RicciFlow.Bamler.Regularity

universe u uP uE uH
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
  {P : PointedRiemannianManifold.{uP, uE, uH} I} {subseq : ℕ → ℕ}
  [PreconnectedSpace P.M] [∀ i, CompactSpace (X.term (subseq i)).M]
  [∀ i, PreconnectedSpace (X.term (subseq i)).M]

private local instance (i : ℕ) : MeasurableSpace (X.term (subseq i)).M :=
  borel (X.term (subseq i)).M
private local instance (i : ℕ) : BorelSpace (X.term (subseq i)).M := ⟨rfl⟩
private local instance (i : ℕ) : Nonempty (X.term (subseq i)).M :=
  ⟨(X.term (subseq i)).basepoint⟩
private local instance (i : ℕ) : ConnectedSpace (X.term (subseq i)).M := ⟨inferInstance⟩

omit [PreconnectedSpace P.M] in
/-- Actual kernel moments and a bounded-below original basepoint entropy
sequence bound the entropy at a fixed later reference. This comparison engine
uses the same full kernel and actual earlier-time metric. Geometry may produce
the moments independently on a shorter time window. -/
theorem exists_uniform_shiftedNash_bound_of_kernel_moments
    (Φ : PointedCGHMaps X P subseq)
    {a₀ b₀ ρ σ θ b : ℝ} (ha : a₀ ≤ ρ) (hρσ : ρ < σ) (hσθ : σ < θ)
    (hgap : θ < b) (hb : b ≤ b₀)
    (hslab : Icc a₀ b₀ ⊆ X.D.carrier) (hreg : Ioo a₀ b₀ ⊆ X.D.regular)
    (hg : ∀ i, MetricFamilyLocallySmoothOn (X.term (subseq i)).S.family.metric a₀ b₀)
    (kernel : ∀ i, KernelFunction (X.term (subseq i)).M)
    (hkernel : ∀ i, IsEvolvingHeatKernel (X.term (subseq i)).S.family.metric a₀ b₀ (kernel i))
    {K : Set P.M}
    (hbaseline : BddBelow (range (fun i =>
      pointedNashEntropy (X.term (subseq i)).S.family.metric
        (kernel i) ρ b (X.term (subseq i)).basepoint)))
    (hmoment : ∃ M₀ : ℝ, ∀ i, ∀ t (ht : t ∈ Icc θ b), ∀ p ∈ K,
      (∫ y, (riemannianEDistOf ((X.term (subseq i)).S.family.metric t)
        (Φ.map i p) y).toReal ^ 2
        ∂(conjugateKernelProbability (X.term (subseq i)).S.family.metric (kernel i)
          (hkernel i) (ha.trans ((hρσ.trans hσθ).le.trans ht.1)) ht.2 hb
          (X.term (subseq i)).basepoint : Measure (X.term (subseq i)).M)) ≤ M₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ t ∈ Icc θ b, ∀ p ∈ K,
      pointedNashEntropy (X.term (subseq i)).S.family.metric
        (kernel i) σ t (Φ.map i p) ∈ Icc (-C) 0 := by
  have hn : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  have hσb : σ < b := hσθ.trans hgap
  have has : a₀ ≤ σ := ha.trans hρσ.le
  obtain ⟨M₀, hm⟩ := hmoment
  obtain ⟨B, hB⟩ := hbaseline
  let L : ℝ := Real.sqrt ((Module.finrank ℝ E : ℝ) / (2 * (θ - σ)) +
    (Module.finrank ℝ E : ℝ) / (2 * (σ - ρ)))
  refine ⟨max 0 (-B) + L * Real.sqrt M₀,
    add_nonneg (le_max_left _ _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), ?_⟩
  intro i t ht p hp
  have hst : σ < t := hσθ.trans_le ht.1
  have htb : t ≤ b₀ := ht.2.trans hb
  have hscalar (y : (X.term (subseq i)).M) :
      -(Module.finrank ℝ E : ℝ) / (2 * (σ - ρ)) ≤
        metricScalarAt ((X.term (subseq i)).S.family.metric σ) y := by
    have hh := scalar_lower_bound_from_earlier_slice
      (X.term (subseq i)).S (X.term (subseq i)).isSolution hρσ
      (fun q hq => hslab ⟨ha.trans hq.1, hq.2.trans (hσb.le.trans hb)⟩)
      (fun q hq => hreg ⟨ha.trans_lt hq.1, hq.2.trans_le (hσb.le.trans hb)⟩) y
    simpa only using! hh.le
  have hbase :
      B ≤ pointedNashEntropy (X.term (subseq i)).S.family.metric
        (kernel i) σ b (X.term (subseq i)).basepoint := by
    have hmono := pointedNashEntropy_antitoneOn_scale (X.term (subseq i)).S
      (X.term (subseq i)).isSolution (hkernel i) (hg i) hb
      (fun q hq => hreg ⟨hq.1, hq.2.trans_le hb⟩)
      (fun q hq => hslab ⟨hq.1, hq.2.trans hb⟩) hn (X.term (subseq i)).basepoint
    have hh := hmono
      (show b - σ ∈ Ioc 0 (b - a₀) from ⟨sub_pos.mpr hσb, by linarith⟩)
      (show b - ρ ∈ Ioc 0 (b - a₀) from ⟨sub_pos.mpr (hρσ.trans hσb), by linarith⟩)
      (show b - σ ≤ b - ρ by linarith)
    exact (hB ⟨i, rfl⟩).trans (by simpa only [sub_sub_cancel] using hh)
  let μ : ProbabilityMeasure (X.term (subseq i)).M :=
    conjugateKernelProbability (X.term (subseq i)).S.family.metric (kernel i)
      (hkernel i) (has.trans hst.le) ht.2 hb (X.term (subseq i)).basepoint
  have hW :
      (riemannianWassersteinOne ((X.term (subseq i)).S.family.metric t) μ
        (Measure.dirac (Φ.map i p)).toProbabilityMeasure).toReal ≤ Real.sqrt M₀ := by
    rw [riemannianWassersteinOne_comm]
    exact (riemannianWassersteinOne_dirac_toReal_le_sqrt_secondMoment
      ((X.term (subseq i)).S.family.metric t) μ (Φ.map i p)).trans
      (Real.sqrt_le_sqrt (hm i t ht p hp))
  have hcoef :
      Real.sqrt ((Module.finrank ℝ E : ℝ) / (2 * (t - σ)) -
        (-(Module.finrank ℝ E : ℝ) / (2 * (σ - ρ)))) ≤ L := by
    dsimp only [L]
    apply Real.sqrt_le_sqrt
    have hh := div_le_div_of_nonneg_left
      (show (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) by positivity)
      (show 0 < 2 * (θ - σ) by linarith)
      (show 2 * (θ - σ) ≤ 2 * (t - σ) by linarith [ht.1])
    simpa only [neg_div, sub_neg_eq_add] using
      add_le_add hh (le_refl ((Module.finrank ℝ E : ℝ) / (2 * (σ - ρ))))
  have hcomp := pointedNashEntropy_comparison (X.term (subseq i)).S
    (X.term (subseq i)).isSolution (hkernel i) (hg i) hreg hslab
    has hst ht.2 le_rfl hb htb hn
    (-(Module.finrank ℝ E : ℝ) / (2 * (σ - ρ))) hscalar
    (X.term (subseq i)).basepoint (Φ.map i p)
  simp only [conjugateKernelProbability_self, div_self (sub_pos.mpr hst).ne',
    Real.log_one, mul_zero, add_zero] at hcomp
  change pointedNashEntropy (X.term (subseq i)).S.family.metric
      (kernel i) σ b (X.term (subseq i)).basepoint -
    pointedNashEntropy (X.term (subseq i)).S.family.metric
      (kernel i) σ t (Φ.map i p) ≤
    Real.sqrt ((Module.finrank ℝ E : ℝ) / (2 * (t - σ)) -
      (-(Module.finrank ℝ E : ℝ) / (2 * (σ - ρ)))) *
      (riemannianWassersteinOne ((X.term (subseq i)).S.family.metric t) μ
        (Measure.dirac (Φ.map i p)).toProbabilityMeasure).toReal at hcomp
  have hdiff := hcomp.trans (mul_le_mul hcoef hW ENNReal.toReal_nonneg (Real.sqrt_nonneg _))
  refine ⟨?_, ?_⟩
  · have hBB : -B ≤ max 0 (-B) := le_max_right _ _
    linarith only [hdiff, hbase, hBB]
  · have hh := pointedNashEntropy_nonpos (X.term (subseq i)).S
      (X.term (subseq i)).isSolution (hkernel i) (hg i) htb
      (fun q hq => hreg ⟨hq.1, hq.2.trans_le htb⟩)
      (fun q hq => hslab ⟨hq.1, hq.2.trans htb⟩)
      (show t - σ ∈ Ioc 0 (t - a₀) from ⟨sub_pos.mpr hst, by linarith⟩)
      (Φ.map i p)
    simpa only [sub_sub_cancel] using hh

/-- Original basepoint entropy convergence and actual collar geometry give
an all-index bound for Nash entropy with a fixed later reference `σ`.
The same supplied kernel, actual time-slice distances and volumes are used
throughout. No scalar, energy, moment or local entropy bound is an input. -/
theorem exists_uniform_shiftedNash_bound_of_collar_convergence_from_reference
    (Φ : PointedCGHMaps X P subseq) (R : SmoothRiemannianMetric I P.M)
    (G : ℝ → SmoothRiemannianMetric I P.M)
    (hc : SourceSpacetimeConvergenceData Φ (Φ.fixedReferenceMetricData R G))
    {a₀ b₀ ρ σ θ b : ℝ} (ha : a₀ ≤ ρ) (hρσ : ρ < σ) (hσθ : σ < θ)
    (hgap : θ < b) (hb : b ≤ b₀)
    (hslab : Icc a₀ b₀ ⊆ X.D.carrier) (hreg : Ioo a₀ b₀ ⊆ X.D.regular)
    (hg : ∀ i, MetricFamilyLocallySmoothOn (X.term (subseq i)).S.family.metric a₀ b₀)
    (hG : tensor0SFamilyContinuousOnSet (I := I) (M := P.M) 2 (Icc θ b)
      (fun t x => metricTensorField (G t) x))
    (kernel : ∀ i, KernelFunction (X.term (subseq i)).M)
    (hkernel : ∀ i, IsEvolvingHeatKernel (X.term (subseq i)).S.family.metric a₀ b₀ (kernel i))
    {K : Set P.M} (hK : IsCompact K)
    (hentropy : Tendsto (fun i => pointedNashEntropy (X.term (subseq i)).S.family.metric
      (kernel i) ρ b (X.term (subseq i)).basepoint) atTop (𝓝 0)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ t ∈ Icc θ b, ∀ p ∈ K,
      pointedNashEntropy (X.term (subseq i)).S.family.metric
        (kernel i) σ t (Φ.map i p) ∈ Icc (-C) 0 := by
  obtain ⟨M₀, _, hm⟩ := exists_uniform_kernel_secondMoment_bound_of_collar_convergence
    Φ R G hc hgap (ha.trans (hρσ.trans hσθ).le) hb hslab hreg hg hG
      kernel hkernel hK
  exact exists_uniform_shiftedNash_bound_of_kernel_moments Φ ha hρσ hσθ hgap hb
    hslab hreg hg kernel hkernel hentropy.bddBelow_range ⟨M₀, hm⟩

/-- Actual collar geometry bounds the homogeneous evolution at every index,
using the same kernel, fixed later entropy reference and later heat cutoff.
No global bound on the cutoff data or local solution bound is assumed. -/
theorem exists_uniform_homogeneousNash_bound_of_collar_convergence_from_reference
    (Φ : PointedCGHMaps X P subseq) (R : SmoothRiemannianMetric I P.M)
    (G : ℝ → SmoothRiemannianMetric I P.M)
    (hc : SourceSpacetimeConvergenceData Φ (Φ.fixedReferenceMetricData R G))
    {a₀ b₀ ρ σ η θ b : ℝ} (ha : a₀ ≤ ρ) (hρσ : ρ < σ) (hση : σ < η)
    (hηθ : η < θ) (hgap : θ < b) (hb : b ≤ b₀)
    (hslab : Icc a₀ b₀ ⊆ X.D.carrier) (hreg : Ioo a₀ b₀ ⊆ X.D.regular)
    (hg : ∀ i, MetricFamilyLocallySmoothOn (X.term (subseq i)).S.family.metric a₀ b₀)
    (hG : tensor0SFamilyContinuousOnSet (I := I) (M := P.M) 2 (Icc θ b)
      (fun t x => metricTensorField (G t) x))
    (kernel : ∀ i, KernelFunction (X.term (subseq i)).M)
    (hkernel : ∀ i, IsEvolvingHeatKernel (X.term (subseq i)).S.family.metric a₀ b₀ (kernel i))
    {K : Set P.M} (hK : IsCompact K)
    (hentropy : Tendsto (fun i => pointedNashEntropy (X.term (subseq i)).S.family.metric
      (kernel i) ρ b (X.term (subseq i)).basepoint) atTop (𝓝 0)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ t ∈ Icc θ b, ∀ p ∈ K,
      kernelEvolution (X.term (subseq i)).S.family.metric (kernel i) η
        (fun y => -pointedNashEntropy (X.term (subseq i)).S.family.metric (kernel i) σ η y)
        t (Φ.map i p) ∈ Icc 0 C := by
  obtain ⟨C, hC, hbound⟩ := exists_uniform_shiftedNash_bound_of_collar_convergence_from_reference
    Φ R G hc ha hρσ (hση.trans hηθ) hgap hb hslab hreg hg hG kernel hkernel hK hentropy
  refine ⟨C, hC, ?_⟩
  intro i t ht p hp
  have htb : t ≤ b₀ := ht.2.trans hb
  have he := homogeneousNashEvolution_mem_Icc (X.term (subseq i)).S
    (X.term (subseq i)).isSolution (hkernel i) (hg i) (ha.trans hρσ.le)
    hση (hηθ.trans_le ht.1) htb
    (fun q hq => hreg ⟨hq.1, hq.2.trans_le htb⟩)
    (fun q hq => hslab ⟨hq.1, hq.2.trans htb⟩) (Φ.map i p)
  exact ⟨he.1, he.2.trans (neg_le_of_neg_le (hbound i t ht p hp).1)⟩

omit [∀ i, PreconnectedSpace (X.term (subseq i)).M] in
/-- Original-reference basepoint entropy convergence forces the actual
later-reference homogeneous evolution to vanish at that same basepoint.
The input retains reference `ρ`, and the evolution data retain reference `σ`. -/
theorem homogeneousNashEvolution_base_tendsto_zero_from_reference
    {a₀ b₀ ρ σ η b : ℝ} (ha : a₀ ≤ ρ) (hρσ : ρ < σ) (hση : σ < η)
    (hηb : η < b) (hb : b ≤ b₀)
    (hslab : Icc a₀ b₀ ⊆ X.D.carrier) (hreg : Ioo a₀ b₀ ⊆ X.D.regular)
    (hg : ∀ i, MetricFamilyLocallySmoothOn (X.term (subseq i)).S.family.metric a₀ b₀)
    (kernel : ∀ i, KernelFunction (X.term (subseq i)).M)
    (hkernel : ∀ i, IsEvolvingHeatKernel (X.term (subseq i)).S.family.metric a₀ b₀ (kernel i))
    (hentropy : Tendsto (fun i => pointedNashEntropy (X.term (subseq i)).S.family.metric
      (kernel i) ρ b (X.term (subseq i)).basepoint) atTop (𝓝 0)) :
    Tendsto (fun i => kernelEvolution (X.term (subseq i)).S.family.metric (kernel i) η
      (fun y => -pointedNashEntropy (X.term (subseq i)).S.family.metric (kernel i) σ η y)
      b (X.term (subseq i)).basepoint) atTop (𝓝 0) := by
  have he i := homogeneousNashEvolution_mem_Icc (X.term (subseq i)).S
    (X.term (subseq i)).isSolution (hkernel i) (hg i) (ha.trans hρσ.le)
    hση hηb hb (fun q hq => hreg ⟨hq.1, hq.2.trans_le hb⟩)
    (fun q hq => hslab ⟨hq.1, hq.2.trans hb⟩) (X.term (subseq i)).basepoint
  have hupper i :
      -pointedNashEntropy (X.term (subseq i)).S.family.metric (kernel i) σ b
        (X.term (subseq i)).basepoint ≤
      -pointedNashEntropy (X.term (subseq i)).S.family.metric (kernel i) ρ b
        (X.term (subseq i)).basepoint := by
    have hm := pointedNashEntropy_antitoneOn_scale (X.term (subseq i)).S
      (X.term (subseq i)).isSolution (hkernel i) (hg i) hb
      (fun q hq => hreg ⟨hq.1, hq.2.trans_le hb⟩)
      (fun q hq => hslab ⟨hq.1, hq.2.trans hb⟩)
      (Nat.pos_of_ne_zero (NeZero.ne _)) (X.term (subseq i)).basepoint
    have hh := hm
      (show b - σ ∈ Ioc 0 (b - a₀) from ⟨sub_pos.mpr (hση.trans hηb), by linarith⟩)
      (show b - ρ ∈ Ioc 0 (b - a₀) from
        ⟨sub_pos.mpr (hρσ.trans (hση.trans hηb)), by linarith⟩)
      (show b - σ ≤ b - ρ by linarith)
    exact neg_le_neg (by simpa only [sub_sub_cancel] using hh)
  exact squeeze_zero (fun i => (he i).1) (fun i => (he i).2.trans (hupper i))
    (by simpa only [neg_zero] using hentropy.neg)

end RicciFlow.Bamler.Regularity

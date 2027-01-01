/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Compactness.Pointed.FlowMaps
import DifferentialGeometry.Geometry.Curvature.DimensionOne.Flat
import RicciFlow.Bamler.Entropy.NashRicci
import RicciFlow.Bamler.Entropy.Signs
import RicciFlow.Geometry.Metric.WassersteinMoments
import RicciFlow.Analysis.Heat.Evolving.TransportDistance

/-!
# Nash bounds with the original reference retained

A uniform scalar lower bound at the original reference and actual terminal
kernel moments control the entropy on a closed later cylinder. The comparison
uses the original full kernel and Riemannian volume, even when the moment
producer uses geometry only on a later slab. Dimension one produces the scalar
bound from curvature algebra. These are bounds, not entropy convergence.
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
  [∀ i, CompactSpace (X.term (subseq i)).M]
  [∀ i, PreconnectedSpace (X.term (subseq i)).M]

private local instance (i : ℕ) : MeasurableSpace (X.term (subseq i)).M :=
  borel (X.term (subseq i)).M
private local instance (i : ℕ) : BorelSpace (X.term (subseq i)).M := ⟨rfl⟩
private local instance (i : ℕ) : Nonempty (X.term (subseq i)).M :=
  ⟨(X.term (subseq i)).basepoint⟩
private local instance (i : ℕ) : ConnectedSpace (X.term (subseq i)).M := ⟨inferInstance⟩

/-- A scalar lower bound at the original reference and actual terminal kernel
moments bound the entropy with that same reference, including the terminal
face. The geometric producer of the moments may use a shorter later slab. -/
theorem exists_uniform_originalNash_bound_of_kernel_moments
    (Φ : PointedCGHMaps X P subseq)
    {a₀ b₀ ρ θ b : ℝ} (ha : a₀ ≤ ρ) (hρθ : ρ < θ)
    (hb : b ≤ b₀)
    (hslab : Icc a₀ b₀ ⊆ X.D.carrier) (hreg : Ioo a₀ b₀ ⊆ X.D.regular)
    (hg : ∀ i, MetricFamilyLocallySmoothOn (X.term (subseq i)).S.family.metric a₀ b₀)
    (kernel : ∀ i, KernelFunction (X.term (subseq i)).M)
    (hkernel : ∀ i, IsEvolvingHeatKernel (X.term (subseq i)).S.family.metric a₀ b₀ (kernel i))
    (Rmin : ℝ)
    (hscalar : ∀ i y, Rmin ≤ metricScalarAt
      ((X.term (subseq i)).S.family.metric ρ) y)
    {K : Set P.M}
    (hbaseline : BddBelow (range (fun i =>
      pointedNashEntropy (X.term (subseq i)).S.family.metric
        (kernel i) ρ b (X.term (subseq i)).basepoint)))
    (hmoment : ∃ M₀ : ℝ, ∀ i, ∀ t (ht : t ∈ Icc θ b), ∀ p ∈ K,
      (∫ y, (riemannianEDistOf ((X.term (subseq i)).S.family.metric t)
        (Φ.map i p) y).toReal ^ 2
        ∂(conjugateKernelProbability (X.term (subseq i)).S.family.metric (kernel i)
          (hkernel i) (ha.trans (hρθ.le.trans ht.1)) ht.2 hb
          (X.term (subseq i)).basepoint : Measure (X.term (subseq i)).M)) ≤ M₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ t ∈ Icc θ b, ∀ p ∈ K,
      pointedNashEntropy (X.term (subseq i)).S.family.metric
        (kernel i) ρ t (Φ.map i p) ∈ Icc (-C) 0 := by
  have hn : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  obtain ⟨M₀, hm⟩ := hmoment
  obtain ⟨B, hB⟩ := hbaseline
  let L : ℝ := Real.sqrt ((Module.finrank ℝ E : ℝ) / (2 * (θ - ρ)) - Rmin)
  refine ⟨max 0 (-B) + L * Real.sqrt M₀,
    add_nonneg (le_max_left _ _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), ?_⟩
  intro i t ht p hp
  have hst : ρ < t := hρθ.trans_le ht.1
  have htb : t ≤ b₀ := ht.2.trans hb
  have hbase :
      B ≤ pointedNashEntropy (X.term (subseq i)).S.family.metric
        (kernel i) ρ b (X.term (subseq i)).basepoint := hB ⟨i, rfl⟩
  let μ : ProbabilityMeasure (X.term (subseq i)).M :=
    conjugateKernelProbability (X.term (subseq i)).S.family.metric (kernel i)
      (hkernel i) (ha.trans hst.le) ht.2 hb (X.term (subseq i)).basepoint
  have hW :
      (riemannianWassersteinOne ((X.term (subseq i)).S.family.metric t) μ
        (Measure.dirac (Φ.map i p)).toProbabilityMeasure).toReal ≤ Real.sqrt M₀ := by
    rw [riemannianWassersteinOne_comm]
    exact (riemannianWassersteinOne_dirac_toReal_le_sqrt_secondMoment
      ((X.term (subseq i)).S.family.metric t) μ (Φ.map i p)).trans
      (Real.sqrt_le_sqrt (hm i t ht p hp))
  have hcoef :
      Real.sqrt ((Module.finrank ℝ E : ℝ) / (2 * (t - ρ)) - Rmin) ≤ L := by
    dsimp only [L]
    apply Real.sqrt_le_sqrt
    have hh := div_le_div_of_nonneg_left
      (show (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) by positivity)
      (show 0 < 2 * (θ - ρ) by linarith)
      (show 2 * (θ - ρ) ≤ 2 * (t - ρ) by linarith [ht.1])
    exact sub_le_sub_right hh Rmin
  have hcomp := pointedNashEntropy_comparison (X.term (subseq i)).S
    (X.term (subseq i)).isSolution (hkernel i) (hg i) hreg hslab
    ha hst ht.2 le_rfl hb htb hn Rmin (hscalar i)
    (X.term (subseq i)).basepoint (Φ.map i p)
  simp only [conjugateKernelProbability_self, div_self (sub_pos.mpr hst).ne',
    Real.log_one, mul_zero, add_zero] at hcomp
  change pointedNashEntropy (X.term (subseq i)).S.family.metric
      (kernel i) ρ b (X.term (subseq i)).basepoint -
    pointedNashEntropy (X.term (subseq i)).S.family.metric
      (kernel i) ρ t (Φ.map i p) ≤
    Real.sqrt ((Module.finrank ℝ E : ℝ) / (2 * (t - ρ)) - Rmin) *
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
      (show t - ρ ∈ Ioc 0 (t - a₀) from ⟨sub_pos.mpr hst, by linarith⟩)
      (Φ.map i p)
    simpa only [sub_sub_cancel] using hh

/-- Dimension one supplies the original scalar lower bound geometrically;
no scalar estimate or local entropy bound is a premise. -/
theorem exists_uniform_originalNash_bound_of_kernel_moments_of_finrank_eq_one
    (Φ : PointedCGHMaps X P subseq)
    {a₀ b₀ ρ θ b : ℝ} (ha : a₀ ≤ ρ) (hρθ : ρ < θ)
    (hb : b ≤ b₀)
    (hslab : Icc a₀ b₀ ⊆ X.D.carrier) (hreg : Ioo a₀ b₀ ⊆ X.D.regular)
    (hg : ∀ i, MetricFamilyLocallySmoothOn (X.term (subseq i)).S.family.metric a₀ b₀)
    (kernel : ∀ i, KernelFunction (X.term (subseq i)).M)
    (hkernel : ∀ i, IsEvolvingHeatKernel (X.term (subseq i)).S.family.metric a₀ b₀ (kernel i))
    (hdim : Module.finrank ℝ E = 1)
    {K : Set P.M}
    (hbaseline : BddBelow (range (fun i =>
      pointedNashEntropy (X.term (subseq i)).S.family.metric
        (kernel i) ρ b (X.term (subseq i)).basepoint)))
    (hmoment : ∃ M₀ : ℝ, ∀ i, ∀ t (ht : t ∈ Icc θ b), ∀ p ∈ K,
      (∫ y, (riemannianEDistOf ((X.term (subseq i)).S.family.metric t)
        (Φ.map i p) y).toReal ^ 2
        ∂(conjugateKernelProbability (X.term (subseq i)).S.family.metric (kernel i)
          (hkernel i) (ha.trans (hρθ.le.trans ht.1)) ht.2 hb
          (X.term (subseq i)).basepoint : Measure (X.term (subseq i)).M)) ≤ M₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ t ∈ Icc θ b, ∀ p ∈ K,
      pointedNashEntropy (X.term (subseq i)).S.family.metric
        (kernel i) ρ t (Φ.map i p) ∈ Icc (-C) 0 := by
  apply exists_uniform_originalNash_bound_of_kernel_moments Φ ha hρθ hb
    hslab hreg hg kernel hkernel 0 ?_ hbaseline hmoment
  intro i y
  exact (metricScalarAt_eq_zero_of_finrank_le_one
    ((X.term (subseq i)).S.family.metric ρ) hdim.le y).ge

end RicciFlow.Bamler.Regularity

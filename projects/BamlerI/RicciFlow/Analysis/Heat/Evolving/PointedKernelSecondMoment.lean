/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Compactness.Pointed.WeightedMomentLimit
import RicciFlow.Pseudolocality.Compactness.PointedSliceConvergence
import RicciFlow.Analysis.Heat.Evolving.PointedKernelMoments

/-!
# Second-moment budgets for the same pointed kernel limit

The actual earlier-slice distance and volume transfer an eventual source
budget to the given limit of the original kernels. This is a transfer theorem;
source curvature produces its moment input in the separate scale estimate.
No new kernel, map, density or subsequence is selected.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlow.Pseudolocality.Compactness.ClosedPointedFlowLimit

universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle
private local instance (P : PointedRiemannianManifold I) : MeasurableSpace P.M := borel P.M
private local instance (P : PointedRiemannianManifold I) : BorelSpace P.M := ⟨rfl⟩

/-- An eventual actual source second-moment bound passes to the extended
nonnegative moment of the SAME density limit. Compactness of the source
makes its real integrals genuinely integrable; the noncompact limit is
never interpreted through a totalized ordinary integral. -/
theorem kernel_limit_secondMoment_le
    {X : PointedRiemannianSeq.{u, uE, uH} I}
    [∀ i, CompactSpace (X.obj i).M] [∀ i, PreconnectedSpace (X.obj i).M]
    {g : ∀ i, ℝ → SmoothRiemannianMetric I (X.obj i).M}
    {T : ℝ} {hT : 0 < T} (L : ClosedPointedFlowLimit X g T hT)
    (K : ∀ i, KernelFunction (X.obj i).M)
    (hK : ∀ i, IsEvolvingHeatKernel (g i) (-T) 0 (K i))
    {phi : ℕ → ℕ} (hphi : StrictMono phi) {v : ℝ × L.space.M → ℝ}
    (hv : ContinuousOn v (Ioo 0 T ×ˢ univ))
    (hconv : ∀ Q, Q ⊆ Ioo 0 T ×ˢ univ → IsCompact Q → TendstoUniformlyOn
      (fun n z => K (L.subseq (phi n)) (X.obj (L.subseq (phi n))).basepoint 0
        (L.maps.map (phi n) z.2) (-z.1)) v atTop Q)
    {tau : ℝ} (htau : tau ∈ Ioo 0 T) {B : ℝ}
    (hmoment : ∀ᶠ i in atTop,
      (∫ y, (riemannianEDistOf (g (L.subseq (phi i)) (-tau))
        (X.obj (L.subseq (phi i))).basepoint y).toReal ^ 2
        ∂conjugateKernelMeasure (g (L.subseq (phi i))) (K (L.subseq (phi i))) 0
          (X.obj (L.subseq (phi i))).basepoint (-tau)) ≤ B) :
    (∫⁻ y, riemannianEDistOf (L.flow (-tau)) L.space.basepoint y ^ 2 *
      ENNReal.ofReal (v (tau, y))
        ∂riemannianVolumeMeasure I L.space.M (L.flow (-tau))) ≤ ENNReal.ofReal B := by
  let : ConnectedSpace L.space.M := L.connected
  have ht : -tau ∈ Icc (-T) 0 := ⟨by linarith [htau.2], by linarith [htau.1]⟩
  have hgap : -tau < 0 := neg_lt_zero.mpr htau.1
  let Phi := L.sliceMaps (-tau) phi hphi
  obtain ⟨C, hC, _⟩ := L.exists_slice_metric_convergence ht phi hphi
  have hcomplete : MetricComplete
      ({ L.space with metric := L.flow (-tau) } : PointedRiemannianManifold I) :=
    (L.slice_complete (-tau) ht).complete
  let fs : ∀ i, (X.obj i).M → ℝ≥0∞ := fun i y =>
    ENNReal.ofReal (K i (X.obj i).basepoint 0 y (-tau))
  have hmeas (i : ℕ) : Measurable (fs i) :=
    (((hK i).smooth.contMDiff_spatial ht.1 hgap le_rfl).continuous.comp
      (continuous_const.prodMk continuous_id)).measurable.ennreal_ofReal
  have hbound (A : Set L.space.M) (hA : IsCompact A) :
      ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ᶠ i in atTop, ∀ x ∈ A,
        fs (L.subseq (phi i)) (Phi.map i x) ≤ D := by
    let Q : Set (ℝ × L.space.M) := {tau} ×ˢ A
    have hQ : IsCompact Q := isCompact_singleton.prod hA
    have hQsub : Q ⊆ Ioo 0 T ×ˢ univ := by
      rintro ⟨s, x⟩ ⟨hs, _⟩
      rcases mem_singleton_iff.mp hs with rfl
      exact ⟨htau, mem_univ x⟩
    obtain ⟨D, hD⟩ := hQ.bddAbove_image (hv.mono hQsub)
    refine ⟨ENNReal.ofReal (D + 1), ENNReal.ofReal_ne_top, ?_⟩
    have he := (Metric.tendstoUniformlyOn_iff.mp (hconv Q hQsub hQ)) 1 zero_lt_one
    filter_upwards [he] with i hi
    intro x hx
    have hz : (tau, x) ∈ Q := ⟨mem_singleton tau, hx⟩
    have hb : v (tau, x) ≤ D := hD ⟨(tau, x), hz, rfl⟩
    have hh := hi (tau, x) hz
    rw [Real.dist_eq] at hh
    apply ENNReal.ofReal_le_ofReal
    have ha := (abs_lt.mp hh).1
    change K (L.subseq (phi i)) (X.obj (L.subseq (phi i))).basepoint 0
      (L.maps.map (phi i) x) (-tau) ≤ D + 1
    linarith
  have hlim (x : L.space.M) :
      Tendsto (fun i => fs (L.subseq (phi i)) (Phi.map i x)) atTop
        (𝓝 (ENNReal.ofReal (v (tau, x)))) := by
    have hs : {(tau, x)} ⊆ Ioo 0 T ×ˢ univ := singleton_subset_iff.mpr ⟨htau, mem_univ x⟩
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((hconv {(tau, x)} hs isCompact_singleton).tendsto_at (mem_singleton (tau, x)))
  apply Phi.lintegral_distance_sq_mul_le_of_eventually C hC hcomplete fs hmeas hbound hlim
  filter_upwards [hmoment] with i hi
  let j := L.subseq (phi i)
  let O := (X.obj j).basepoint
  let mu := conjugateKernelProbability (g j) (K j) (hK j) ht.1 ht.2 le_rfl O
  let : PseudoMetricSpace (X.obj j).M := (g j (-tau)).toPseudoMetricSpace
  let : MetricSpace (X.obj j).M := MetricSpace.ofT0PseudoMetricSpace (X.obj j).M
  have hint : Integrable (fun y : (X.obj j).M => dist O y ^ 2) (mu : Measure _) :=
    ((continuous_const.dist continuous_id).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have heq : ENNReal.ofReal (∫ y, dist O y ^ 2 ∂(mu : Measure _)) =
      ∫⁻ y, edist O y ^ 2 ∂(mu : Measure _) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun y => sq_nonneg _)]
    apply lintegral_congr
    intro y
    rw [ENNReal.ofReal_pow dist_nonneg, ← edist_dist]
  have hle := ENNReal.ofReal_le_ofReal hi
  change ENNReal.ofReal (∫ y, dist O y ^ 2 ∂(mu : Measure _)) ≤ ENNReal.ofReal B at hle
  rw [heq] at hle
  change (∫⁻ y, riemannianEDistOf (g j (-tau)) O y ^ 2
    ∂conjugateKernelMeasure (g j) (K j) 0 O (-tau)) ≤ ENNReal.ofReal B at hle
  have hdmeas : Measurable (fun y => riemannianEDistOf (g j (-tau)) O y ^ 2) :=
    (Geometry.Riemannian.continuous_riemannianEDist _ _).measurable.pow_const 2
  rw [conjugateKernelMeasure_of_lt _ _ hgap,
    lintegral_withDensity_eq_lintegral_mul _ (hmeas j) hdmeas] at hle
  simpa only [sliceVolume, Pi.mul_apply, mul_comm] using hle

end RicciFlow.Pseudolocality.Compactness.ClosedPointedFlowLimit

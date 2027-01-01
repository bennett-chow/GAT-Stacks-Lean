/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.PointedKernelMoments
import RicciFlow.Geometry.Metric.SecondMomentTails
import RicciFlow.Pseudolocality.Compactness.PointedSliceConvergence
import RicciFlow.Analysis.Heat.Evolving.TerminalDensityConsumer
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Volume

/-!
# Preservation of mass for the same pointed kernel limit

Actual collar moments give tails in the earlier source metrics. Slice
convergence through the original maps and completeness of that limit
slice then pass unit mass to the given continuous kernel limit.
No new subsequence, density or geometric limit is chosen.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlow.Pseudolocality.Compactness

universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
private local instance (P : PointedRiemannianManifold I) : MeasurableSpace P.M := borel P.M
private local instance (P : PointedRiemannianManifold I) : BorelSpace P.M := ⟨rfl⟩

namespace ClosedPointedFlowLimit

/-- The given continuous limit of the original conjugate kernels has mass
one at every strictly interior backward time. Actual smooth Ricci geometry
produces the moment and tail estimates; the caller supplies no limit mass,
tightness, curvature bound or source function bound. -/
theorem kernel_limit_mass_eq_one
    {X : PointedRiemannianSeq.{u, uE, uH} I}
    [∀ i, CompactSpace (X.obj i).M] [∀ i, PreconnectedSpace (X.obj i).M]
    {g : ∀ i, ℝ → SmoothRiemannianMetric I (X.obj i).M}
    {T : ℝ} {hT : 0 < T} (L : ClosedPointedFlowLimit X g T hT)
    (hflow : ∀ i, RicciFlow.Geometry.Flow.IsRicciFlowOn (g i) (Icc (-T) 0))
    (K : ∀ i, KernelFunction (X.obj i).M)
    (hK : ∀ i, IsEvolvingHeatKernel (g i) (-T) 0 (K i))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {v : ℝ × L.space.M → ℝ}
    (hv : ContinuousOn v (Ioo 0 T ×ˢ univ))
    (hconv : ∀ Q, Q ⊆ Ioo 0 T ×ˢ univ → IsCompact Q → TendstoUniformlyOn
      (fun n z => K (L.subseq (φ n)) (X.obj (L.subseq (φ n))).basepoint 0
        (L.maps.map (φ n) z.2) (-z.1)) v atTop Q) :
    ∀ τ ∈ Ioo 0 T,
      ∫⁻ y, ENNReal.ofReal (v (τ, y))
        ∂riemannianVolumeMeasure I L.space.M (L.flow (-τ)) = 1 := by
  intro τ hτ
  have ht : -τ ∈ Icc (-T) 0 := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hgap : -τ < 0 := neg_lt_zero.mpr hτ.1
  let Φ := L.sliceMaps (-τ) φ hφ
  obtain ⟨D, hD, _⟩ := L.exists_slice_metric_convergence ht φ hφ
  have hcomplete : MetricComplete
      ({ L.space with metric := L.flow (-τ) } : PointedRiemannianManifold I) :=
    (L.slice_complete (-τ) ht).complete
  let fs : ∀ i, (X.obj i).M → ℝ≥0∞ := fun i y =>
    ENNReal.ofReal (K i (X.obj i).basepoint 0 y (-τ))
  have hmeas (i : ℕ) : Measurable (fs i) :=
    (((hK i).smooth.contMDiff_spatial ht.1 hgap le_rfl).continuous.comp
      (continuous_const.prodMk continuous_id)).measurable.ennreal_ofReal
  have hbound (A : Set L.space.M) (hA : IsCompact A) :
      ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ᶠ i in atTop, ∀ x ∈ A,
        fs (L.subseq (φ i)) (Φ.map i x) ≤ B := by
    let Q : Set (ℝ × L.space.M) := {τ} ×ˢ A
    have hQ : IsCompact Q := isCompact_singleton.prod hA
    have hQsub : Q ⊆ Ioo 0 T ×ˢ univ := by
      rintro ⟨s, x⟩ ⟨hs, _⟩
      rcases mem_singleton_iff.mp hs with rfl
      exact ⟨hτ, mem_univ x⟩
    obtain ⟨B, hB⟩ := hQ.bddAbove_image (hv.mono hQsub)
    refine ⟨ENNReal.ofReal (B + 1), ENNReal.ofReal_ne_top, ?_⟩
    have he := (Metric.tendstoUniformlyOn_iff.mp (hconv Q hQsub hQ)) 1 zero_lt_one
    filter_upwards [he] with i hi
    intro x hx
    have hz : (τ, x) ∈ Q := ⟨mem_singleton τ, hx⟩
    have hb : v (τ, x) ≤ B := hB ⟨(τ, x), hz, rfl⟩
    have hh := hi (τ, x) hz
    rw [Real.dist_eq] at hh
    apply ENNReal.ofReal_le_ofReal
    have ha := (abs_lt.mp hh).1
    change K (L.subseq (φ i)) (X.obj (L.subseq (φ i))).basepoint 0
      (L.maps.map (φ i) x) (-τ) ≤ B + 1
    linarith
  have hlim (x : L.space.M) :
      Tendsto (fun i => fs (L.subseq (φ i)) (Φ.map i x)) atTop
        (𝓝 (ENNReal.ofReal (v (τ, x)))) := by
    have hs : {(τ, x)} ⊆ Ioo 0 T ×ˢ univ :=
      singleton_subset_iff.mpr ⟨hτ, mem_univ x⟩
    have hh := (hconv {(τ, x)} hs isCompact_singleton).tendsto_at (mem_singleton (τ, x))
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hh
  have hmass (i : ℕ) :
      ∫⁻ y, fs i y ∂riemannianVolumeMeasure I (X.obj i).M (g i (-τ)) = 1 := by
    have hh := RicciFlow.Analysis.Heat.Evolving.Pseudolocality.lintegral_terminalDensity_eq_one
      (hK i) le_rfl
      (show τ ∈ Ioc 0 (0 - -T) from ⟨hτ.1, by simpa using hτ.2.le⟩)
      (X.obj i).basepoint
    simpa only [fs, RicciFlow.Analysis.Heat.Evolving.Pseudolocality.terminalDensity,
      zero_sub] using hh
  have htotal : Tendsto
      (fun i => ∫⁻ y, fs (L.subseq (φ i)) y
        ∂riemannianVolumeMeasure I (X.obj (L.subseq (φ i))).M (g (L.subseq (φ i)) (-τ)))
      atTop (𝓝 (1 : ℝ≥0∞)) := by
    simpa only [hmass] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ≥0∞))
      atTop (𝓝 1))
  have htight : ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ, ∀ᶠ i in atTop,
      ∫⁻ y in (riemannianBallOf (g (L.subseq (φ i)) (-τ))
        (X.obj (L.subseq (φ i))).basepoint R)ᶜ,
        fs (L.subseq (φ i)) y
        ∂riemannianVolumeMeasure I (X.obj (L.subseq (φ i))).M
          (g (L.subseq (φ i)) (-τ)) ≤ ε := by
    obtain ⟨C, hC, hm⟩ := L.exists_uniform_kernel_secondMoment_bound hflow K hK
    let μ (i : ℕ) := conjugateKernelProbability (g (L.subseq (φ i))) (K (L.subseq (φ i)))
      (hK (L.subseq (φ i))) ht.1 ht.2 le_rfl (X.obj (L.subseq (φ i))).basepoint
    have hm' : ∀ᶠ i in atTop,
        (∫ y, (riemannianEDistOf (g (L.subseq (φ i)) (-τ))
          (X.obj (L.subseq (φ i))).basepoint y).toReal ^ 2 ∂(μ i : Measure _)) ≤ C :=
      Eventually.of_forall fun i => hm (φ i) (-τ) ht
    intro ε hε
    obtain ⟨R, _, hR⟩ := exists_eventual_riemannian_ball_tail_of_secondMoment_le
      (fun i => g (L.subseq (φ i)) (-τ)) μ
      (fun i => (X.obj (L.subseq (φ i))).basepoint) hC hm' ε hε
    refine ⟨R, ?_⟩
    filter_upwards [hR] with i hi
    have hball : MeasurableSet (riemannianBallOf (g (L.subseq (φ i)) (-τ))
        (X.obj (L.subseq (φ i))).basepoint R) :=
      (isOpen_lt (Geometry.Riemannian.continuous_riemannianEDist _ _)
        continuous_const).measurableSet
    change (conjugateKernelMeasure (g (L.subseq (φ i))) (K (L.subseq (φ i)))
      0 (X.obj (L.subseq (φ i))).basepoint (-τ)) _ ≤ ε at hi
    rw [conjugateKernelMeasure_of_lt _ _ hgap, withDensity_apply _ hball.compl] at hi
    exact hi
  exact Φ.lintegral_eq_of_tendsto_of_tightness D hD hcomplete fs hmeas
    hbound hlim htotal htight

end ClosedPointedFlowLimit
end RicciFlow.Pseudolocality.Compactness

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.MinimalConjugateMovingTraceDensity
import RicciFlow.VolumeDichotomy.ConjugateCompactPairing

/-! # The compact source and initial data have the correct values at the kernel pole -/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Integral.Measure RicciFlow.Geometry
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Integrate on the true strict-past rows and insert the terminal pole
value of the moving test. The original measure at the terminal time is free. -/
def positiveSourcePolePairing (h : ℝ) (p : M) (ν : ℝ → Measure M) (V : ℝ → M → ℝ) (t : ℝ) : ℝ :=
  if t = h then V h p else ∫ x, V t x ∂ν t

theorem IsMinimalConjugateDensity.continuousOn_positiveSourcePolePairing
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {l a h : ℝ} {p : M} {ν : ℝ → Measure M}
    {k : ℝ → M → ℝ} (H : IsMinimalConjugateDensity G l h p ν k)
    (hla : l < a) (hah : a < h) (hflow : IsRicciFlowOn G (Icc a h))
    (hm : ∀ t ∈ Ioo l h, ν t univ ≤ 1) {V : ℝ → M → ℝ}
    (hc : ContinuousOn (uncurry V) (Icc a h ×ˢ univ))
    {K : Set M} (hK : IsCompact K) (hz : ∀ t ∈ Icc a h, ∀ x ∉ K, V t x = 0) :
    ContinuousOn (positiveSourcePolePairing h p ν V) (Icc a h) := by
  intro t ht
  rcases ht.2.eq_or_lt with hte | hth
  · subst t
    have htrace := H.fundamental.moving_trace H.represents hm hla.le hah V hc hK
      (fun t ht x hx => by
        by_contra hn
        exact hx (hz t ht x hn))
    rw [continuousWithinAt_Icc_iff_Iic hah,ContinuousWithinAt,← Iio_insert,nhdsWithin_insert,
      Filter.tendsto_sup]
    refine ⟨tendsto_pure_nhds _ _,?_⟩
    change Tendsto (positiveSourcePolePairing h p ν V) (𝓝[<] h)
      (𝓝 (positiveSourcePolePairing h p ν V h))
    rw [show positiveSourcePolePairing h p ν V h = V h p by
      simp [positiveSourcePolePairing]]
    apply htrace.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [positiveSourcePolePairing, ite_eq_right (ne_of_lt (show s < h from hs))]
  · obtain ⟨b,htb,hbh⟩ := exists_between hth
    have hab := ht.1.trans htb.le
    have hJ : Icc a b ⊆ Icc a h := Icc_subset_Icc le_rfl hbh.le
    have hJ' : Icc a b ⊆ Ioo l h := fun _ hy => ⟨hla.trans_le hy.1,hy.2.trans_lt hbh⟩
    have hclosed := continuousOn_integral_mul_of_compact_support hab
      ((hflow.locallySmooth a ⟨le_rfl,hah.le⟩ b ⟨hab,hbh.le⟩ hab).metricFamilySmoothOn hab)
      hK (hc.mono (prod_mono hJ subset_rfl))
      (H.fundamental.smooth.continuousOn.mono (prod_mono hJ' subset_rfl))
      (fun τ hτ => hz τ (hJ hτ))
    have hnew : ContinuousOn (positiveSourcePolePairing h p ν V) (Icc a b) := by
      apply hclosed.congr
      intro τ hτ
      rw [positiveSourcePolePairing,ite_eq_right (ne_of_lt (hJ' hτ).2)]
      exact H.integral_eq_density (hJ' hτ) _
    apply (hnew t ⟨ht.1,htb.le⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds htb)] with s hs hsb
    exact ⟨hs.1,hsb.le⟩

end RicciFlow.VolumeDichotomy

/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Comparison.SmoothVolumeRatio
import RicciFlow.Analysis.Series.GeometricAccumulation

/-! Quantitative scale counting for actual smooth Riemannian volume ratios.
The geometric hypotheses are only completeness and a one-sided lower Ricci
bound. No entropy, neck decomposition or packing conclusion is assumed. -/

noncomputable section
open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology BigOperators

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry Integral.Measure BonnetMyers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

/-- Model-normalized volume at the dyadic radius `R 2⁻ⁱ`, as a finite real value
under the hypotheses of the comparison theorem. -/
def smoothDyadicVolumeRatio (g : SmoothRiemannianMetric I M) (K : ℝ)
    (x : M) (R : ℝ) (i : ℕ) : ℝ :=
  (smoothVolumeRatio g K x (R * (1 / 2 : ℝ) ^ i)).toReal

/-- The actual ratios increase when the observation radius is halved, and stay
in the unit interval. Finiteness is established before taking real values. -/
theorem smoothDyadicVolumeRatio_monotone_bounded (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) {K : ℝ} (hK : K ≤ 0)
    (hRic : RicciBoundedBelow g (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * K))
    (x : M) {R : ℝ} (hR : 0 < R) :
    Monotone (smoothDyadicVolumeRatio g K x R) ∧
      ∀ i, smoothDyadicVolumeRatio g K x R i ∈ Icc 0 1 := by
  have hc := smoothVolumeRatio_comparison g hg hK hRic x
  have hr i : 0 < R * (1 / 2 : ℝ) ^ i := mul_pos hR (pow_pos (by norm_num) _)
  have hb i := hc.2.2 _ (hr i)
  constructor
  · apply monotone_nat_of_le_succ
    intro i
    apply ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (hb (i + 1)))
    apply hc.1 (hr (i + 1)) (hr i)
    rw [pow_succ]
    nlinarith [hr i]
  · intro i
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    simpa only [smoothDyadicVolumeRatio, ENNReal.toReal_one] using
      ENNReal.toReal_mono ENNReal.one_ne_top (hb i)

/-- At most the available unit-normalized volume variation is spent across all
dyadic scales. This is an unconditional smooth geometric input to bad-scale
counting; passing it to arbitrary Ricci limits still needs volume convergence. -/
theorem smoothDyadicVolumeRatio_summable_differences (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) {K : ℝ} (hK : K ≤ 0)
    (hRic : RicciBoundedBelow g (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * K))
    (x : M) {R : ℝ} (hR : 0 < R) :
    let V := smoothDyadicVolumeRatio g K x R
    Summable (fun i => V (i + 1) - V i) ∧
      (∑' i, (V (i + 1) - V i)) ≤ 1 - V 0 := by
  obtain ⟨hmono, hbound⟩ := smoothDyadicVolumeRatio_monotone_bounded g hg hK hRic x hR
  exact ⟨hmono.summable_nat_differences (fun i => (hbound i).2),
    hmono.tsum_nat_differences_le (fun i => (hbound i).2)⟩

/-- Uniform quantitative bound on any finite set of dyadic scales at which the
actual model-volume ratio improves by at least ε. -/
theorem smoothDyadicVolumeRatio_card_large_differences (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) {K : ℝ} (hK : K ≤ 0)
    (hRic : RicciBoundedBelow g (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * K))
    (x : M) {R : ℝ} (hR : 0 < R) (s : Finset ℕ) {ε : ℝ} (hε : 0 < ε)
    (hs : ∀ i ∈ s, ε ≤ smoothDyadicVolumeRatio g K x R (i + 1) -
      smoothDyadicVolumeRatio g K x R i) :
    (s.card : ℝ) ≤ (1 - smoothDyadicVolumeRatio g K x R 0) / ε := by
  obtain ⟨hmono, hbound⟩ := smoothDyadicVolumeRatio_monotone_bounded g hg hK hRic x hR
  exact hmono.card_large_differences_le (fun i => (hbound i).2) s hε hs

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison

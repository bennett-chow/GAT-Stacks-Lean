import Continuation.SignatureVolumeIntegral.All
/-! Consumers for original-volume normalization, integrability and integer quantization. -/
noncomputable section
open Bundle Set MeasureTheory Manifold DifferentialGeometry DifferentialGeometry.Integral.Measure
open IndexTheory Smoothability.SpinSpinCCompatibility
open scoped Manifold ContDiff ENNReal

-- An arbitrary partition on the noncompact real line preserves the unit point mass.
example {ι : Type*} (ρ : PartitionOfUnity ι ℝ univ) (x : ℝ) :
    (Measure.sum (fun i => (Measure.dirac x).withDensity
      (fun y => ENNReal.ofReal (ρ i y)))) univ = 1 := by
  rw [sum_withDensity_partitionOfUnity]
  simp

section General
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M]

-- Two independently chosen subordinate partitions give the same original measure.
example (g : SmoothRiemannianMetric I M) (ρ η : SmoothPartitionOfUnity M I M univ)
    (hρ : ρ.IsSubordinate (fun a : M => (chartAt H a).source))
    (hη : η.IsSubordinate (fun a : M => (chartAt H a).source)) :
    riemannianMeasure g ρ = riemannianMeasure g η := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  exact (riemannianMeasure_eq_riemannianVolume g ρ hρ).trans
    (riemannianMeasure_eq_riemannianVolume g η hη).symm
end General

section Four
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

-- Absolute curvature density is integrable on compact subsets of noncompact manifolds.
example [SigmaCompactSpace M] (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) {K : Set M} (hK : IsCompact K) :
    IntegrableOn (fun x => |metricSignatureDensity4 g o x|) K
      (riemannianVolumeMeasure 𝓘(ℝ, Euclidean4) M g) := by
  simpa only [IntegrableOn, Real.norm_eq_abs] using
    (integrableOn_metricSignatureDensity4_of_isCompact g o hK).norm

-- Orientation reversal cancels the original-volume integrals without changing the measure.
example [SigmaCompactSpace M] (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) :
    (∫ x, metricSignatureDensity4 g o x ∂riemannianVolumeMeasure 𝓘(ℝ, Euclidean4) M g) +
      (∫ x, metricSignatureDensity4 g o.opposite x
        ∂riemannianVolumeMeasure 𝓘(ℝ, Euclidean4) M g) = 0 := by
  rw [integral_metricSignatureDensity4_opposite, add_neg_cancel]

-- A curvature integral with absolute value below sixteen must vanish on an actual Spin input.
example [CompactSpace M] [Nonempty M] (s : Smoothability.TangentSpinLift 𝓘(ℝ, Euclidean4) M)
    (hsmall : |∫ x, metricSignatureDensity4 s.metric s.manifoldOrientation x
      ∂riemannianVolumeMeasure 𝓘(ℝ, Euclidean4) M s.metric| < 16) :
    (∫ x, metricSignatureDensity4 s.metric s.manifoldOrientation x
      ∂riemannianVolumeMeasure 𝓘(ℝ, Euclidean4) M s.metric) = 0 := by
  obtain ⟨k, hk⟩ := exists_integral_metricSignatureDensity4_eq_sixteen_mul s
  rw [hk, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)] at hsmall
  have hu : (k : ℝ) < 1 := by nlinarith [le_abs_self (k : ℝ)]
  have hl : -(1 : ℝ) < (k : ℝ) := by nlinarith [neg_le_abs (k : ℝ)]
  have huZ : k < 1 := by exact_mod_cast hu
  have hlZ : -1 < k := by exact_mod_cast hl
  have hz : k = 0 := by omega
  rw [hk, hz, Int.cast_zero, mul_zero]

-- The same integer-quantization conclusion holds for the opposite actual orientation.
example [CompactSpace M] [Nonempty M] (s : Smoothability.TangentSpinLift 𝓘(ℝ, Euclidean4) M) :
    ∃ k : ℤ, (∫ x, metricSignatureDensity4 s.metric s.manifoldOrientation.opposite x
      ∂riemannianVolumeMeasure 𝓘(ℝ, Euclidean4) M s.metric) = 16 * (k : ℝ) := by
  obtain ⟨k, hk⟩ := exists_integral_metricSignatureDensity4_eq_sixteen_mul s
  refine ⟨-k, ?_⟩
  rw [integral_metricSignatureDensity4_opposite, hk, Int.cast_neg]
  ring
end Four

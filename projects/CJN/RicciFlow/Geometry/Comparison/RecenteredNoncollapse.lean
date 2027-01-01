/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Comparison.SmoothVolumeRatio
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Measure.BallProbability

/-! Transfer of actual unit-ball noncollapse to a bounded new center. This is
needed to globalize local quantitative-stratum conclusions without assuming a
uniform volume bound at every point of the limit. -/

noncomputable section
open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry Integral.Measure BonnetMyers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

/-- The explicit model-volume factor for moving a unit observation ball by at
most D. Only actual Riemannian ball volumes occur in this inequality. -/
theorem unitBall_volume_lower_at_bounded_center (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) {K : ℝ} (hK : K ≤ 0)
    (hRic : RicciBoundedBelow g (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * K))
    (p x : M) {D v : ℝ} (hD : 0 ≤ D)
    (hd : riemannianEDistOf g x p ≤ ENNReal.ofReal D)
    (hv : v ≤ (riemannianVolumeMeasure I M g).real (riemannianBallOf g p 1)) :
    v * modelVolume K (Module.finrank ℝ E) 1 /
        modelVolume K (Module.finrank ℝ E) (D + 1) ≤
      (riemannianVolumeMeasure I M g).real (riemannianBallOf g x 1) := by
  let μ := riemannianVolumeMeasure I M g
  have hR : 0 < D + 1 := by linarith
  have hn : 1 ≤ Module.finrank ℝ E := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hmodel₁ : 0 < modelVolume K (Module.finrank ℝ E) 1 :=
    modelVolume_pos hn zero_lt_one ⟨zero_le_one, fun h => (not_lt_of_ge hK h).elim⟩
  have hmodelR : 0 < modelVolume K (Module.finrank ℝ E) (D + 1) :=
    modelVolume_pos hn hR ⟨hR.le, fun h => (not_lt_of_ge hK h).elim⟩
  have hsub : riemannianBallOf g p 1 ⊆ riemannianBallOf g x (D + 1) := by
    intro y hy
    change riemannianEDistOf g x y < ENNReal.ofReal (D + 1)
    have h := (riemannianEDistOf_triangle g x p y).trans_lt
      (ENNReal.add_lt_add_of_le_of_lt
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hd) hd hy)
    simpa only [ENNReal.ofReal_add hD zero_le_one] using h
  have hfin₁ := (riemannianBall_volume_ne_zero_ne_top g hg x zero_lt_one).2
  have hfinR := (riemannianBall_volume_ne_zero_ne_top g hg x hR).2
  have hvol : v ≤ μ.real (riemannianBallOf g x (D + 1)) :=
    hv.trans (ENNReal.toReal_mono hfinR (measure_mono hsub))
  have hratio := (smoothVolumeRatio_comparison g hg hK hRic x).1
    (by norm_num : (1 : ℝ) ∈ Ioi 0) hR (by linarith : (1 : ℝ) ≤ D + 1)
  have hfinite : smoothVolumeRatio g K x 1 ≠ ⊤ :=
    ENNReal.div_ne_top hfin₁ (ENNReal.ofReal_pos.mpr hmodel₁).ne'
  have hreal := ENNReal.toReal_mono hfinite hratio
  simp only [smoothVolumeRatio, ENNReal.toReal_div,
    ENNReal.toReal_ofReal hmodelR.le, ENNReal.toReal_ofReal hmodel₁.le] at hreal
  apply (div_le_iff₀ hmodelR).mpr
  have hcross := (div_le_div_iff₀ hmodelR hmodel₁).mp hreal
  change v ≤ (μ (riemannianBallOf g x (D + 1))).toReal at hvol
  have hmul := mul_le_mul_of_nonneg_right hvol hmodel₁.le
  exact hmul.trans hcross

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison

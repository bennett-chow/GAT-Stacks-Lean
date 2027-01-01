/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Comparison.LocalVolumeRatio
import CheegerColdingNaber.MeasureTheory.MetricPacking
import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper

/-! Finite covers of actual Riemannian balls from a Ricci lower bound. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Metric
open scoped Manifold ContDiff ENNReal NNReal
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry Integral.Measure BonnetMyers
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


/-- Relative volume comparison bounds every separated packing in an actual
Riemannian ball, independently of absolute volume. -/
theorem card_le_of_riemannian_separated_subset_closedBall
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    {q R r : ℝ} (hq : 0 ≤ q) (hR : 0 ≤ R) (hr : 0 < r)
    (hRic : RicciBoundedBelow g
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2)))) (o : M) (s : Finset M)
    (hsK : (s : Set M) ⊆ riemannianClosedBallOf g o R)
    (hssep : (s : Set M).Pairwise fun x y => ENNReal.ofReal r ≤ riemannianEDistOf g x y) :
    (s.card : ℝ≥0∞) ≤ ENNReal.ofReal
      (hyperbolicRadialVolume q (Module.finrank ℝ E - 1) (R + r) /
        hyperbolicRadialVolume q (Module.finrank ℝ E - 1) (r / 3)) ^ 2 := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : MetricSpace M := HopfRinow.riemMetricSpace (I := I) (M := M)
  let : ProperSpace M := HopfRinow.properSpace_riemMetric_of_complete_metric g hg
  let μ := riemannianVolumeMeasure I M g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have he (x y : M) : edist x y = riemannianEDistOf g x y :=
    IsRiemannianManifold.out (I := I) x y
  have hclosed (x : M) {t : ℝ} (ht : 0 ≤ t) :
      closedBall x t = riemannianClosedBallOf g x t := by
    ext y
    change dist y x ≤ t ↔ riemannianEDistOf g x y ≤ ENNReal.ofReal t
    rw [← he, edist_comm, edist_dist, ENNReal.ofReal_le_ofReal_iff ht]
  have hvol (x : M) {t : ℝ} (ht : 0 < t) :
      μ (closedBall x t) = μ (riemannianBallOf g x t) := by
    rw [hclosed x ht.le]
    exact riemannianClosedBallOf_volume_eq_ball g hg x ht
  let A := R / r
  let D := ENNReal.ofReal (hyperbolicRadialVolume q (Module.finrank ℝ E - 1) (R + r) /
    hyperbolicRadialVolume q (Module.finrank ℝ E - 1) (r / 3))
  have hrad : (A + 1) * r = R + r := by dsimp only [A]; field_simp
  have hgrowth (x : M) : μ (closedBall x ((A + 1) * r)) ≤ D * μ (closedBall x (r / 3)) := by
    rw [hrad, hvol x (by positivity : 0 < R + r), hvol x (by positivity : 0 < r / 3)]
    exact riemannianBallOf_volume_le_hyperbolic_ratio g hg x hq (by positivity)
      (by linarith) (ricciBoundedBelowOn_of_global hRic)
  apply card_le_of_separated_subset_closedBall_of_measure_growth μ hr hgrowth o s
  · intro x hx
    have hd : dist x o ≤ R := by
      have h := hsK hx
      rwa [← hclosed o hR] at h
    have hAr : A * r = R := by dsimp only [A]; field_simp
    rwa [hAr]
  · intro x hx y hy hxy
    have h := hssep hx hy hxy
    change ENNReal.ofReal r ≤ riemannianEDistOf g x y at h
    rwa [← he, edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg] at h
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison

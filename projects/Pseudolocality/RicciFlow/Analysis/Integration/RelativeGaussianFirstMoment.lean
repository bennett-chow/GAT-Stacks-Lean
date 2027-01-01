/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.GaussianFirstMoment
import RicciFlow.Analysis.Parabolic.Moser.BallVolumeNormalization
import RicciFlow.Geometry.Comparison.LocalVolumeRatio
import DifferentialGeometry.Geometry.Metric.Distance.Finiteness

/-! # Uniform first moments with the actual scale-ball denominator -/
noncomputable section
open Bundle Set Filter Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open RicciFlow.Geometry.Comparison
open scoped Manifold ContDiff ENNReal Topology
namespace RicciFlow.Analysis.Integration
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [ConnectedSpace M] in
/-- Global Ricci lower control gives relative large-ball growth, retaining
the actual small-ball volume rather than replacing it by a uniform lower bound. -/
theorem actual_relative_ball_growth
    (g : SmoothRiemannianMetric I M) (hc : RiemannianMetricComplete g)
    (p : M) {q s R : ℝ} (hq : 0 ≤ q) (hs : 0 < s) (hsR : s ≤ R)
    (hRic : ∀ x : M, ∀ v : TangentSpace I x,
      -(((Module.finrank ℝ E : ℝ) - 1) * q ^ 2) * g.inner x v v ≤ ricciTensor g x v v) :
    let μ := riemannianVolumeMeasure I M g
    μ (riemannianBallOf g p R) ≤ ENNReal.ofReal
      (μ.real (riemannianBallOf g p s) * (2 : ℝ) ^ Module.finrank ℝ E *
        (R / s) ^ Module.finrank ℝ E *
          Real.exp ((q * ((Module.finrank ℝ E : ℝ) - 1)) * R)) := by
  dsimp only
  let n := Module.finrank ℝ E
  let D := q * ((n : ℝ) - 1)
  let μ := riemannianVolumeMeasure I M g
  have hR : 0 < R := hs.trans_le hsR
  obtain ⟨hRf, _, hh⟩ := local_ball_volume_ratio_real g hc p hq hs hsR
    (fun x _ v => hRic x v)
  have hmul := mul_le_mul_of_nonneg_left hh
    (by positivity : 0 ≤ Real.exp (D * R) * (2 * R / s) ^ n)
  have hcancel : (Real.exp (D * R) * (2 * R / s) ^ n) *
      (Real.exp (-(D * R)) * (s / (2 * R)) ^ n) = 1 := by
    rw [mul_mul_mul_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul,
      ← mul_pow]
    field_simp
    rw [one_pow]
  change (Real.exp (D * R) * (2 * R / s) ^ n) *
    (Real.exp (-(D * R)) * (s / (2 * R)) ^ n *
      μ.real (riemannianBallOf g p R)) ≤ _ at hmul
  rw [← mul_assoc, hcancel, one_mul] at hmul
  rw [← ENNReal.ofReal_toReal hRf]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ Real.exp (D * R) * (2 * R / s) ^ n * μ.real (riemannianBallOf g p s) := hmul
    _ = _ := by
      dsimp only [n, D, μ]
      rw [mul_div_assoc, mul_pow]
      ring

/-- The actual normalized Gaussian first moment is uniformly bounded over
all centers. Completeness and a Ricci lower bound suffice; the ball denominator
is never discarded and no injectivity or volume lower bound is assumed. -/
theorem actual_relative_gaussian_first_moment_le
    (g : SmoothRiemannianMetric I M) (hc : RiemannianMetricComplete g)
    (p : M) {q c s S : ℝ} (hq : 0 ≤ q) (hcpos : 0 < c)
    (hs : 0 < s) (hsS : s ≤ S)
    (hRic : ∀ x : M, ∀ v : TangentSpace I x,
      -(((Module.finrank ℝ E : ℝ) - 1) * q ^ 2) * g.inner x v v ≤ ricciTensor g x v v) :
    let μ := riemannianVolumeMeasure I M g
    let n := Module.finrank ℝ E
    ∫⁻ x, ENNReal.ofReal ((μ.real (riemannianBallOf g p s))⁻¹ *
      (riemannianEDistOf g p x).toReal *
        Real.exp (-(riemannianEDistOf g p x).toReal ^ 2 / (c * s ^ 2))) ∂μ ≤
      ENNReal.ofReal ((1 + 2 * c * s ^ 2) *
        gaussianGrowthBound n (2 ^ n) (q * ((n : ℝ) - 1)) (2 * c) S) := by
  let : IsManifold I 1 M := IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : PseudoEMetricSpace M := (EMetricSpace.ofRiemannianMetric I M).toPseudoEMetricSpace
  let : CompleteSpace M := hc.complete
  let : MetricSpace M := HopfRinow.riemMetricSpace (I := I) (M := M)
  have hEnorm : IsMetricNorm (I := I) (M := M) g := by
    intro x v
    exact tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g x v
  have hdist (x : M) : dist p x = (riemannianEDistOf g p x).toReal := by
    rw [riemannianEDistOf_eq_riemannianEDist (I := I) g hEnorm]
    exact HopfRinow.riemMetric_dist_eq (I := I) (M := M) p x
  have hset (R : ℝ) : Metric.ball p R = riemannianBallOf g p R := by
    ext x
    simp only [Metric.mem_ball, riemannianBallOf, mem_ofPred_eq]
    rw [dist_comm, hdist]
    exact (ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top g p x)).symm
  have hn : (1 : ℝ) ≤ Module.finrank ℝ E := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Module.finrank ℝ E))
  have hV := RicciFlow.Analysis.Parabolic.riemannian_ball_volume_pos_of_compact_enclosure
    g p hs le_rfl (hc.closedEBall_isCompact p s)
  have hh := lintegral_relative_gaussian_first_moment_le
    (riemannianVolumeMeasure I M g) p (Module.finrank ℝ E)
    (V := (riemannianVolumeMeasure I M g).real (riemannianBallOf g p s))
    (C := 2 ^ Module.finrank ℝ E) (D := q * ((Module.finrank ℝ E : ℝ) - 1))
    hV (by positivity) (mul_nonneg hq (by linarith)) hcpos hs hsS
    (fun R hR => by rw [hset]; exact actual_relative_ball_growth g hc p hq hs hR hRic)
  simpa only [hdist] using hh

end RicciFlow.Analysis.Integration

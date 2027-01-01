/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Metric.HessianPythagoreanPrescribed
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Metric.HessianMeanMass
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.Comparison.ShiftedBallComparison
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Measure.BallProbability

/-! A uniform geometric energy threshold for prescribed-endpoint comparison. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal ProbabilityTheory
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Tensor0SBundle Integral.Measure
open Geometry.Riemannian Geometry.Riemannian.Geodesic Geometry.Riemannian.Exponential
open Geometry.Riemannian.VolumeComparison
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [MetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem triple_mass_threshold
    {a b c d w k l rr ss ζ η J : ℝ≥0∞}
    (ha : a ≤ w) (hb : b ≤ w) (hc : c ≤ w) (hd : d ≤ w)
    (hA : w ≤ J * a) (hB : w ≤ J * b) (hC : w ≤ J * c)
    (hpos : a * (b * c) ≠ 0) (hfin : a * (b * c) ≠ ⊤)
    (hsmall : (2 * k * (rr + 2 * ss * l) * ζ * J ^ 3) < η) :
    k * (b + c) * (a * rr + ss * l * (a + d)) * (w * ζ) <
      η * (a * (b * c)) := by
  have hw : w ^ 3 ≤ J ^ 3 * (a * (b * c)) := by
    calc
      w ^ 3 = w * (w * w) := by ring
      _ ≤ (J * a) * ((J * b) * (J * c)) := mul_le_mul' hA (mul_le_mul' hB hC)
      _ = _ := by ring
  calc
    _ ≤ k * (w + w) * (w * rr + ss * l * (w + w)) * (w * ζ) := by
      exact mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl (add_le_add hb hc))
        (add_le_add (mul_le_mul' ha le_rfl)
          (mul_le_mul' le_rfl (add_le_add ha hd)))) le_rfl
    _ = (2 * k * (rr + 2 * ss * l) * ζ) * w ^ 3 := by ring
    _ ≤ (2 * k * (rr + 2 * ss * l) * ζ) * (J ^ 3 * (a * (b * c))) :=
      mul_le_mul' le_rfl hw
    _ = (2 * k * (rr + 2 * ss * l) * ζ * J ^ 3) * (a * (b * c)) := by ring
    _ < _ := ENNReal.mul_lt_mul_left hpos hfin hsmall

/-- The energy threshold for prescribed-endpoint comparison can be chosen from
dimension, curvature and radii, with no absolute volume lower bound. -/
theorem enorm_pythagorean_discrepancy_le_of_normalized_hessian_energy
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {q r : ℝ} (hq : 0 ≤ q) (hr : 0 < r)
    {U K₀ : Set M} {ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ ≤ 2 * r) (x₀ p₀ z₀ : M)
    (hAsub : Metric.ball x₀ ρ ⊆ {y : M | riemannianEDist I o y < ENNReal.ofReal r})
    (hBsub : Metric.ball p₀ ρ ⊆ {y : M | riemannianEDist I o y < ENNReal.ofReal r})
    (hCsub : Metric.ball z₀ ρ ⊆ {y : M | riemannianEDist I o y < ENNReal.ofReal r})
    (hRic : ricciBoundedBelowOn g
      {y : M | riemannianEDist I o y < ENNReal.ofReal (9 * r)}
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    (hU : IsOpen U) (hK : IsCompact K₀) (hKU : K₀ ⊆ U)
    (hballK : {y : M | riemannianEDist I o y < ENNReal.ofReal (9 * r)} ⊆ K₀)
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    {ε ν κ ζ η : ℝ} (hε : 0 ≤ ε) (hν : 0 ≤ ν) (hκ : 0 ≤ κ) (hζ : 0 ≤ ζ)
    (hgrad : ∀ y ∈ {y : M | riemannianEDist I o y < ENNReal.ofReal (3 * r)},
      g.inner y (gradFun g f y) (gradFun g f y) ≤ 1 + ε)
    {b : M → ℝ}
    (hb : LipschitzOnWith 1 b {y : M | riemannianEDist I o y < ENNReal.ofReal r})
    (hclose : ∀ y ∈ {y : M | riemannianEDist I o y < ENNReal.ofReal r}, |f y - b y| ≤ ν)
    (hcal : dist p₀ z₀ - (b z₀ - b p₀) ≤ κ)
    (henergy : (∫ x, normSq0S g x 2 (hessTensorAt g f x)
      ∂(riemannianVolumeMeasure I M g)[|{y : M |
        riemannianEDist I o y < ENNReal.ofReal (9 * r)}]) ≤ ζ ^ 2)
    (hsmall :
      let V := hyperbolicRadialVolume q (Module.finrank ℝ E - 1)
      let J := (V (9 * r) / V r) * (V (2 * r) / V ρ)
      let K := fun R : ℝ => (2 : ℝ) ^ (Module.finrank ℝ E - 1) *
        Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (2 * R)) * (2 * R)
      2 * K r * (2 * r + 12 * r * K (3 * r)) * ζ * J ^ 3 < η) :
    let D := κ + 4 * ρ + 2 * ν
    ‖(dist x₀ z₀ ^ 2 - (f z₀ - f x₀) ^ 2) -
        (dist x₀ p₀ ^ 2 - (f p₀ - f x₀) ^ 2)‖ₑ ≤
      2 * (ENNReal.ofReal (Real.sqrt (1 + ε)) * max 1 (ENNReal.ofReal (2 * r)) *
        ENNReal.ofReal η + ENNReal.ofReal (4 * r) *
          ENNReal.ofReal (Real.sqrt (4 * r * D + 4 * r ^ 2 * ε * (1 + ε)))) +
        ENNReal.ofReal (16 * r * (2 + ε) * ρ) := by
  let μ := riemannianVolumeMeasure I M g
  let W := {y : M | riemannianEDist I o y < ENNReal.ofReal (9 * r)}
  let D := {y : M | riemannianEDist I o y < ENNReal.ofReal (3 * r)}
  let A := Metric.ball x₀ ρ
  let B := Metric.ball p₀ ρ
  let C := Metric.ball z₀ ρ
  let V := hyperbolicRadialVolume q (Module.finrank ℝ E - 1)
  let J := (V (9 * r) / V r) * (V (2 * r) / V ρ)
  let K := fun R : ℝ => (2 : ℝ) ^ (Module.finrank ℝ E - 1) *
    Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (2 * R)) * (2 * R)
  have hJ : 0 < J := by
    exact mul_pos (div_pos (hyperbolicRadialVolume_pos hq (by positivity))
      (hyperbolicRadialVolume_pos hq hr))
      (div_pos (hyperbolicRadialVolume_pos hq (by positivity)) (hyperbolicRadialVolume_pos hq hρ))
  have hKpos {R : ℝ} (hR : 0 < R) : 0 < K R := by dsimp [K]; positivity
  have hKr := hKpos hr
  have hK3r := hKpos (show 0 < 3 * r by positivity)
  change 2 * K r * (2 * r + 12 * r * K (3 * r)) * ζ * J ^ 3 < η at hsmall
  have hη : 0 < η := lt_of_le_of_lt (by positivity) hsmall
  have hcomplete : RiemannianMetricComplete g := by
    let m : PseudoEMetricSpace M := inferInstance
    have hmcomplete : @CompleteSpace M m.toUniformSpace := inferInstance
    have hdist (x y : M) : riemannianEDistOf g x y = @edist M m.toEDist x y :=
      (riemannianEDistOf_eq_riemannianEDist g hEnorm x y).trans
        (IsRiemannianManifold.out (I := I) x y).symm
    let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
    let _ : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
    let _ : T3Space M := inferInstance
    refine ⟨?_⟩
    let _ : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
      ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
    let hEM : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
    let _ : EMetricSpace M := hEM
    change @CompleteSpace M hEM.toPseudoEMetricSpace.toUniformSpace
    have heq : hEM.toPseudoEMetricSpace = m := by
      apply PseudoEMetricSpace.ext
      ext x y
      exact hdist x y
    rw [heq]
    exact hmcomplete
  have hball (a : M) (s : ℝ) : riemannianBallOf g a s = Metric.ball a s := by
    ext y
    change riemannianEDistOf g a y < ENNReal.ofReal s ↔ dist y a < s
    rw [riemannianEDistOf_eq_riemannianEDist g hEnorm,
      ← IsRiemannianManifold.out (I := I), edist_comm, edist_lt_ofReal]
  have hW : W = riemannianBallOf g o (9 * r) := by
    ext y
    change riemannianEDist I o y < ENNReal.ofReal (9 * r) ↔
      riemannianEDistOf g o y < ENNReal.ofReal (9 * r)
    rw [riemannianEDistOf_eq_riemannianEDist g hEnorm]
  have hrelative {x : M}
      (hx : riemannianEDist I o x < ENNReal.ofReal r) :
      μ W ≤ ENNReal.ofReal J * μ (Metric.ball x ρ) := by
    have hx' : x ∈ riemannianClosedBallOf g o r := by
      change riemannianEDistOf g o x ≤ ENNReal.ofReal r
      rw [riemannianEDistOf_eq_riemannianEDist g hEnorm]
      exact hx.le
    have hh := riemannianBall_volume_le_shifted_hyperbolic_ratio g hcomplete o hq hr
      (show r ≤ 9 * r by linarith) hρ hρr (x := x) (by
        have heq : max (9 * r) (3 * r) = 9 * r := max_eq_left (by linarith)
        rw [heq]
        simpa only [← hW] using hRic) hx'
    simpa only [← hW, hball] using hh
  have hArel := hrelative (hAsub (Metric.mem_ball_self hρ))
  have hBrel := hrelative (hBsub (Metric.mem_ball_self hρ))
  have hCrel := hrelative (hCsub (Metric.mem_ball_self hρ))
  have hsub : {y : M | riemannianEDist I o y < ENNReal.ofReal r} ⊆ W :=
    fun y hy => hy.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
  have hDsub : D ⊆ W :=
    fun y hy => hy.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
  have hvol (x : M) : μ (Metric.ball x ρ) ≠ 0 ∧ μ (Metric.ball x ρ) ≠ ⊤ := by
    simpa only [hball] using riemannianBall_volume_ne_zero_ne_top g hcomplete x hρ
  have hprod0 : μ A * (μ B * μ C) ≠ 0 :=
    mul_ne_zero (hvol x₀).1 (mul_ne_zero (hvol p₀).1 (hvol z₀).1)
  have hprodfin : μ A * (μ B * μ C) ≠ ⊤ :=
    ENNReal.mul_ne_top (hvol x₀).2 (ENNReal.mul_ne_top (hvol p₀).2 (hvol z₀).2)
  have hsmallE :
      2 * ENNReal.ofReal (K r) *
        (ENNReal.ofReal (2 * r) + 2 * ENNReal.ofReal (6 * r) * ENNReal.ofReal (K (3 * r))) *
          ENNReal.ofReal ζ * ENNReal.ofReal J ^ 3 < ENNReal.ofReal η := by
    have hh := (ENNReal.ofReal_lt_ofReal_iff hη).mpr hsmall
    have heq : 12 * r * K (3 * r) = 2 * (6 * r) * K (3 * r) := by ring
    rw [heq] at hh
    have hsum : ENNReal.ofReal (2 * r + 2 * (6 * r) * K (3 * r)) =
        ENNReal.ofReal (2 * r) +
          2 * ENNReal.ofReal (6 * r) * ENNReal.ofReal (K (3 * r)) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * (6 * r))]
      simp only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    simpa only [hsum, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_mul hKr.le, ENNReal.ofReal_mul (by positivity : 0 ≤ 6 * r),
      ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * K r),
      ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * K r * (2 * r + 2 * (6 * r) * K (3 * r))),
      ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * K r * (2 * r + 2 * (6 * r) * K (3 * r)) * ζ),
      ENNReal.ofReal_pow hJ.le, ENNReal.ofReal_ofNat] using hh
  have hthreshold := triple_mass_threshold (measure_mono (hAsub.trans hsub))
    (measure_mono (hBsub.trans hsub)) (measure_mono (hCsub.trans hsub)) (measure_mono hDsub)
    hArel hBrel hCrel hprod0 hprodfin hsmallE
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hmass := lintegral_hessian_norm_le_mass_mul_of_normalized_energy g
    (μ := μ) hU hK hKU hballK hf hζ henergy
  apply enorm_pythagorean_discrepancy_le_of_hessian_mass_and_reference g hEnorm hn o hq hr
    hρ x₀ p₀ z₀ hAsub hBsub hCsub hRic hU (hballK.trans hKU) hf hε hν hκ hgrad hb hclose hcal
  have hKe (R : ℝ) : ENNReal.ofReal (K R) =
      ENNReal.ofReal ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
        Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (2 * R))) *
        ENNReal.ofReal (2 * R) := ENNReal.ofReal_mul (by positivity)
  simp only [hKe] at hthreshold
  exact (mul_le_mul' le_rfl hmass).trans_lt hthreshold
end DifferentialGeometry

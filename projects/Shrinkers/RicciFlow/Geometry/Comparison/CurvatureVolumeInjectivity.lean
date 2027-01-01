/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Comparison.CurvatureVolumeRadius
import RicciFlow.Geometry.Curvature.LocalRicciLower
import DifferentialGeometry.Geometry.Comparison.CheegerGromovTaylor.InjectivityRadius.LocalVolume
import DifferentialGeometry.Geometry.Comparison.Volume.Bishop.LocalBallRatio
import DifferentialGeometry.Geometry.Metric.IntrinsicInjectivityRadius
import DifferentialGeometry.Bundle.FiberBundleHausdorff

/-!
# Injectivity from curvature and volume on the same initial ball

Only unit-ball curvature control is used. The radius in the conclusion is
chosen from the dimension alone. All volumes remain extended measures.
-/
set_option autoImplicit false
noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.Geometry.Comparison

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- Explicit local injectivity bound. No global Ricci bound is assumed.
The initial volume lower bound may be any extended nonnegative number. -/
theorem injectivity_lower_bound_of_unit_curvature_volume
    (g : SmoothRiemannianMetric I M) (hc : RiemannianMetricComplete g) (p : M)
    {v : ℝ≥0∞}
    (hRm : ∀ y ∈ riemannianBallOf g p 1,
      Real.sqrt (Tensor0SBundle.normSq0S g y 4 (metricRm04At g y)) ≤ 1)
    (hvol : v ≤ riemannianVolumeMeasure I M g (riemannianBallOf g p 1)) :
    let n := Module.finrank ℝ E
    let R := curvatureVolumeRadius n
    let c := Real.exp (-((n - 1 : ℕ) : ℝ)) * (R / 16) ^ n
    let D := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere univ *
        ENNReal.ofReal (hyperbolicRadialVolume 1 (n - 1) (R / 8)) +
      (volume : Measure E).toSphere univ *
        ENNReal.ofReal (hyperbolicRadialVolume 1 (n - 1) (R / 4))
    ENNReal.ofReal (R / 16) * (ENNReal.ofReal c * v) / D ≤
      intrinsicInjectivityRadiusOf g hc p := by
  let n := Module.finrank ℝ E
  let R := curvatureVolumeRadius n
  obtain ⟨hR, hR1, hRpi⟩ := curvatureVolumeRadius_bounds n
  have hn : 1 ≤ Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  have hRic : ∀ y ∈ riemannianBallOf g p 1, ∀ w : TangentSpace I y,
      -(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (1 : ℝ) ^ 2) * g.inner y w w ≤
        ricciTensor g y w w := by
    intro y hy w
    simpa only [Nat.cast_sub hn, Nat.cast_one, one_pow, mul_one] using
      RicciFlow.Geometry.Curvature.ricci_lower_of_rmNorm_le g y hn (hRm y hy) w
  have hsmall := riemannianBallOf_volume_ratio_ge_of_ricci_lower g hc p
    (q := 1) zero_le_one (r := R / 8) (by positivity) (by dsimp [R]; linarith) hRic
  have hsmall' : ENNReal.ofReal (Real.exp (-((n - 1 : ℕ) : ℝ)) * (R / 16) ^ n) * v ≤
      riemannianVolumeMeasure I M g (riemannianBallOf g p (R / 8)) := by
    have hr : R / 8 / 2 = R / 16 := by ring
    exact (mul_le_mul' le_rfl hvol).trans (by simpa only [one_mul, mul_one, hr] using hsmall)
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let _ : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let _ : T3Space M := inferInstance
  let _ : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let metricSpace : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let _ : PseudoEMetricSpace M := metricSpace.toPseudoEMetricSpace
  let _ : @CompleteSpace M metricSpace.toUniformSpace := hc.complete
  let _ : IsRiemannianManifold I M := ⟨fun _ _ => rfl⟩
  have hEnorm : IsMetricNorm (I := I) g :=
    fun x w => tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g x w
  have hcurv : ∀ y, riemannianEDist I p y < ENNReal.ofReal 1 →
      Real.sqrt (Tensor0SBundle.normSq0S g y 4 (metricRm04At g y)) ≤ 1 :=
    fun y hy => hRm y hy
  have hlocal := intrinsicFrame_localOn_of_local_curvature g hEnorm p zero_le_one
    hR1 hcurv (fun a ha har => curvatureVolumeRadius_jacobi_error n ha har)
  have hcpt : IsCompact (Metric.closedEBall p (ENNReal.ofReal (R / 8))) := by
    have heq : Metric.closedEBall p (ENNReal.ofReal (R / 8)) =
        {x : M | riemannianEDistOf g p x ≤ ENNReal.ofReal (R / 8)} := by
      ext x
      rw [Metric.mem_closedEBall', IsRiemannianManifold.out (I := I) p x]
      rfl
    rw [heq]
    exact hc.closedEBall_isCompact p (R / 8)
  have h := intrInj_ge_vol_of_local_ball g hEnorm p (K := 1) (R := R)
    (r₀ := R / 8) (s := R / 8) (q := 1) zero_lt_one hR
    (by simpa only [Real.sqrt_one, div_one] using hRpi)
    (fun y hy => hcurv y (by
      have hy' : riemannianEDist I p y < ENNReal.ofReal (3 * R / 4) := by
        simpa only [Metric.mem_eball, edist_comm, IsRiemannianManifold.out (I := I)] using hy
      exact hy'.trans_le (ENNReal.ofReal_le_ofReal (by linarith))))
    hlocal (by positivity) (by positivity) (by linarith) (by linarith) zero_le_one
    (fun y hy w => hRic y (hy.trans_le (ENNReal.ofReal_le_ofReal (by linarith))) w)
    hcpt hsmall'
  dsimp only
  change _ ≤ intrinsicInjRadius g hEnorm p
  simpa only [show R / 8 / 2 = R / 16 by ring,
    show R / 8 + R / 8 = R / 4 by ring] using h

end RicciFlow.Geometry.Comparison

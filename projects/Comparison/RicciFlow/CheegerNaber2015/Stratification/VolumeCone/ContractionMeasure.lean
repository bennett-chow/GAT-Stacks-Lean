/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.ContractionJacobian

/-! The sharp integral comparison for radial contraction on a smooth Ricci-lower-bounded ball. -/

noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry Geometry.Curvature Geometry.Riemannian.Exponential
  Geometry.Riemannian.Geodesic Geometry.Riemannian.CovariantDerivativeAlong
  Geometry.Riemannian.Variation Integral.Measure
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [ConnectedSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem dilation_bound (f : ℝ → ℝ≥0∞) (hf : Measurable f) {S T : Set ℝ}
    (hT : MeasurableSet T) {a : ℝ} (ha : 0 < a) (hST : MapsTo (a * ·) S T) :
    (∫⁻ s in S, f (a * s)) ≤ ENNReal.ofReal a⁻¹ * ∫⁻ t in T, f t := by
  have hm : ENNReal.ofReal a • Measure.map (a * ·) volume = (volume : Measure ℝ) := by
    simpa only [abs_of_pos ha] using Real.smul_map_volume_mul_left ha.ne'
  conv_rhs => arg 2; rw [← hm]
  rw [Measure.restrict_smul, lintegral_smul_measure]
  change _ ≤ ENNReal.ofReal a⁻¹ * (ENNReal.ofReal a * _)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr ha.le), inv_mul_cancel₀ ha.ne',
    ENNReal.ofReal_one, one_mul, setLIntegral_map hT hf (measurable_const_mul a)]
  exact lintegral_mono_set hST

/-- The integral over all minimizing geodesics issued from one point, evaluated at
fraction a, loses at most the sharp Euclidean contraction factor times the curvature correction. -/
theorem lintegral_minJoin_fraction_le (g : SmoothRiemannianMetric I M) (hg : IsMetricNorm g)
    (hn : 2 ≤ Module.finrank ℝ E) (p : M) {q a R : ℝ} (hq : 0 ≤ q)
    (ha : 0 < a) (ha' : a ≤ 1)
    (hRic : ricciBoundedBelowOn g univ (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    (e : M → ℝ≥0∞) (he : Measurable e) :
    (∫⁻ y in {y : M | riemannianEDist I p y < ENNReal.ofReal R}, e (minJoin g hg p y a)
      ∂riemannianVolumeMeasure I M g) ≤
      ENNReal.ofReal (a⁻¹ ^ Module.finrank ℝ E *
        Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * R)) *
        ∫⁻ y in {y : M | riemannianEDist I p y < ENNReal.ofReal (a * R)}, e y
          ∂riemannianVolumeMeasure I M g := by
  let m := Module.finrank ℝ E - 1
  let K := a⁻¹ ^ m * Real.exp (q * (m : ℝ) * R)
  have hK : 0 ≤ K := mul_nonneg (pow_nonneg (inv_nonneg.mpr ha.le) _) (Real.exp_pos _).le
  apply (lintegral_ball_le_normalPolar g hg p R _).trans
  rw [lintegral_ball_eq_normalPolar g hg p (a * R) e he, ← lintegral_const_mul' _ _
    ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro u
  let D := normalPolarRayDomain g hg p u
  let F := fun t : ℝ => e (normalPolarMap g hg p (u,t)) *
    ENNReal.ofReal (normalPolarJacobian g hg p t u)
  have hD := measurableSet_normalPolarRayDomain g hg p u
  have hF : Measurable F := ((he.comp (normalPolarMap_measurable g hg p)).comp
    (measurable_const.prodMk measurable_id)).mul ((normalPolarJacobian_measurable g hg p).comp
      (measurable_const.prodMk measurable_id))
  have hmap : MapsTo (a * ·) (D ∩ Iio R) (D ∩ Iio (a * R)) := fun s hs =>
    ⟨normalPolarRayDomain_mul_fraction g hg p u hs.1 ha ha', mul_lt_mul_of_pos_left hs.2 ha⟩
  calc
    _ ≤ ∫⁻ s in D ∩ Iio R, ENNReal.ofReal K * F (a*s) := by
      apply setLIntegral_mono' (hD.inter measurableSet_Iio)
      intro s hs
      rw [minJoin_normalPolarMap g hg p u hs.1, mul_comm s a]
      have hJ := ENNReal.ofReal_le_ofReal
        (normalPolarJacobian_le_of_radial_contraction g hg hn p u hq ha ha' hs.2.le hs.1 hRic)
      change _ ≤ ENNReal.ofReal (K * _) at hJ
      rw [ENNReal.ofReal_mul hK] at hJ
      exact (mul_le_mul_right hJ (e (normalPolarMap g hg p (u, a*s)))).trans_eq
        (by unfold F; ac_rfl)
    _ = ENNReal.ofReal K * ∫⁻ s in D ∩ Iio R, F (a*s) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal K * (ENNReal.ofReal a⁻¹ * ∫⁻ t in D ∩ Iio (a*R), F t) :=
      mul_le_mul_right (dilation_bound F hF (hD.inter measurableSet_Iio) ha hmap) _
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hK]
      congr 2
      change a⁻¹ ^ m * _ * a⁻¹ = a⁻¹ ^ Module.finrank ℝ E * _
      have hm : Module.finrank ℝ E = m+1 := by dsimp [m]; omega
      conv_rhs => arg 1; rw [hm, pow_succ]
      ring

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison

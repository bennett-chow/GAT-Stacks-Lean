/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.RadialDistance
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.IntegratedContraction
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.RadialErrorMajorant

/-! Product-volume control of the quadratic contraction law on an actual Riemannian ball. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Tensor0SBundle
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

/-- An actual smoothing of squared distance controls the quadratic metric defect
of radial contraction after averaging over both endpoints in the original ball. -/
theorem lintegral_quadratic_contraction_error_le (g : SmoothRiemannianMetric I M)
    (hg : IsMetricNorm g) (hn : 2 ≤ Module.finrank ℝ E) (o : M) {q R a : ℝ}
    (hq : 0 ≤ q) (hR : 0 < R) (ha : 0 < a) (ha' : a ≤ 1)
    (hRic : ricciBoundedBelowOn g univ (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2)))) :
    let B := Metric.ball o R
    let U := Metric.ball o (3*R)
    let μ := Integral.Measure.riemannianVolumeMeasure I M g
    let K := ENNReal.ofReal (a⁻¹ ^ Module.finrank ℝ E *
      Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * R))
    let C := ENNReal.ofReal ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
      Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (2*R)))
    let d₂ := fun z => dist o z ^ 2
    ∀ (f : M → ℝ), ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U →
      ∀ (h w v : M → ℝ≥0∞), Measurable h → Measurable w → Measurable v →
      (∀ z ∈ U, ENNReal.ofReal (Real.sqrt (normSq0S g z 2
        (hessTensorAt g f z - (2 : ℝ) • metricTensor0S g z))) ≤ h z) →
      (∀ z ∈ B, ENNReal.ofReal (Real.sqrt (g.inner z (gradFun g f z - gradFun g d₂ z)
        (gradFun g f z - gradFun g d₂ z))) ≤ w z) →
      (∀ z ∈ B, ‖f z - d₂ z‖ₑ ≤ v z) →
      (∫⁻ p in B ×ˢ B, ‖dist p.1 (minJoin g hg o p.2 a) ^ 2 -
        (a * dist p.1 p.2 ^ 2 + (a^2-a) * d₂ p.2 + (1-a) * d₂ p.1)‖ₑ ∂μ.prod μ) ≤
      ENNReal.ofReal a⁻¹ * K * (C * ENNReal.ofReal (2*R)^2 * (μ B + μ B) *
        (∫⁻ z in U, h z ∂μ) + μ B * (ENNReal.ofReal (2*R) * ∫⁻ z in B, w z ∂μ) +
        (μ B + μ B) * ∫⁻ z in B, v z ∂μ) := by
  intro B U μ K C d₂ f hf h w v hh hw hv hH hW hV
  let : SigmaFinite μ := Integral.Measure.riemannianVolumeMeasure_sigmaFinite g
  have hball (r : ℝ) : {z : M | riemannianEDist I o z < ENNReal.ofReal r} = Metric.ball o r := by
    ext z
    rw [mem_ofPred_eq, ← IsRiemannianManifold.out (I := I), edist_dist,
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg, Metric.mem_ball, dist_comm]
  have hmem (r : ℝ) (z : M) : riemannianEDist I o z < ENNReal.ofReal r ↔ z ∈ Metric.ball o r :=
    Set.ext_iff.mp (hball r) z
  have hOp (r : ℝ) : IsOpen (Metric.ball o r) := by
    rw [← hball r]
    exact isOpen_lt ((continuous_riemannianEDist_to (I := I) o).congr
      (fun _ => riemannianEDist_comm)) continuous_const
  obtain ⟨J, hJ, hmaj, hJint⟩ := exists_radial_error_majorant g hg hn o hq hR hRic h w v hh hw hv
  rw [hball, hball] at hJint
  let err := fun p : M × M => ‖dist p.1 (minJoin g hg o p.2 a)^2 -
    (a * dist p.1 p.2 ^ 2 + (a^2-a)*d₂ p.2 + (1-a)*d₂ p.1)‖ₑ
  have hpoint {y x : M} (hy : y ∈ B) (hx : x ∈ B) : err (y,x) ≤
      ENNReal.ofReal a⁻¹ * ∫⁻ s in Icc a 1, J (y,minJoin g hg o x s) := by
    let σ := minJoin g hg o x
    have hrad {s : ℝ} (hs : s ∈ Icc a 1) : σ s ∈ B := by
      rw [Metric.mem_ball, dist_comm, dist_center_minJoin_eq g hg o x ⟨ha.le.trans hs.1, hs.2⟩]
      exact (mul_le_of_le_one_left dist_nonneg hs.2).trans_lt ((dist_comm o x) ▸ hx)
    by_cases ho : o = x
    · subst x
      have hd0 : σ a = o := by
        apply dist_eq_zero.mp
        rw [dist_comm, dist_center_minJoin_eq g hg o o ⟨ha.le, ha'⟩, dist_self, mul_zero]
      change ‖dist y (σ a)^2 - _‖ₑ ≤ _
      rw [hd0]
      simp only [d₂, dist_self, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, dist_comm o y]
      rw [show dist y o ^ 2 - (a * dist y o ^ 2 + (1-a) * dist y o ^ 2) = 0 by ring, enorm_zero]
      exact bot_le
    have hpath (s : ℝ) (hs : s ∈ Icc a 1) : MapsTo (minJoin g hg y (σ s)) (Icc (0 : ℝ) 1) U :=
      fun t ht => (hmem (3*R) _).mp (minJoin_mem_ball_three_mul g hg o hR
        ((hmem R _).mpr hy) ((hmem R _).mpr (hrad hs)) ht)
    apply (enorm_minJoin_quadratic_distance_error_le g hg (hOp _) hf o x y ho ha ha'
      hpath).trans
    apply mul_le_mul' le_rfl
    apply setLIntegral_mono' measurableSet_Icc
    intro s hs
    apply le_trans _ (hmaj y (σ s))
    apply add_le_add _ (hV y hy)
    apply add_le_add _ (hV _ (hrad hs))
    apply add_le_add
    · apply mul_le_mul' le_rfl
      apply setLIntegral_mono' measurableSet_Icc
      exact fun t ht => hH _ (hpath s hs ht)
    · have hdiam : dist y (σ s) ≤ 2*R := by
        have h1 : dist y o < R := hy
        have h2 : dist (σ s) o < R := hrad hs
        linarith [dist_triangle_right y (σ s) o]
      rw [ENNReal.ofReal_mul dist_nonneg]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal hdiam) (hW _ (hrad hs))
  change (∫⁻ p in B ×ˢ B, err p ∂μ.prod μ) ≤ _
  rw [← Measure.prod_restrict]
  apply (lintegral_prod_le err).trans
  have houter {y : M} (hy : y ∈ B) : (∫⁻ x in B, err (y,x) ∂μ) ≤
      (ENNReal.ofReal a⁻¹ * K) * ∫⁻ z in B, J (y,z) ∂μ := by
    have hc := lintegral_minJoin_radial_interval_le g hg hn o hq ha hR.le hRic
      (fun z => J (y,z)) (hJ.comp (measurable_const.prodMk measurable_id))
    rw [hball] at hc
    apply (setLIntegral_mono' (hOp R).measurableSet (fun x hx => hpoint hy hx)).trans
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_assoc]
    exact mul_le_mul' le_rfl hc
  apply (setLIntegral_mono' (hOp R).measurableSet (fun y hy => houter hy)).trans
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
  exact mul_le_mul' le_rfl hJint

end DifferentialGeometry

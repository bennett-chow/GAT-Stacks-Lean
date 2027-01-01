/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.PoissonHessian.PoissonScaling

/-! # Transfer of a normalized moment through simultaneous metric and height scaling -/

noncomputable section
open Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.PoissonHessian
open Geometry.Operator Geometry.Connection Geometry.Riemannian Tensor0SBundle Integral.Measure

/-- A common positive scale in a reference volume cancels from a local mean bound. -/
theorem lintegral_bound_of_smul_measure {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (S : Set X) (f : X → ℝ≥0∞) {t C : ℝ≥0∞} (ht : t ≠ 0) (ht' : t ≠ ⊤)
    (h : (∫⁻ x in S, f x ∂t • μ) ≤ C * (t • μ) S) : (∫⁻ x in S, f x ∂μ) ≤ C * μ S := by
  rw [Measure.restrict_smul, lintegral_smul_measure, Measure.smul_apply] at h
  change t * _ ≤ C*(t * μ S) at h
  rw [mul_left_comm] at h
  exact (ENNReal.mul_le_mul_iff_right ht ht').mp h

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Pull back the Hessian moment of the normalized Poisson solution to the original
geodesic ball. Both the intrinsic tensor norm and the Riemannian volume are rescaled. -/
theorem hessian_moment_of_blowup (g : SmoothRiemannianMetric I M) {f : M → ℝ} {U : Set M}
    (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ) ∞ f U) (o : M) {a c q C : ℝ}
    (ha : 0 < a) (hc : 0 < c) (S : Set M) (hS : MeasurableSet S) (hSU : S ⊆ U)
    (h : let G := scaleMetric (c⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hc)) g
      let F := centeredBlowup f o a
      let μ := riemannianVolumeMeasure I M G
      (∫⁻ x in S, ENNReal.ofReal (Real.sqrt (normSq0S G x 2 (hessTensorAt G F x)) ^ q) ∂μ) ≤
        ENNReal.ofReal C * μ S) :
    let μ := riemannianVolumeMeasure I M g
    (∫⁻ x in S, ENNReal.ofReal (Real.sqrt (normSq0S g x 2 (hessTensorAt g f x)) ^ q) ∂μ) ≤
      ENNReal.ofReal ((c^2*a)⁻¹ ^ q) * ENNReal.ofReal C * μ S := by
  let d := c⁻¹ ^ 2
  have hd : 0 < d := sq_pos_of_pos (inv_pos.mpr hc)
  let G := scaleMetric d hd g
  let μ := riemannianVolumeMeasure I M g
  let t := ENNReal.ofReal (Real.sqrt d) ^ Module.finrank ℝ E
  have ht : t ≠ 0 := pow_ne_zero _ ((ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr hd)).ne')
  have ht' : t ≠ ⊤ := by dsimp only [t]; finiteness
  let F := centeredBlowup f o a
  let e (x : M) := Real.sqrt (normSq0S g x 2 (hessTensorAt g f x))
  let b (x : M) := Real.sqrt (normSq0S G x 2 (hessTensorAt G F x))
  let j := c^2*a
  have hj : 0 < j := mul_pos (sq_pos_of_pos hc) ha
  have hV : riemannianVolumeMeasure I M G = t • μ := volume_scaleMetric d hd g
  change (∫⁻ x in S, ENNReal.ofReal (b x ^ q) ∂riemannianVolumeMeasure I M G) ≤ _ at h
  rw [hV] at h
  have hb := lintegral_bound_of_smul_measure μ S (fun x => ENNReal.ofReal (b x ^ q)) ht ht' h
  change (∫⁻ x in S, ENNReal.ofReal (e x ^ q) ∂μ) ≤ ENNReal.ofReal (j⁻¹ ^ q) * _ * _
  calc
    _ = ∫⁻ x in S, ENNReal.ofReal (j⁻¹ ^ q) * ENNReal.ofReal (b x ^ q) ∂μ := by
      apply setLIntegral_congr_fun hS
      intro x hx
      have hbe : b x = j * e x := (centeredBlowup_jets g hU hf o ha.le hc (hSU hx)).2.2
      have he : e x = j⁻¹ * b x := by rw [hbe,inv_mul_cancel_left₀ hj.ne']
      dsimp only
      rw [he,Real.mul_rpow (inv_nonneg.mpr hj.le) (Real.sqrt_nonneg _),
        ENNReal.ofReal_mul (Real.rpow_nonneg (inv_nonneg.mpr hj.le) _)]
    _ ≤ _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,mul_assoc]
      exact mul_le_mul' le_rfl hb

end DifferentialGeometry.PoissonHessian

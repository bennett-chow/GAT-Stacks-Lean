/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedLowerBlockInvariant
import RicciFlow.VolumeDichotomy.CalibrationIntegrability

/-! # Removing the lower gap regularization after moving derivatives onto the Gaussian -/
noncomputable section
open Matrix Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology Matrix.Norms.Frobenius
namespace RicciFlow.VolumeDichotomy

/-- The invariant regularized lower gap approximates the unregularized gap with one
error bound for all symmetric matrices, including every repeated lower eigenvalue. -/
theorem regularizedLowerBlockGap_abs_sub_zero_le
    (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : Aᵀ = A) (ε : ℝ) :
    |regularizedLowerBlockGap ε A - regularizedLowerBlockGap 0 A| ≤ |ε| := by
  have hb := lowerBlockSquaredGap_nonneg hA
  unfold regularizedLowerBlockGap
  rw [zero_pow (by decide : 2 ≠ 0),add_zero]
  have hle : Real.sqrt (lowerBlockSquaredGap A) ≤ Real.sqrt (lowerBlockSquaredGap A + ε^2) :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  rw [abs_of_nonneg (sub_nonneg.mpr hle),sub_le_iff_le_add']
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity,?_⟩
  nlinarith only [Real.sq_sqrt hb,sq_abs ε,mul_nonneg (Real.sqrt_nonneg (lowerBlockSquaredGap A))
    (abs_nonneg ε)]

/-- In the assembled correction a cancels the 1/a inside the ramp. The estimate is
uniform in the curvature eigenvalues, the joining parameters and the distance to a lower tie. -/
theorem signed_joined_regularization_abs_sub_le
    (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : Aᵀ = A) (ε z α k : ℝ)
    {a : ℝ} (ha : 0 < a) {J : ℝ → ℝ} (hJ : Differentiable ℝ J)
    (hder : ∀ s, 0 ≤ deriv J s ∧ deriv J s ≤ 1) :
    let U := fun e => a * J ((z + α * regularizedLowerBlockGap e A) / a - k)
    |U ε - U 0| ≤ |α| * |ε| := by
  intro U
  let q := fun e => (z + α * regularizedLowerBlockGap e A) / a - k
  have hLip : LipschitzWith 1 J := lipschitzWith_of_nnnorm_deriv_le hJ (fun s => by
    change ‖deriv J s‖ ≤ (1:ℝ)
    rw [Real.norm_eq_abs,abs_of_nonneg (hder s).1]
    exact (hder s).2)
  have h := hLip.dist_le_mul (q ε) (q 0)
  rw [NNReal.coe_one,one_mul,Real.dist_eq,Real.dist_eq] at h
  have hdiff : q ε - q 0 =
      α * (regularizedLowerBlockGap ε A - regularizedLowerBlockGap 0 A) / a := by
    dsimp only [q]; ring
  rw [hdiff,abs_div,abs_mul,abs_of_pos ha] at h
  change |a*J (q ε)-a*J (q 0)| ≤ _
  rw [← mul_sub,abs_mul,abs_of_pos ha]
  have hh : a * |J (q ε) - J (q 0)| ≤ |α| *
      |regularizedLowerBlockGap ε A - regularizedLowerBlockGap 0 A| := by
    simpa only [mul_comm a] using (le_div_iff₀ ha).mp h
  exact hh.trans
    (mul_le_mul_of_nonneg_left (regularizedLowerBlockGap_abs_sub_zero_le A hA ε) (abs_nonneg _))

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Bounded measurable curvature weights converge in the exact distributional pairing
of the theorem at every fixed T≥1. The geometric hypotheses provide absolute integrability
of the Gaussian transpose. The approximating weights need no uniform second derivative. -/
theorem signed_transposePairing_tendsto_of_bounded_weights
    (hn : normalizedGradientRicciSoliton g f) (hLW : LiWangMomentStatement g f)
    {m : ℝ} (hm : 0 < m) (hS : ∀ x, m ≤ metricScalarAt g x)
    {T : ℝ} (hT : 1 ≤ T) (V : ℕ → M → ℝ) (V₀ : M → ℝ)
    (hmeas : ∀ n, AEStronglyMeasurable (V n) (riemannianVolumeMeasure I M g))
    {C : ℝ} (hbound : ∀ n x, |V n x| ≤ C)
    (hlim : ∀ x, Tendsto (fun n => V n x) atTop (𝓝 (V₀ x))) :
    Tendsto (fun n => transposePairing (riemannianVolumeMeasure I M g) (f : M → ℝ)
      (metricScalarAt g) (V n) T) atTop (𝓝 (transposePairing (riemannianVolumeMeasure I M g)
        (f : M → ℝ) (metricScalarAt g) V₀ T)) := by
  let μ := riemannianVolumeMeasure I M g
  let D := gaussianTranspose (f : M → ℝ) (metricScalarAt g) T
  have hw : WeightBounds (metricScalarAt g) (fun _ => 1) (1/2) 1 1 := by
    refine ⟨by norm_num,by norm_num,one_pos,one_pos,fun _ => le_rfl,?_⟩
    intro x
    have h := Real.rpow_nonneg (hm.le.trans (hS x)) (1-(1/2:ℝ))
    linarith only [h]
  have hi := (calibration_integrability_of_weightBounds hn hLW hm hS continuous_const hw hT).2.1
  have hD : Integrable D μ := by simpa only [one_mul] using hi
  exact tendsto_integral_of_dominated_convergence (fun x => C * |D x|)
    (fun n => (hmeas n).mul hD.aestronglyMeasurable) (hD.abs.const_mul C)
    (fun n => .of_forall fun x => by
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul_of_nonneg_right (hbound n x) (abs_nonneg _))
    (.of_forall fun x => (hlim x).mul_const (D x))

end RicciFlow.VolumeDichotomy

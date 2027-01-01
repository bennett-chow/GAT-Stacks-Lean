/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.EuclideanLifting.HarmonicEquation
import RicciFlow.CheegerNaber2015.RegularityScale.Interior.Chart.TensorBounds

/-! # Ordinary and invariant Hessians for an arbitrary scalar in harmonic coordinates -/

noncomputable section
open Set Metric Manifold Bundle Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.PoissonHessian
open DifferentialGeometry.Geometry Geometry.Operator Geometry.Connection Geometry.Curvature
  Tensor.Coordinates Tensor0SBundle HarmonicRadius

variable {n : ℕ} {r m L : ℝ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
    {g : SmoothRiemannianMetric (𝓡 n) M} {o : M} {φ : OpenPartialHomeomorph (Coordinates n) M}
local notation "Xn" => Coordinates n
local notation "Ib" => ModelIndex n
local notation "U" => ball (0 : Xn) r

def chartHessianDrift (n : ℕ) (m r : ℝ) :=
  (n : ℝ) * (coordinateConnectionBound n m / r) * modelBasisBound n

theorem chartHessianDrift_nonneg (n : ℕ) (m : ℝ) {r : ℝ} (hr : 0 < r) :
    0 ≤ chartHessianDrift n m r := by
  unfold chartHessianDrift
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (div_nonneg (coordinateConnectionBound_nonneg n m) hr.le)) (modelBasisBound_pos n).le

/-- Ordinary second derivatives in the fixed model basis. -/
def secondEntry (f : Xn → ℝ) (i j : Ib) (z : Xn) :=
  (fderiv ℝ (fderiv ℝ f) z) (modelBasis n i) (modelBasis n j)

private theorem partial_partial_eq_secondEntry (f : Xn → ℝ) {z : Xn} (hf : ContDiffAt ℝ ∞ f z)
    (i j : Ib) : partialDeriv i (partialDeriv j f) z = secondEntry f i j z := by
  let ev := ContinuousLinearMap.apply ℝ ℝ (modelBasis n j)
  have hd := (hf.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  exact DFunLike.congr_fun (ev.hasFDerivAt.comp z hd.hasFDerivAt).fderiv (modelBasis n i)

private theorem chart_hessian_identity (h : IsChart g o r φ) {f : M → ℝ}
    (hf : ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ f (φ '' U)) (z : coordinateBall n r) (i j : Ib) :
    let v (a : Ib) := mfderiv (𝓡 n) (𝓡 n) φ (z : Xn) (modelBasis n a)
    hessFun g f (φ z) (v i) (v j) = secondEntry (f ∘ φ) i j z -
      ∑ k : Ib, chartChristoffel h.coordinateMetric z i j k (z : Xn) *
        partialDeriv k (f ∘ φ) (z : Xn) := by
  let w (y : coordinateBall n r) := f (φ y)
  have heq : EqOn (scalarOnE (I := 𝓡 n) z w) (f ∘ φ) U :=
    (scalarOnE_eq_parameterScalar z w).trans (fun _ hy => parameterScalar_apply w ⟨_,hy⟩)
  have he := hessFun_basis_apply h.coordinateMetric w z i j
  simp only [centeredChartTangentBasis_coordinateBall] at he
  change hessFun g f (φ z) _ _ = _
  change hessFun h.coordinateMetric (fun y : coordinateBall n r => f (φ y)) z
    (modelBasis n i) (modelBasis n j) = _ at he
  have hp := h.hessFun_param hf z (modelBasis n i) (modelBasis n j)
  rw [← hp]
  rw [he,chartHessianTensor_def,chartIteratedPartialDeriv_def]
  have hz : extChartAt (𝓡 n) z z = (z : Xn) := rfl
  simp only [hz,partialDeriv_eqOn (partialDeriv_eqOn heq j) i z.property,
    fun k => partialDeriv_eqOn heq k z.property]
  rw [partial_partial_eq_secondEntry _ ((h.contDiffOn_scalar_comp hf).contDiffAt
    (isOpen_ball.mem_nhds z.property))]

omit [SigmaCompactSpace M] in
private theorem abs_chart_drift_le (h : IsEllipticChart g m L o r φ) (f : Xn → ℝ)
    (z : coordinateBall n r) (i j : Ib) :
    |∑ k : Ib, chartChristoffel h.chart.coordinateMetric z i j k (z : Xn) *
      partialDeriv k f (z : Xn)| ≤ chartHessianDrift n m r * ‖fderiv ℝ f (z : Xn)‖ := by
  have hC := div_nonneg (coordinateConnectionBound_nonneg n m) h.chart.radius_pos.le
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : Ib, (coordinateConnectionBound n m / r) *
        (‖fderiv ℝ f (z : Xn)‖ * modelBasisBound n) := by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul]
      apply mul_le_mul (h.chart.christoffel_bound h.ellipticity z i j k) _ (abs_nonneg _) hC
      exact ((fderiv ℝ f (z : Xn)).le_opNorm (modelBasis n k)).trans
        (mul_le_mul_of_nonneg_left (modelBasis_norm_bounds k).1 (norm_nonneg _))
    _ = _ := by simp [chartHessianDrift,ModelIndex,Coordinates]; ring

/-- Pointwise Hessian comparison for arbitrary smooth scalars. The connection term uses
only the metric's first derivatives and the original scalar's first derivative. -/
theorem abs_secondEntry_le_intrinsic (h : IsEllipticChart g m L o r φ) {f : M → ℝ}
    (hf : ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ f (φ '' U)) (z : coordinateBall n r) (i j : Ib) :
    |secondEntry (f ∘ φ) i j z| ≤ coordinateMetricBound n L *
      Real.sqrt (normSq0S g (φ z) 2 (hessTensorAt g f (φ z))) +
        chartHessianDrift n m r * ‖fderiv ℝ (f ∘ φ) (z : Xn)‖ := by
  let v (k : Ib) := mfderiv (𝓡 n) (𝓡 n) φ (z : Xn) (modelBasis n k)
  let Γ := ∑ k : Ib, chartChristoffel h.chart.coordinateMetric z i j k (z : Xn) *
    partialDeriv k (f ∘ φ) (z : Xn)
  have hi := chart_hessian_identity h.chart hf z i j
  change hessFun g f (φ z) (v i) (v j) = secondEntry (f ∘ φ) i j z - Γ at hi
  have hb (k : Ib) : Real.sqrt (g.inner (φ z) (v k) (v k)) ≤ L*modelBasisBound n := by
    simpa only [h.chart.coordinateMetric_inner] using h.chart.basis_length_le h.ellipticity z k
  have hh := abs_apply_le_norm0S g (φ z) 2 (hessTensorAt g f (φ z))
    (vec2 (I := 𝓡 n) (x := φ z) (v i) (v j))
  rw [hessTensorAt_apply] at hh
  simp only [Fin.prod_univ_two,vec2] at hh
  have hP := mul_le_mul (hb i) (hb j) (Real.sqrt_nonneg _)
    (mul_nonneg h.ellipticity.upper_nonneg (modelBasisBound_pos n).le)
  rw [← sub_add_cancel (secondEntry (f ∘ φ) i j z) Γ,← hi]
  apply (abs_add_le _ _).trans (add_le_add (hh.trans ?_) (abs_chart_drift_le h _ z i j))
  rw [mul_comm (coordinateMetricBound n L)]
  exact mul_le_mul_of_nonneg_left (hP.trans_eq (sq _).symm) (Real.sqrt_nonneg _)

/-- The inverse inequality gives a pointwise Hilbert–Schmidt bound using each of the
ordinary coordinate second derivatives, with the uniform first-derivative correction. -/
theorem intrinsic_hessian_le_coordinate_sum (h : IsEllipticChart g m L o r φ) {f : M → ℝ}
    (hf : ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ f (φ '' U)) (z : coordinateBall n r) :
    Real.sqrt (normSq0S g (φ z) 2 (hessTensorAt g f (φ z))) ≤
      (n : ℝ) ^ 2 * coordinateInverseBound n m *
        ((∑ i : Ib, ∑ j : Ib, |secondEntry (f ∘ φ) i j z|) +
          chartHessianDrift n m r * ‖fderiv ℝ (f ∘ φ) (z : Xn)‖) := by
  let q := h.chart.coordinateMetric
  let w (a : coordinateBall n r) := f (φ a)
  let b := centeredChartTangentBasis (I := 𝓡 n) z
  let T := hessTensorAt q w z
  let S := ∑ i : Ib, ∑ j : Ib, |secondEntry (f ∘ φ) i j z|
  let D := chartHessianDrift n m r * ‖fderiv ℝ (f ∘ φ) (z : Xn)‖
  have hD : 0 ≤ D := mul_nonneg (chartHessianDrift_nonneg n m h.chart.radius_pos) (norm_nonneg _)
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hT (a : Fin 2 → Ib) : |T (fun k => b (a k))| ≤ S+D := by
    have hv : (fun k => b (a k)) = vec2 (I := 𝓡 n) (x := z) (b (a 0)) (b (a 1)) := by
      funext k; fin_cases k <;> rfl
    rw [hv]
    change |hessTensorAt q w z (vec2 (b (a 0)) (b (a 1)))| ≤ _
    rw [hessTensorAt_apply]
    change |hessFun h.chart.coordinateMetric (fun y : coordinateBall n r => f (φ y)) z
      (centeredChartTangentBasis (I := 𝓡 n) z (a 0))
      (centeredChartTangentBasis (I := 𝓡 n) z (a 1))| ≤ _
    simp only [centeredChartTangentBasis_coordinateBall]
    rw [h.chart.hessFun_param hf z (modelBasis n (a 0)) (modelBasis n (a 1)),
      chart_hessian_identity h.chart hf z (a 0) (a 1)]
    apply (abs_sub _ _).trans (add_le_add _ (abs_chart_drift_le h _ z _ _))
    apply (Finset.single_le_sum (f := fun j : Ib => |secondEntry (f ∘ φ) (a 0) j z|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ (a 1))).trans
    exact Finset.single_le_sum (f := fun i : Ib => ∑ j : Ib, |secondEntry (f ∘ φ) i j z|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ (a 0))
  have H := normSq0S_le_of_chart_component_bounds q b (chartInvGramOnE_metricInverseInBasis q z)
    T (coordinateInverseBound_nonneg n m) (add_nonneg hS hD)
    (h.chart.chartInvGram_bound h.ellipticity z) hT
  rw [← h.chart.normSq_hessian_param hf]
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg (mul_nonneg (sq_nonneg _) (coordinateInverseBound_nonneg n m))
    (add_nonneg hS hD), H.trans_eq ?_⟩
  simp only [Fintype.card_fin,finrank_euclideanSpace_fin]
  change _ = ((n : ℝ) ^ 2 * coordinateInverseBound n m * (S+D))^2
  ring

end DifferentialGeometry.PoissonHessian

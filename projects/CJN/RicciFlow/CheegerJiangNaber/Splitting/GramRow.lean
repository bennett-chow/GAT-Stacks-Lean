/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Splitting.RealGram
import RicciFlow.CheegerJiangNaber.Splitting.ToComponent
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The original splitting Gram budget controls each actual Euclidean row
defect. The explicit rank factor records summation of component budgets. -/

noncomputable section
open Set Filter MeasureTheory Bundle Manifold WithLp
open scoped ENNReal ProbabilityTheory Manifold ContDiff
namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Riemannian Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem norm_euclidean_le_sum_abs {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) :
    ‖v‖ ≤ ∑ j, |v j| := by
  apply (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg (fun j _ => abs_nonneg (v j)))).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  simpa only [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg
    (s := Finset.univ) (f := fun j => |v j|) (fun j _ => abs_nonneg (v j))

/-- The actual absolute Gram budget controls the Euclidean Gram-row error.
The only rank loss is the explicit factor from summing the component budgets. -/
theorem IsHarmonicSplittingOnBall.lintegral_gramRow_defect_le
    {g : SmoothRiemannianMetric I M} {k : ℕ} {u : Fin k → M → ℝ}
    {p : M} {r δ : ℝ} (h : IsHarmonicSplittingOnBall g u p r δ) (a : Fin k) :
    (∫⁻ x in riemannianBallOf g p r,
      ‖toLp 2 (fun j => g.inner x (gradFun g (u j) x) (gradFun g (u a) x)) -
        PiLp.single 2 a 1‖ₑ ∂riemannianVolumeMeasure I M g) ≤
      ENNReal.ofReal ((k : ℝ) * δ) *
        riemannianVolumeMeasure I M g (riemannianBallOf g p r) := by
  classical
  let μ := riemannianVolumeMeasure I M g
  let U := riemannianBallOf g p r
  let ν := μ[|U]
  let F := fun x => ‖toLp 2 (fun j =>
    g.inner x (gradFun g (u j) x) (gradFun g (u a) x)) - PiLp.single 2 a 1‖ₑ
  let G := fun j x => ENNReal.ofReal |g.inner x (gradFun g (u j) x)
    (gradFun g (u a) x) - if j = a then 1 else 0|
  have hopen : IsOpen U := isOpen_lt (continuous_riemannianEDist g p) continuous_const
  have hm (j : Fin k) : AEMeasurable (G j) ν :=
    (((((contMDiffOn_inner_gradFun g hopen (h.smooth j) (h.smooth a)).continuousOn).sub
      continuousOn_const).abs).aemeasurable hopen.measurableSet).ennreal_ofReal.smul_measure _
  have hpoint (x : M) : F x ≤ ∑ j, G j x := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => abs_nonneg _)]
    change ‖toLp 2 (fun j => g.inner x (gradFun g (u j) x) (gradFun g (u a) x)) -
      PiLp.single 2 a 1‖ₑ ≤ _
    rw [← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    convert norm_euclidean_le_sum_abs
      (toLp 2 (fun j => g.inner x (gradFun g (u j) x) (gradFun g (u a) x)) -
        PiLp.single 2 a 1) using 1
    apply Finset.sum_congr rfl
    intro j _
    simp only [PiLp.sub_apply, PiLp.single_apply,
      eq_comm]
  have hb : (∫⁻ x, F x ∂ν) ≤ ENNReal.ofReal ((k : ℝ) * δ) := by
    calc
      _ ≤ ∫⁻ x, ∑ j, G j x ∂ν := lintegral_mono hpoint
      _ = ∑ j, ∫⁻ x, G j x ∂ν := lintegral_finsetSum' _ (fun j _ => hm j)
      _ ≤ ∑ _j : Fin k, ENNReal.ofReal δ := Finset.sum_le_sum (fun j _ => (h.gram j a).le)
      _ = _ := by simp [ENNReal.ofReal_mul]
  have heq : (∫⁻ x in U, F x ∂μ) = μ U * ∫⁻ x, F x ∂ν := by
    simp only [ν, ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul, ← mul_assoc]
    rw [ENNReal.mul_inv_cancel (show μ U ≠ 0 from h.mass_ne_zero)
      (show μ U ≠ (∞ : ℝ≥0∞) from h.mass_ne_top), one_mul]
  change (∫⁻ x in U, F x ∂μ) ≤ _
  rw [heq]
  exact (mul_le_mul' le_rfl hb).trans_eq (mul_comm _ _)
end CheegerJiangNaber

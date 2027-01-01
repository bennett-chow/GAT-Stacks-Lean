/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.CongruenceControl
import RicciFlow.CheegerNaber2015.Splitting.Component
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientGram
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientGramDerivative
import DifferentialGeometry.Geometry.Comparison.Distance.Continuity
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Riemannian gradient Gram estimates for a rescaled prefix

A triangular normalization on an observation ball can vary with the radius.
The reference ball at radius two in Cheeger--Naber, Section 3.2, controls the
original coordinates. Integrating on both balls removes the constant Gram
matrix introduced by changing back to the original coordinates.
-/

noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped Matrix Manifold ContDiff NNReal ENNReal ProbabilityTheory Matrix.Norms.Operator

namespace DifferentialGeometry
open Geometry.Operator Geometry.Riemannian Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The Gram matrix of the metric gradients of a real coordinate family. -/
def gradientGram (g : SmoothRiemannianMetric I M) {k : ℕ} (u : Fin k → M → ℝ)
    (x : M) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun a b => g.inner x (gradFun g (u a) x) (gradFun g (u b) x)

/-- Row operations on smooth coordinates act by congruence on the gradient Gram matrix. -/
theorem gradientGram_matrix_rows (g : SmoothRiemannianMetric I M) {k l : ℕ}
    (u : Fin k → M → ℝ) (C : Matrix (Fin l) (Fin k) ℝ) {x : M}
    (hu : ∀ a, MDifferentiableAt I 𝓘(ℝ, ℝ) (u a) x) :
    gradientGram g (fun a y => ∑ b, C a b * u b y) x = C * gradientGram g u x * Cᵀ := by
  ext a b
  exact (congrArg₂ (fun v w => g.inner x v w) (gradFun_matrix_rows g C u hu a)
    (gradFun_matrix_rows g C u hu b)).trans
    (congrArg (fun G : Matrix (Fin l) (Fin l) ℝ => G a b)
      (g.gramMatrix_matrix_rows x (fun j => gradFun g (u j) x) C))

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem error_aestronglyMeasurable {g : SmoothRiemannianMetric I M} {k : ℕ}
    {u : Fin k → M → ℝ} {o : M} {r ε : ℝ} (h : IsComponentSplittingOnBall g u o r ε)
    (a b : Fin k) : AEStronglyMeasurable (fun x => (gradientGram g u x - 1) a b)
      ((riemannianVolumeMeasure I M g)[|riemannianBallOf g o r]) := by
  let U := riemannianBallOf g o r
  have hU : IsOpen U := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hc := (contMDiffOn_inner_gradFun g hU (h.smooth a) (h.smooth b)).continuousOn
  have hconst := continuousOn_const (s := U) (c := (1 : Matrix (Fin k) (Fin k) ℝ) a b)
  exact ((hc.sub hconst).aestronglyMeasurable hU.measurableSet).smul_measure _

private theorem l1_le_of_square {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (f : X → ℝ) (hf : AEStronglyMeasurable f μ) {ε : ℝ} (hε : 0 ≤ ε)
    (h2 : (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ) ≤ ENNReal.ofReal (ε ^ 2)) :
    (∫⁻ x, ‖f x‖ₑ ∂μ) ≤ ENNReal.ofReal ε := by
  rw [← eLpNorm_one_eq_lintegral_enorm hf]
  apply (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp
  rw [ENNReal.rpow_two, ENNReal.rpow_two]
  have hpow := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num) hf
  norm_num only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_two] at hpow
  rw [hpow, ← ENNReal.ofReal_pow hε]
  simpa only [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
    sq_abs] using h2

/-- An actual splitting gives an integrated operator-norm Gram error at most `k² ε`. -/
theorem IsComponentSplittingOnBall.lintegral_gradientGram_sub_one_le
    {g : SmoothRiemannianMetric I M} {k : ℕ} {u : Fin k → M → ℝ} {o : M} {r ε : ℝ}
    (h : IsComponentSplittingOnBall g u o r ε) :
    (∫⁻ x, ‖gradientGram g u x - 1‖ₑ ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o r]) ≤
      k ^ 2 * ENNReal.ofReal ε := by
  let μ := (riemannianVolumeMeasure I M g)[|riemannianBallOf g o r]
  let : IsProbabilityMeasure μ :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite h.mass_ne_zero h.mass_ne_top
  calc
    _ ≤ ∑ a, ∑ b, ∫⁻ x, ‖(gradientGram g u x - 1) a b‖ₑ ∂μ :=
      Matrix.lintegral_opEnorm_le_sum_entries μ _ fun a b =>
        (error_aestronglyMeasurable h a b).aemeasurable.enorm
    _ ≤ ∑ _a : Fin k, ∑ _b : Fin k, ENNReal.ofReal ε := by
      gcongr with a _ b _
      apply l1_le_of_square μ _ (error_aestronglyMeasurable h a b) h.tolerance_pos.le
      simpa only [gradientGram, Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply] using
        (h.gram a b).le
    _ = _ := by simp [nsmul_eq_mul, pow_two, mul_assoc]

/-- For two concentric balls, splitting on the larger ball in the `u` coordinates
and splitting on the reference ball in the `C u` coordinates control the
original Gram entries of `C u` on the larger ball. A relative volume bound
and a small enough tolerance suffice for arbitrary coordinate matrices. -/
theorem lintegral_gradientGram_entry_le_of_reference_splitting
    (g : SmoothRiemannianMetric I M) {k : ℕ} (u : Fin k → M → ℝ)
    (C : Matrix (Fin k) (Fin k) ℝ) {o : M} {s r δ ε : ℝ} (hsr : s ≤ r)
    (hr : IsComponentSplittingOnBall g u o r ε)
    (hs : IsComponentSplittingOnBall g (fun a y => ∑ b, C a b * u b y) o s δ)
    {D : ℝ} (hD : 0 ≤ D)
    (hvol : (riemannianVolumeMeasure I M g) (riemannianBallOf g o r) ≤
      ENNReal.ofReal D * (riemannianVolumeMeasure I M g) (riemannianBallOf g o s))
    (hsmall : (k : ℝ) ^ 2 * (D * ((k : ℝ) ^ 2 * ε)) ≤ 1 / 2) (a b : Fin k) :
    let vol := riemannianVolumeMeasure I M g
    let v := fun a y => ∑ b, C a b * u b y
    (∫⁻ x, ‖(gradientGram g v x - 1) a b‖ₑ ∂vol[|riemannianBallOf g o r]) ≤
      ENNReal.ofReal ((k : ℝ) ^ 2 * δ) +
        (1 + ENNReal.ofReal D) * ENNReal.ofReal (2 * (k : ℝ) ^ 2 * (1 + (k : ℝ) ^ 2 * δ)) *
          ENNReal.ofReal ((k : ℝ) ^ 2 * ε) := by
  let vol := riemannianVolumeMeasure I M g
  let S := riemannianBallOf g o s
  let R := riemannianBallOf g o r
  let μ := vol[|R]
  let ν := vol[|S]
  let v := fun a y => ∑ b, C a b * u b y
  let : IsProbabilityMeasure μ :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite hr.mass_ne_zero hr.mass_ne_top
  let : IsProbabilityMeasure ν :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite hs.mass_ne_zero hs.mass_ne_top
  have hSR : S ⊆ R := riemannianBallOf_mono g o hsr
  have hR : IsOpen R := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hdom : ν ≤ ENNReal.ofReal D • μ := by
    change (vol S)⁻¹ • vol.restrict S ≤ ENNReal.ofReal D • ((vol R)⁻¹ • vol.restrict R)
    rw [smul_smul]
    have hc : (vol S)⁻¹ ≤ ENNReal.ofReal D * (vol R)⁻¹ := by
      apply (ENNReal.le_div_iff_mul_le (Or.inl hr.mass_ne_zero) (Or.inl hr.mass_ne_top)).mpr
      calc
        (vol S)⁻¹ * vol R ≤ (vol S)⁻¹ * (ENNReal.ofReal D * vol S) := mul_le_mul_right hvol _
        _ = _ := by rw [mul_left_comm, ENNReal.inv_mul_cancel hs.mass_ne_zero hs.mass_ne_top,
            mul_one]
    gcongr
  have heq : ∀ᵐ x ∂μ, gradientGram g v x = C * gradientGram g u x * Cᵀ :=
    ProbabilityTheory.ae_cond_of_forall_mem hR.measurableSet fun x hx =>
      gradientGram_matrix_rows g u C fun i =>
        ((hr.smooth i).contMDiffAt (hR.mem_nhds hx)).mdifferentiableAt (by simp)
  have heqν : ∀ᵐ x ∂ν, gradientGram g v x = C * gradientGram g u x * Cᵀ :=
    (Measure.absolutelyContinuous_of_le_smul hdom).ae_le heq
  have hm (t : Finset (Fin k)) : AEMeasurable
      (fun x => t.sup fun i => ∑ j, ‖(gradientGram g v x - 1) i j‖₊) ν := by
    classical
    induction t using Finset.induction_on with
    | empty => simpa only [Finset.sup_empty] using (aemeasurable_const (b := (⊥ : ℝ≥0)))
    | insert a t hat ih =>
      simp only [Finset.sup_insert]
      exact (Finset.aemeasurable_fun_sum _ fun j _ =>
        (error_aestronglyMeasurable hs a j).aemeasurable.nnnorm).max ih
  have hm' : AEMeasurable (fun x => ‖gradientGram g v x - 1‖ₑ) ν := by
    simp only [enorm_eq_nnnorm, Matrix.linfty_opNNNorm_def]
    exact ENNReal.continuous_coe.measurable.comp_aemeasurable (hm Finset.univ)
  have hmeas : AEMeasurable (fun x => ‖C * gradientGram g u x * Cᵀ - 1‖ₑ) ν :=
    hm'.congr (heqν.mono fun x hx => congrArg (fun T : Matrix (Fin k) (Fin k) ℝ => ‖T - 1‖ₑ) hx)
  have h := Matrix.lintegral_congruence_sub_one_le_reference μ ν (gradientGram g u) C hdom hmeas
  have hμeq := lintegral_congr_ae (heq.mono fun x hx =>
    congrArg (fun T : Matrix (Fin k) (Fin k) ℝ => ‖T - 1‖ₑ) hx)
  have hνeq := lintegral_congr_ae (heqν.mono fun x hx =>
    congrArg (fun T : Matrix (Fin k) (Fin k) ℝ => ‖T - 1‖ₑ) hx)
  have hright : (∫⁻ x, ‖gradientGram g u x - 1‖ₑ ∂μ) ≤ ENNReal.ofReal ((k : ℝ) ^ 2 * ε) := by
    simpa only [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast] using hr.lintegral_gradientGram_sub_one_le
  have hleft : (∫⁻ x, ‖gradientGram g v x - 1‖ₑ ∂ν) ≤ ENNReal.ofReal ((k : ℝ) ^ 2 * δ) := by
    simpa only [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast] using hs.lintegral_gradientGram_sub_one_le
  have hη := mul_nonneg hD (mul_nonneg (sq_nonneg (k : ℝ)) hr.tolerance_pos.le)
  have hθ := mul_nonneg (sq_nonneg (k : ℝ)) hs.tolerance_pos.le
  have hcoef := Matrix.opNorm_product_le_of_reference_errors ν C (gradientGram g u) hη hθ
    hsmall (calc
      _ ≤ ∫⁻ x, ‖gradientGram g u x - 1‖ₑ ∂(ENNReal.ofReal D • μ) := lintegral_mono' hdom le_rfl
      _ ≤ _ := by
        rw [lintegral_smul_measure, smul_eq_mul, ENNReal.ofReal_mul hD]
        exact mul_le_mul_right hright _) (hνeq.symm.le.trans hleft) hmeas
  have hc := ENNReal.ofReal_le_ofReal hcoef
  rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm] at hc
  change (∫⁻ x, ‖(gradientGram g v x - 1) a b‖ₑ ∂μ) ≤ _
  calc
    _ ≤ ∫⁻ x, ‖gradientGram g v x - 1‖ₑ ∂μ := lintegral_mono fun x =>
      Matrix.enorm_entry_le_opEnorm _ a b
    _ ≤ _ := by
      rw [← hμeq, ← hνeq] at h
      apply h.trans
      gcongr

end DifferentialGeometry

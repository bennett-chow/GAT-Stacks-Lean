/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.RicciLimit.ComponentSplittingRealErrors
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientGram
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.HessianRows
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.Metric.TensorRows
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.Operator.LocalHarmonicCombination
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.LinearAlgebra.MatrixRowPerturbation

/-! Component splitting is stable under a small constant matrix perturbation. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Finset
open scoped Manifold ContDiff ProbabilityTheory ENNReal Matrix.Norms.Operator
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian Tensor0SBundle Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem matrix_row_square_le {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (a : Fin k) : (∑ b, A a b ^ 2) ≤ ‖A‖ ^ 2 := by
  calc
    _ = ∑ b, ‖A a b‖ ^ 2 := by simp only [Real.norm_eq_abs, sq_abs]
    _ ≤ (∑ b, ‖A a b‖) ^ 2 := sum_sq_le_sq_sum_of_nonneg fun b _ => norm_nonneg _
    _ ≤ ‖A‖ ^ 2 := (sq_le_sq₀ (sum_nonneg fun b _ => norm_nonneg _) (norm_nonneg _)).2
      (Matrix.sum_norm_row_le_linfty_opNorm A a)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A matrix within delta of the identity preserves actual component splitting
with an explicit dimensional loss. No triangularity, invertibility, curvature,
or absolute volume bound is needed. The empty coordinate family is included. -/
theorem IsComponentSplittingOnBall.matrix_of_norm_sub_one_le
    {g : SmoothRiemannianMetric I M} {k : ℕ} {u : Fin k → M → ℝ}
    {o : M} {r δ : ℝ} (hu : IsComponentSplittingOnBall g u o r δ)
    (hδ : δ ≤ 1) (A : Matrix (Fin k) (Fin k) ℝ) (hA : ‖A - 1‖ ≤ δ) :
    IsComponentSplittingOnBall g (fun a y => ∑ b, A a b * u b y)
      o r (32 * ((k : ℝ) + 1) * δ) := by
  let vol := riemannianVolumeMeasure I M g
  let U := riemannianBallOf g o r
  let μ := vol[|U]
  let v := fun a y => ∑ b, A a b * u b y
  let T := 32 * ((k : ℝ) + 1) * δ
  have hδ0 : 0 < δ := hu.tolerance_pos
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have hT : 0 < T := by dsimp [T]; positivity
  let : IsProbabilityMeasure μ :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite hu.mass_ne_zero hu.mass_ne_top
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hU : IsOpen U := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hv (a : Fin k) := contMDiffOn_harmonic_combination g u hU hu.smooth hu.harmonic (A a)
  have hmd (x : M) (hx : x ∈ U) (a : Fin k) :
      MDifferentiableAt I 𝓘(ℝ, ℝ) (u a) x :=
    ((hu.smooth a).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hnorm (a : Fin k) : ‖A‖ ≤ 2 := by
    let : Nonempty (Fin k) := ⟨a⟩
    calc
      _ = ‖(A - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ ‖A - 1‖ + ‖(1 : Matrix (Fin k) (Fin k) ℝ)‖ := norm_add_le _ _
      _ ≤ 2 := by rw [norm_one]; linarith
  have hpoint (x : M) (hx : x ∈ U) :=
    Matrix.row_norm_and_pairing_error_le_of_sub_one A (fun a => gradFun g (u a) x)
      hA (hu.gradient · x hx)
  have hgrad (a : Fin k) (x : M) (hx : x ∈ U) :
      Real.sqrt (g.inner x (gradFun g (v a) x) (gradFun g (v a) x)) ≤ 1 + T := by
    change ‖gradFun g (v a) x‖ ≤ 1 + T
    rw [gradFun_matrix_rows g A u (hmd x hx)]
    have hh := (hpoint x hx).1 a
    have hs : δ ^ 2 ≤ δ := by nlinarith
    apply hh.trans
    dsimp [T]
    nlinarith [mul_nonneg hk hδ0.le]
  let G := fun a b x => g.inner x (gradFun g (u a) x) (gradFun g (u b) x) -
    if a = b then 1 else 0
  let F := fun a b x => g.inner x (gradFun g (v a) x) (gradFun g (v b) x) -
    if a = b then 1 else 0
  have hpair (a b : Fin k) (x : M) (hx : x ∈ U) :
      |F a b x - G a b x| ≤ 12 * δ := by
    have hh := (hpoint x hx).2 a b
    have he : F a b x - G a b x =
        inner ℝ (∑ j, A a j • gradFun g (u j) x)
          (∑ j, A b j • gradFun g (u j) x) -
          inner ℝ (gradFun g (u a) x) (gradFun g (u b) x) := by
      dsimp only [F, G, v]
      rw [gradFun_matrix_rows g A u (hmd x hx), gradFun_matrix_rows g A u (hmd x hx)]
      change (inner ℝ (∑ j, A a j • gradFun g (u j) x)
        (∑ j, A b j • gradFun g (u j) x) - (if a = b then (1 : ℝ) else 0)) -
        (inner ℝ (gradFun g (u a) x) (gradFun g (u b) x) -
          (if a = b then (1 : ℝ) else 0)) = _
      ring
    rw [he]
    refine hh.trans ?_
    have htwo : (1 + δ) ^ 2 ≤ 4 := by nlinarith
    have hthree : δ * (2 + δ) ≤ 3 * δ := by nlinarith
    calc
      _ ≤ (3 * δ) * 4 := mul_le_mul hthree htwo (sq_nonneg _) (by positivity)
      _ = _ := by ring
  have hsq (a b : Fin k) (x : M) (hx : x ∈ U) :
      F a b x ^ 2 ≤ 2 * G a b x ^ 2 + 288 * δ ^ 2 := by
    have hh := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ 12 * δ)).2 (hpair a b x hx)
    rw [sq_abs] at hh
    nlinarith [sq_nonneg (F a b x - 2 * G a b x)]
  have hsqbound (a b : Fin k) : (∫⁻ x, ENNReal.ofReal (F a b x ^ 2) ∂μ) ≤
      ENNReal.ofReal (290 * δ ^ 2) := by
    have hi := (hu.real_error_bounds.1 a b).2.1
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal (2 * G a b x ^ 2 + 288 * δ ^ 2) ∂μ := by
        apply lintegral_mono_ae
        exact ProbabilityTheory.ae_cond_of_forall_mem hU.measurableSet fun x hx =>
          ENNReal.ofReal_le_ofReal (hsq a b x hx)
      _ = 2 * (∫⁻ x, ENNReal.ofReal (G a b x ^ 2) ∂μ) + ENNReal.ofReal (288 * δ ^ 2) := by
        have he (x : M) : ENNReal.ofReal (2 * G a b x ^ 2 + 288 * δ ^ 2) =
            2 * ENNReal.ofReal (G a b x ^ 2) + ENNReal.ofReal (288 * δ ^ 2) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num
        simp_rw [he]
        rw [lintegral_add_left' (hi.aestronglyMeasurable.aemeasurable.ennreal_ofReal.const_mul _),
          lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
        simp only [lintegral_const, measure_univ, mul_one]
        rfl
      _ ≤ 2 * ENNReal.ofReal (δ ^ 2) + ENNReal.ofReal (288 * δ ^ 2) :=
        add_le_add (mul_le_mul_right (hu.gram a b).le _) le_rfl
      _ = _ := by
        rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
  let H := fun a x => normSq0S g x 2 (hessTensorAt g (u a) x)
  have hHmeas (a : Fin k) : AEMeasurable (fun x => ENNReal.ofReal (H a x)) μ :=
    (hu.real_error_bounds.2 a).1.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hH (a : Fin k) (x : M) (hx : x ∈ U) :
      normSq0S g x 2 (hessTensorAt g (v a) x) ≤ 4 * ∑ b, H b x := by
    rw [hessTensorAt_matrix_rows g A u
      (fun b => ((hu.smooth b).contMDiffAt (hU.mem_nhds hx)).of_le (by simp))]
    have hn2 : ‖A‖ ^ 2 ≤ (2 : ℝ) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by norm_num)).2 (hnorm a)
    norm_num at hn2
    exact (normSq0S_sum_smul_le g x (A a) _).trans
      (mul_le_mul_of_nonneg_right ((matrix_row_square_le A a).trans hn2)
        (sum_nonneg fun b _ => normSq0S_nonneg g x 2 _))
  have hHbound (a : Fin k) : ENNReal.ofReal (r ^ 2) *
      (∫⁻ x, ENNReal.ofReal (normSq0S g x 2 (hessTensorAt g (v a) x)) ∂μ) ≤
        ENNReal.ofReal (4 * (k : ℝ) * δ ^ 2) := by
    calc
      _ ≤ ENNReal.ofReal (r ^ 2) * ∫⁻ x, ENNReal.ofReal (4 * ∑ b, H b x) ∂μ := by
        apply mul_le_mul_right
        apply lintegral_mono_ae
        exact ProbabilityTheory.ae_cond_of_forall_mem hU.measurableSet fun x hx =>
          ENNReal.ofReal_le_ofReal (hH a x hx)
      _ = 4 * ∑ b : Fin k, ENNReal.ofReal (r ^ 2) * ∫⁻ x, ENNReal.ofReal (H b x) ∂μ := by
        have he (x : M) : ENNReal.ofReal (∑ b, H b x) = ∑ b, ENNReal.ofReal (H b x) :=
          ENNReal.ofReal_sum_of_nonneg (fun b _ =>
            show 0 ≤ H b x from normSq0S_nonneg g x 2 _)
        simp_rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), he]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_finsetSum' _ (fun b _ => hHmeas b)]
        simp only [ENNReal.ofReal_ofNat, ← Finset.mul_sum]
        ring
      _ ≤ 4 * ∑ _b : Fin k, ENNReal.ofReal (δ ^ 2) :=
        mul_le_mul_right (Finset.sum_le_sum fun b _ => (hu.hessian b).le) _
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_ofNat (n := 4),
          ← ENNReal.ofReal_mul hk,
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
        congr 1
        ring
  refine ⟨hu.radius_pos, hT, hu.mass_ne_zero, hu.mass_ne_top,
    fun a => (hv a).1, fun a => (hv a).2, hgrad, ?_, ?_⟩
  · intro a b
    apply (hsqbound a b).trans_lt
    apply (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hT)).2
    dsimp [T]
    nlinarith [sq_pos_of_pos hδ0, mul_nonneg hk (sq_nonneg δ), sq_nonneg ((k : ℝ) * δ)]
  · intro a
    apply (hHbound a).trans_lt
    apply (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hT)).2
    dsimp [T]
    nlinarith [sq_pos_of_pos hδ0, mul_nonneg hk (sq_nonneg δ), sq_nonneg ((k : ℝ) * δ)]
end DifferentialGeometry

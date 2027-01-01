/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Splitting.RealGram
import RicciFlow.CheegerJiangNaber.Splitting.ToComponent
import RicciFlow.CheegerJiangNaber.Transformation.Contract
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientGram
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.HessianRows
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.Metric.TensorRows
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.Operator.LocalHarmonicCombination
import RicciFlow.Analysis.LinearAlgebra.EuclideanMatrixPerturbation

/-! Near-identity matrix stability in the full CJN splitting convention.
The bounds retain absolute Gram error, joint differential norm, and total Hessian energy. -/

noncomputable section
open Finset WithLp
open scoped Matrix.Norms.Operator
open Bundle Manifold Set MeasureTheory Matrix
open scoped Manifold ContDiff ProbabilityTheory ENNReal
namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Connection Geometry.Riemannian
  Tensor0SBundle Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A near-identity coordinate transformation preserves all CJN splitting
bounds with a linear dimensional loss, including the joint differential
and total Hessian bounds. No curvature or noncollapse condition is needed. -/
theorem IsHarmonicSplittingOnBall.matrix_of_norm_sub_one_le
    {g : SmoothRiemannianMetric I M} {k : ℕ} {u : Fin k → M → ℝ}
    {o : M} {r δ : ℝ} (hu : IsHarmonicSplittingOnBall g u o r δ)
    (hδ : δ ≤ 1) (A : Matrix (Fin k) (Fin k) ℝ) (hA : ‖A - 1‖ ≤ δ) :
    IsHarmonicSplittingOnBall g (transformCoordinates A u) o r
      (32 * ((k : ℝ) + 1) * δ) := by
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
  have hdiff (x : M) (hx : x ∈ U) (w : TangentSpace I x) :
      ‖toLp 2 (fun a => mvfderiv I (v a) x w)‖ ≤
        (1 + T) * Real.sqrt (g.inner x w w) := by
    have he (a : Fin k) : mvfderiv I (v a) x w =
        ∑ b, A a b * mvfderiv I (u b) x w := by
      have hi : g.inner x (gradFun g (v a) x) w = mvfderiv I (v a) x w :=
        inner_gradFun g (v a) x w
      rw [← hi]
      rw [gradFun_matrix_rows g A u (hmd x hx)]
      simp only [map_sum, _root_.sum_apply, map_smul, _root_.smul_apply, inner_gradFun]
      rfl
    have hb := Matrix.norm_toLp_mulVec_le_of_sub_one A
      (fun a => mvfderiv I (u a) x w) hA
    simp_rw [he]
    change ‖toLp 2 (A *ᵥ (fun a => mvfderiv I (u a) x w))‖ ≤ _
    apply hb.trans
    calc
      _ ≤ (1 + (k : ℝ) * δ) * ((1 + δ) * Real.sqrt (g.inner x w w)) :=
        mul_le_mul_of_nonneg_left (hu.differential x hx w) (by positivity)
      _ = ((1 + (k : ℝ) * δ) * (1 + δ)) * Real.sqrt (g.inner x w w) :=
        (mul_assoc _ _ _).symm
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
        dsimp [T]
        nlinarith [mul_nonneg hk hδ0.le,
          mul_le_mul_of_nonneg_left (show δ ^ 2 ≤ δ by nlinarith) hk]
  have hpoint (x : M) (hx : x ∈ U) :=
    Matrix.row_norm_and_pairing_error_le_of_sub_one A (fun a => gradFun g (u a) x)
      hA (hu.gradient · x hx)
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
      dsimp only [F, G, v, transformCoordinates]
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
  have hgram (a b : Fin k) : (∫⁻ x, ENNReal.ofReal |F a b x| ∂μ) < ENNReal.ofReal T := by
    have hGmeas : AEMeasurable (fun x => ENNReal.ofReal |G a b x|) μ :=
      (hu.real_gram_bounds a b).1.norm.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal |G a b x| + ENNReal.ofReal (12 * δ) ∂μ := by
        apply lintegral_mono_ae
        apply ProbabilityTheory.ae_cond_of_forall_mem hU.measurableSet
        intro x hx
        rw [← ENNReal.ofReal_add (abs_nonneg _) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have ht := abs_add_le (F a b x - G a b x) (G a b x)
        have hh := hpair a b x hx
        rw [sub_add_cancel] at ht
        linarith
      _ = (∫⁻ x, ENNReal.ofReal |G a b x| ∂μ) + ENNReal.ofReal (12 * δ) := by
        rw [lintegral_add_left' hGmeas]
        simp only [lintegral_const, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal δ + ENNReal.ofReal (12 * δ) := add_le_add (hu.gram a b).le le_rfl
      _ = ENNReal.ofReal (13 * δ) := by
        rw [← ENNReal.ofReal_add hδ0.le (by positivity)]
        congr 1
        ring
      _ < _ := by
        apply (ENNReal.ofReal_lt_ofReal_iff hT).2
        dsimp [T]
        nlinarith [mul_nonneg hk hδ0.le]
  let H := fun a x => normSq0S g x 2 (hessTensorAt g (u a) x)
  have hH (a : Fin k) (x : M) (hx : x ∈ U) :
      normSq0S g x 2 (hessTensorAt g (v a) x) ≤ 4 * ∑ b, H b x := by
    rw [hessTensorAt_matrix_rows g A u
      (fun b => ((hu.smooth b).contMDiffAt (hU.mem_nhds hx)).of_le (by simp))]
    have hn2 : ‖A‖ ^ 2 ≤ (2 : ℝ) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by norm_num)).2 (hnorm a)
    have hrow : (∑ b, A a b ^ 2) ≤ ‖A‖ ^ 2 := by
      calc
        _ = ∑ b, ‖A a b‖ ^ 2 := by simp only [Real.norm_eq_abs, sq_abs]
        _ ≤ (∑ b, ‖A a b‖) ^ 2 := sum_sq_le_sq_sum_of_nonneg fun b _ => norm_nonneg _
        _ ≤ ‖A‖ ^ 2 := (sq_le_sq₀ (sum_nonneg fun b _ => norm_nonneg _) (norm_nonneg _)).2
          (Matrix.sum_norm_row_le_linfty_opNorm A a)
    norm_num at hn2
    exact (normSq0S_sum_smul_le g x (A a) _).trans
      (mul_le_mul_of_nonneg_right (hrow.trans hn2)
        (sum_nonneg fun b _ => normSq0S_nonneg g x 2 _))
  have hHtotal (x : M) (hx : x ∈ U) :
      (∑ a, ENNReal.ofReal (normSq0S g x 2 (hessTensorAt g (v a) x))) ≤
        ENNReal.ofReal (4 * (k : ℝ)) * ∑ b, ENNReal.ofReal (H b x) := by
    calc
      _ ≤ ∑ _a : Fin k, ENNReal.ofReal (4 * ∑ b, H b x) :=
        sum_le_sum fun a _ => ENNReal.ofReal_le_ofReal (hH a x hx)
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
          ENNReal.ofReal_sum_of_nonneg (fun b _ => normSq0S_nonneg g x 2 _)]
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_natCast]
        ring
  refine ⟨hu.radius_pos, hT, hu.mass_ne_zero, hu.mass_ne_top,
    fun a => (hv a).1, fun a => (hv a).2, hgram, hdiff, ?_⟩
  calc
    _ ≤ ENNReal.ofReal (r ^ 2) *
        ∫⁻ x, ENNReal.ofReal (4 * (k : ℝ)) * ∑ b, ENNReal.ofReal (H b x) ∂μ := by
      apply mul_le_mul_right
      apply lintegral_mono_ae
      exact ProbabilityTheory.ae_cond_of_forall_mem hU.measurableSet hHtotal
    _ = ENNReal.ofReal (4 * (k : ℝ)) *
        (ENNReal.ofReal (r ^ 2) * ∫⁻ x, ∑ b, ENNReal.ofReal (H b x) ∂μ) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_left_comm]
    _ ≤ ENNReal.ofReal (4 * (k : ℝ)) * ENNReal.ofReal (δ ^ 2) :=
      mul_le_mul' le_rfl hu.hessian.le
    _ = ENNReal.ofReal (4 * (k : ℝ) * δ ^ 2) :=
      (ENNReal.ofReal_mul (by positivity)).symm
    _ < ENNReal.ofReal (T ^ 2) := by
      apply (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hT)).2
      dsimp [T]
      nlinarith [sq_pos_of_pos hδ0, mul_nonneg hk (sq_nonneg δ), sq_nonneg ((k : ℝ) * δ)]

end CheegerJiangNaber

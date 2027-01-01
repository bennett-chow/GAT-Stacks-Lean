/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Matrix.WeightedPolarCenter
import RicciFlow.Analysis.Matrix.PolarDerivative
/-! # Smooth families of weighted polar centers

The canonical weighted center is smooth wherever the actual weighted mean is
invertible. For differentiable samples and weights summing to one near the point,
the derivative is bounded by

`(1 - δ)⁻¹ * (∑ i, w i * |dB i|F + δ * ∑ i, |dw i|)`.

The anchor is used only at the point where the derivative is evaluated; it is
not an extra argument of the center and needs no regularity. Normalization is
differentiated to prove `∑ dw i = 0`, so the weight term is controlled by the
cluster radius rather than by the size of the matrices themselves.
-/

open scoped MatrixOrder Matrix.Norms.L2Operator Topology ContDiff
open Filter
namespace Matrix
variable {n ι E : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Smooth input weights and samples give a smooth canonical center at each invertible mean. -/
lemma contDiffAt_weightedPolarCenter {w : ι → E → ℝ} {B : ι → E → Matrix n n ℝ} {x : E}
    (hw : ∀ i, ContDiffAt ℝ ∞ (w i) x) (hB : ∀ i, ContDiffAt ℝ ∞ (B i) x)
    (hM : IsUnit (weightedMean (fun i => w i x) (fun i => B i x))) :
    ContDiffAt ℝ ∞ (fun y => weightedPolarCenter (fun i => w i y) (fun i => B i y)) x := by
  apply (contDiffAt_polarFactor hM).comp x
  exact ContDiffAt.sum fun i _ => (hw i).smul (hB i)

omit [Fintype n] [DecidableEq n] in
/-- The actual derivative of the finite weighted matrix mean is given by the product rule. -/
lemma fderiv_weightedMean_apply [Finite n] {w : ι → E → ℝ} {B : ι → E → Matrix n n ℝ} {x : E}
    (hw : ∀ i, DifferentiableAt ℝ (w i) x) (hB : ∀ i, DifferentiableAt ℝ (B i) x)
    (v : E) :
    fderiv ℝ (fun y => weightedMean (fun i => w i y) (fun i => B i y)) x v =
      ∑ i, (w i x • fderiv ℝ (B i) x v + (fderiv ℝ (w i) x v) • B i x) := by
  classical
  let := Fintype.ofFinite n
  unfold weightedMean
  rw [fderiv_fun_sum (u := Finset.univ) (A := fun i y => w i y • B i y)
    (fun i _ => (hw i).fun_smul (hB i))]
  simp only [_root_.sum_apply, fderiv_fun_smul (hw _) (hB _),
    _root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.smulRight_apply]

open scoped Matrix.Norms.Frobenius in
/-- The anchored weighted-variation estimate uses only nonnegative weights and
cancellation of the weight variations. It applies to ordinary or covariant variations. -/
lemma frobeniusNorm_weightedVariation_le (w dw : ι → ℝ)
    (B dB : ι → Matrix n n ℝ) (hw : ∀ i, 0 ≤ w i) (hdw : ∑ i, dw i = 0)
    (R : Matrix n n ℝ) {δ : ℝ} (hnear : ∀ i, frobeniusNorm (B i - R) ≤ δ) :
    frobeniusNorm (∑ i, (w i • dB i + dw i • B i)) ≤
      (∑ i, w i * frobeniusNorm (dB i)) + δ * ∑ i, |dw i| := by
  have heq : (∑ i, (w i • dB i + dw i • B i)) =
      (∑ i, w i • dB i) + ∑ i, dw i • (B i - R) := by
    simp only [smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_smul, hdw, zero_smul, sub_zero]
  rw [heq]
  change ‖(∑ i, w i • dB i) + ∑ i, dw i • (B i - R)‖ ≤ _
  calc
    _ ≤ ‖∑ i, w i • dB i‖ + ‖∑ i, dw i • (B i - R)‖ := norm_add_le _ _
    _ ≤ (∑ i, ‖w i • dB i‖) + ∑ i, ‖dw i • (B i - R)‖ :=
      add_le_add (norm_sum_le _ _) (norm_sum_le _ _)
    _ = (∑ i, w i * frobeniusNorm (dB i)) +
        ∑ i, |dw i| * frobeniusNorm (B i - R) := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw _), frobeniusNorm]
    _ ≤ (∑ i, w i * frobeniusNorm (dB i)) + ∑ i, |dw i| * δ := by
      exact add_le_add le_rfl (Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hnear i) (abs_nonneg (dw i)))
    _ = _ := by rw [← Finset.sum_mul, mul_comm (∑ i, |dw i|) δ]

/-- The derivative of a locally normalized weighted mean has the anchored cluster estimate. -/
lemma frobeniusNorm_fderiv_weightedMean_le {w : ι → E → ℝ} {B : ι → E → Matrix n n ℝ} {x : E}
    (hw : ∀ i, DifferentiableAt ℝ (w i) x) (hB : ∀ i, DifferentiableAt ℝ (B i) x)
    (hw0 : ∀ i, 0 ≤ w i x) (hs : ∀ᶠ y in 𝓝 x, ∑ i, w i y = 1)
    (R : Matrix n n ℝ) {δ : ℝ} (hnear : ∀ i, frobeniusNorm (B i x - R) ≤ δ) (v : E) :
    frobeniusNorm (fderiv ℝ
      (fun y => weightedMean (fun i => w i y) (fun i => B i y)) x v) ≤
      (∑ i, w i x * frobeniusNorm (fderiv ℝ (B i) x v)) +
        δ * ∑ i, |fderiv ℝ (w i) x v| := by
  rw [fderiv_weightedMean_apply hw hB]
  apply frobeniusNorm_weightedVariation_le _ _ _ _ hw0 _ R hnear
  have heq : (fun y => ∑ i, w i y) =ᶠ[𝓝 x] (fun _ => 1) := hs
  have he := congrArg (fun D : E →L[ℝ] ℝ => D v) heq.fderiv_eq
  rw [fderiv_fun_sum (fun i _ => hw i), fderiv_const_apply] at he
  simpa only [_root_.sum_apply, _root_.zero_apply] using he

/-- The sharp polar bound gives the varying-weight and varying-sample center estimate. -/
lemma frobeniusNorm_fderiv_weightedPolarCenter_le {w : ι → E → ℝ} {B : ι → E → Matrix n n ℝ} {x : E}
    (hw : ∀ i, DifferentiableAt ℝ (w i) x) (hB : ∀ i, DifferentiableAt ℝ (B i) x)
    (hw0 : ∀ i, 0 ≤ w i x) (hs : ∀ᶠ y in 𝓝 x, ∑ i, w i y = 1)
    {R : Matrix n n ℝ} (hR : R ∈ orthogonalGroup n ℝ) {δ : ℝ} (hδ : δ < 1)
    (hnear : ∀ i, frobeniusNorm (B i x - R) ≤ δ) (v : E) :
    frobeniusNorm (fderiv ℝ
      (fun y => weightedPolarCenter (fun i => w i y) (fun i => B i y)) x v) ≤
      (1 - δ)⁻¹ * ((∑ i, w i x * frobeniusNorm (fderiv ℝ (B i) x v)) +
        δ * ∑ i, |fderiv ℝ (w i) x v|) := by
  let M : E → Matrix n n ℝ := fun y => weightedMean (fun i => w i y) (fun i => B i y)
  have hM : IsUnit (M x) := isUnit_weightedMean_of_cluster _ _ hw0 hs.self_of_nhds hR hδ hnear
  have hdM : DifferentiableAt ℝ M x :=
    DifferentiableAt.fun_sum fun i _ => (hw i).fun_smul (hB i)
  have hdP := (contDiffAt_polarFactor hM).differentiableAt (by simp)
  change frobeniusNorm (fderiv ℝ (polarFactor ∘ M) x v) ≤ _
  rw [fderiv_comp x hdP hdM, ContinuousLinearMap.comp_apply]
  have hb : (1 - δ) • (1 : Matrix n n ℝ) ≤ CFC.sqrt ((M x)ᴴ * M x) :=
    smul_one_le_sqrt_gram_of_near_orthogonal hM hR ((l2_opNorm_le_frobeniusNorm _).trans
      (frobeniusNorm_weightedMean_sub_le _ _ hw0 hs.self_of_nhds R hnear))
  exact (frobeniusNorm_fderiv_polarFactor_le hM (by linarith) hb _).trans
    (mul_le_mul_of_nonneg_left (frobeniusNorm_fderiv_weightedMean_le hw hB hw0 hs R hnear v)
      (by positivity))
end Matrix

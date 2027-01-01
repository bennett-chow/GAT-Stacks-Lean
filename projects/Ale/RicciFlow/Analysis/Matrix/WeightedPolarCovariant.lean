/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted for new contributions by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Matrix.PolarCovariantDerivative
import RicciFlow.Analysis.Matrix.WeightedPolarHilbertSchmidt

/-! # Covariant variations of weighted polar centers

In arbitrary orthonormal coordinates, a metric connection contributes one
skew coefficient in each base direction. Infinitesimal equivariance allows the
sharp polar estimate to be applied directly to `dM + K M`, and the weight
cancellation remains unchanged. The full finite-direction estimate uses
Minkowski and has no dimension or branch-count loss.
-/

open scoped Matrix.Norms.L2Operator MatrixOrder Topology
open Filter
namespace Matrix
variable {n ι E : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The anchored mean estimate holds with any common target connection
coefficient. No differentiability of that coefficient is needed at the point. -/
theorem frobeniusNorm_fderiv_weightedMean_add_mul_le
    {w : ι → E → ℝ} {B : ι → E → Matrix n n ℝ} {x : E}
    (hw : ∀ i, DifferentiableAt ℝ (w i) x) (hB : ∀ i, DifferentiableAt ℝ (B i) x)
    (hw0 : ∀ i, 0 ≤ w i x) (hs : ∀ᶠ y in 𝓝 x, ∑ i, w i y = 1)
    (R : Matrix n n ℝ) {δ : ℝ} (hnear : ∀ i, frobeniusNorm (B i x - R) ≤ δ)
    (K : Matrix n n ℝ) (v : E) :
    frobeniusNorm (fderiv ℝ
      (fun y => weightedMean (fun i => w i y) (fun i => B i y)) x v +
      K * weightedMean (fun i => w i x) (fun i => B i x)) ≤
      (∑ i, w i x * frobeniusNorm (fderiv ℝ (B i) x v + K * B i x)) +
        δ * ∑ i, |fderiv ℝ (w i) x v| := by
  rw [fderiv_weightedMean_apply hw hB]
  have heq : (∑ i, (w i x • fderiv ℝ (B i) x v + (fderiv ℝ (w i) x v) • B i x)) +
      K * weightedMean (fun i => w i x) (fun i => B i x) =
      ∑ i, (w i x • (fderiv ℝ (B i) x v + K * B i x) +
        (fderiv ℝ (w i) x v) • B i x) := by
    simp only [weightedMean, Finset.mul_sum, Matrix.mul_smul, smul_add, Finset.sum_add_distrib]
    abel
  rw [heq]
  apply frobeniusNorm_weightedVariation_le _ _ _ _ hw0 _ R hnear
  have hz : (fun y => ∑ i, w i y) =ᶠ[𝓝 x] (fun _ => 1) := hs
  have hd := congrArg (fun D : E →L[ℝ] ℝ => D v) hz.fderiv_eq
  rw [fderiv_fun_sum (fun i _ => hw i), fderiv_const_apply] at hd
  simpa only [_root_.sum_apply, _root_.zero_apply] using hd

/-- The sharp directional center estimate in arbitrary orthonormal coordinates,
with the actual skew connection term retained on both sides. -/
theorem frobeniusNorm_fderiv_weightedPolarCenter_add_skew_mul_le
    {w : ι → E → ℝ} {B : ι → E → Matrix n n ℝ} {x : E}
    (hw : ∀ i, DifferentiableAt ℝ (w i) x) (hB : ∀ i, DifferentiableAt ℝ (B i) x)
    (hw0 : ∀ i, 0 ≤ w i x) (hs : ∀ᶠ y in 𝓝 x, ∑ i, w i y = 1)
    {R : Matrix n n ℝ} (hR : R ∈ orthogonalGroup n ℝ) {δ : ℝ} (hδ : δ < 1)
    (hnear : ∀ i, frobeniusNorm (B i x - R) ≤ δ)
    {K : Matrix n n ℝ} (hK : Kᵀ = -K) (v : E) :
    frobeniusNorm (fderiv ℝ
      (fun y => weightedPolarCenter (fun i => w i y) (fun i => B i y)) x v +
      K * weightedPolarCenter (fun i => w i x) (fun i => B i x)) ≤
      (1 - δ)⁻¹ * ((∑ i, w i x * frobeniusNorm (fderiv ℝ (B i) x v + K * B i x)) +
        δ * ∑ i, |fderiv ℝ (w i) x v|) := by
  let M : E → Matrix n n ℝ := fun y => weightedMean (fun i => w i y) (fun i => B i y)
  have hM : IsUnit (M x) := isUnit_weightedMean_of_cluster _ _ hw0 hs.self_of_nhds hR hδ hnear
  have hdM : DifferentiableAt ℝ M x :=
    DifferentiableAt.fun_sum fun i _ => (hw i).fun_smul (hB i)
  have hdP := (contDiffAt_polarFactor hM).differentiableAt (by simp)
  change frobeniusNorm (fderiv ℝ (polarFactor ∘ M) x v + K * polarFactor (M x)) ≤ _
  rw [fderiv_comp x hdP hdM, ContinuousLinearMap.comp_apply]
  have hb : (1 - δ) • (1 : Matrix n n ℝ) ≤ CFC.sqrt ((M x)ᴴ * M x) :=
    smul_one_le_sqrt_gram_of_near_orthogonal hM hR ((l2_opNorm_le_frobeniusNorm _).trans
      (frobeniusNorm_weightedMean_sub_le _ _ hw0 hs.self_of_nhds R hnear))
  exact (frobeniusNorm_fderiv_polarFactor_add_skew_mul_le hM hK (by linarith) hb _).trans
    (mul_le_mul_of_nonneg_left
      (frobeniusNorm_fderiv_weightedMean_add_mul_le hw hB hw0 hs R hnear K v) (by positivity))

/-- Full covariant finite-direction L2 bound. A skew coefficient is allowed in
each direction without any regularity or uniform coefficient-norm assumption.
For orthonormal base directions this is the exact Hilbert--Schmidt bound. -/
theorem sqrt_sum_sq_fderiv_weightedPolarCenter_add_skew_mul_le
    {w : ι → E → ℝ} {B : ι → E → Matrix n n ℝ} {x : E}
    (hw : ∀ i, DifferentiableAt ℝ (w i) x) (hB : ∀ i, DifferentiableAt ℝ (B i) x)
    (hw0 : ∀ i, 0 ≤ w i x) (hs : ∀ᶠ y in 𝓝 x, ∑ i, w i y = 1)
    {R : Matrix n n ℝ} (hR : R ∈ orthogonalGroup n ℝ) {δ : ℝ} (hδ : δ < 1)
    (hnear : ∀ i, frobeniusNorm (B i x - R) ≤ δ)
    {α : Type*} [Fintype α] (K : α → Matrix n n ℝ) (hK : ∀ j, (K j)ᵀ = -K j)
    (v : α → E) :
    Real.sqrt (∑ j, (frobeniusNorm (fderiv ℝ
      (fun y => weightedPolarCenter (fun i => w i y) (fun i => B i y)) x (v j) +
      K j * weightedPolarCenter (fun i => w i x) (fun i => B i x)))^2) ≤
      (1 - δ)⁻¹ * ((∑ i, w i x * Real.sqrt
        (∑ j, (frobeniusNorm (fderiv ℝ (B i) x (v j) + K j * B i x))^2)) +
        δ * ∑ i, Real.sqrt (∑ j, (fderiv ℝ (w i) x (v j))^2)) := by
  have hsum : ∑ i, w i x ≠ 0 := by rw [hs.self_of_nhds]; norm_num
  obtain ⟨i, _, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  have hδ0 : 0 ≤ δ := (frobeniusNorm_nonneg _).trans (hnear i)
  have h := Real.sqrt_sum_sq_le_weighted
    (fun j => frobeniusNorm (fderiv ℝ
      (fun y => weightedPolarCenter (fun i => w i y) (fun i => B i y)) x (v j) +
      K j * weightedPolarCenter (fun i => w i x) (fun i => B i x)))
    (fun i j => frobeniusNorm (fderiv ℝ (B i) x (v j) + K j * B i x))
    (fun i j => |fderiv ℝ (w i) x (v j)|) (fun i => w i x)
    (fun _ => frobeniusNorm_nonneg _) (fun _ _ => frobeniusNorm_nonneg _)
    (fun _ _ => abs_nonneg _) hw0 hδ0 (by positivity : 0 ≤ (1 - δ)⁻¹)
    (fun j => frobeniusNorm_fderiv_weightedPolarCenter_add_skew_mul_le
      hw hB hw0 hs hR hδ hnear (hK j) (v j))
  simpa only [sq_abs] using h

end Matrix

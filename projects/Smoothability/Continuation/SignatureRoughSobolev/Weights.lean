import Continuation.SignatureRoughSpectrum.Modes
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The original spectral weights and native rough tensor Sobolev sequences. -/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorHeatEquation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

def tensorSobolevWeight {g : SmoothRiemannianMetric I M} {r s : ℕ}
    (i : TensorEigenIdx (I := I) (M := M) g r s) (σ : ℝ) : ℝ :=
  (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ σ

lemma one_le_one_add_lambda {g : SmoothRiemannianMetric I M} {r s : ℕ}
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    (1 : ℝ) ≤ 1 + TensorEigenIdx.lambda (I := I) (M := M) i := by
  have h := tensor_lambda_nonneg (I := I) (M := M) i
  linarith

lemma tensorSobolevWeight_pos {g : SmoothRiemannianMetric I M} {r s : ℕ}
    (i : TensorEigenIdx (I := I) (M := M) g r s) (σ : ℝ) :
    0 < tensorSobolevWeight (I := I) (M := M) i σ := by
  unfold tensorSobolevWeight
  have h : (1 : ℝ) ≤ 1 + TensorEigenIdx.lambda (I := I) (M := M) i :=
    one_le_one_add_lambda (I := I) (M := M) i
  exact Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos h) σ

lemma tensorSobolevWeight_nonneg {g : SmoothRiemannianMetric I M} {r s : ℕ}
    (i : TensorEigenIdx (I := I) (M := M) g r s) (σ : ℝ) :
    0 ≤ tensorSobolevWeight (I := I) (M := M) i σ :=
  (tensorSobolevWeight_pos (I := I) (M := M) i σ).le

lemma one_le_tensorSobolevWeight {g : SmoothRiemannianMetric I M} {r s : ℕ}
    (i : TensorEigenIdx (I := I) (M := M) g r s) {σ : ℝ} (hσ : 0 ≤ σ) :
    1 ≤ tensorSobolevWeight (I := I) (M := M) i σ := by
  unfold tensorSobolevWeight
  exact Real.one_le_rpow (one_le_one_add_lambda (I := I) (M := M) i) hσ

@[simp] lemma tensorSobolevWeight_zero {g : SmoothRiemannianMetric I M}
    {r s : ℕ} (i : TensorEigenIdx (I := I) (M := M) g r s) :
    tensorSobolevWeight (I := I) (M := M) i (0 : ℝ) = 1 := by
  unfold tensorSobolevWeight
  exact Real.rpow_zero _

lemma sq_sqrt_tensorSobolevWeight {g : SmoothRiemannianMetric I M}
    {r s : ℕ} (i : TensorEigenIdx (I := I) (M := M) g r s) (σ : ℝ) :
    Real.sqrt (tensorSobolevWeight (I := I) (M := M) i σ) ^ 2 =
      tensorSobolevWeight (I := I) (M := M) i σ :=
  Real.sq_sqrt (tensorSobolevWeight_nonneg (I := I) (M := M) i σ)

def tensorL2Coeff {g : SmoothRiemannianMetric I M} {r s : ℕ}
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (T : TensorL2 r s g) (i : TensorEigenIdx (I := I) (M := M) g r s) :
    ℝ :=
  (tensorResolventHilbertEigenbasisSigma
    (I := I) (M := M) h_compact).repr T i

lemma tensorL2Coeff_eq_inner {g : SmoothRiemannianMetric I M}
    {r s : ℕ}
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (T : TensorL2 r s g) (i : TensorEigenIdx (I := I) (M := M) g r s) :
    tensorL2Coeff (I := I) (M := M) h_compact T i =
      ⟪tensorResolventHilbertEigenbasisSigma
        (I := I) (M := M) h_compact i, T⟫_ℝ := by
  unfold tensorL2Coeff
  exact HilbertBasis.repr_apply_apply _ T i

lemma tensorL2Coeff_summable_sq {g : SmoothRiemannianMetric I M}
    {r s : ℕ}
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (T : TensorL2 r s g) :
    Summable (fun i : TensorEigenIdx (I := I) (M := M) g r s =>
      (tensorL2Coeff (I := I) (M := M) h_compact T i) ^ 2) := by
  have h := tensorSummable_basis_coeff_sq
    (I := I) (M := M) h_compact T
  have h_eq : (fun i : TensorEigenIdx (I := I) (M := M) g r s =>
        ‖⟪tensorResolventHilbertEigenbasisSigma
            (I := I) (M := M) h_compact i, T⟫_ℝ‖ ^ 2) =
      (fun i => (tensorL2Coeff (I := I) (M := M) h_compact T i) ^ 2)
      := by
    funext i
    rw [tensorL2Coeff_eq_inner, Real.norm_eq_abs, sq_abs]
  rwa [h_eq] at h

lemma tensorL2Coeff_add {g : SmoothRiemannianMetric I M} {r s : ℕ}
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (S T : TensorL2 r s g) (i : TensorEigenIdx (I := I) (M := M) g r s) :
    tensorL2Coeff (I := I) (M := M) h_compact (S + T) i =
      tensorL2Coeff (I := I) (M := M) h_compact S i +
        tensorL2Coeff (I := I) (M := M) h_compact T i := by
  unfold tensorL2Coeff
  rw [map_add]
  rfl

lemma tensorL2Coeff_smul {g : SmoothRiemannianMetric I M} {r s : ℕ}
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (c : ℝ) (T : TensorL2 r s g)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    tensorL2Coeff (I := I) (M := M) h_compact (c • T) i =
      c * tensorL2Coeff (I := I) (M := M) h_compact T i := by
  unfold tensorL2Coeff
  rw [map_smul]
  rfl

structure TensorHs (g : SmoothRiemannianMetric I M) (r s : ℕ) (σ : ℝ) where
  coeff : TensorEigenIdx (I := I) (M := M) g r s → ℝ
  weighted_summable :
    Summable (fun i => tensorSobolevWeight (I := I) (M := M) i σ *
      (coeff i) ^ 2)

def tensorHsOfSpectralMassMajorant {g : SmoothRiemannianMetric I M}
    {r s : ℕ} {σ : ℝ}
    (c : TensorEigenIdx (I := I) (M := M) g r s → ℝ)
    (B : TensorEigenIdx (I := I) (M := M) g r s → ℝ) (hB : Summable B)
    (hle : ∀ i, tensorSobolevWeight (I := I) (M := M) i σ * (c i) ^ 2 ≤ B i) :
    TensorHs (I := I) (M := M) g r s σ where
  coeff := c
  weighted_summable :=
    Summable.of_nonneg_of_le
      (fun i => mul_nonneg
        (tensorSobolevWeight_nonneg (I := I) (M := M) i σ) (sq_nonneg _))
      hle hB

@[simp] lemma tensorHs_of_spectralMass_majorant_coeff
    {g : SmoothRiemannianMetric I M} {r s : ℕ} {σ : ℝ}
    (c : TensorEigenIdx (I := I) (M := M) g r s → ℝ)
    (B : TensorEigenIdx (I := I) (M := M) g r s → ℝ) (hB : Summable B)
    (hle : ∀ i, tensorSobolevWeight (I := I) (M := M) i σ * (c i) ^ 2 ≤ B i) :
    (tensorHsOfSpectralMassMajorant (I := I) (M := M) c B hB hle).coeff = c :=
  rfl

end TensorHeatEquation
end Parabolic
end Analysis
end DifferentialGeometry

end

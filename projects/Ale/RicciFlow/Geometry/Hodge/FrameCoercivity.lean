/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameMeanZero
/-!
# Actual mean-zero Hodge coercivity from a scalar gap and small torsion

The actual joint d/delta operator is transported to the proved covariant H1
completion through the value-preserving graph equivalence. Its squared norm
is exactly the ordinary geometric Hodge energy on smooth forms.

The actual Gaffney inequality extends across the dense smooth core in every
degree. Combining it with the scalar variance transfer and absorbing torsion
gives `norm(u)^2 <= 8*(P+1)*HodgeEnergy(u)` on the actual mean-zero subspace,
provided `9*k^2*((2*k+1)*n^(k+3)+n^6)*t^2*P <= 1/2`. Degree zero is included
using its exact derivative identity. No curvature or derivative of torsion is
assumed. The scalar variance inequality remains a separate geometric input.

The resulting actual bounded symmetric bilinear form is coercive with
constant `1/(8*(P+1))`. In the final statement the existing inherited seminormed
group is specified explicitly to avoid an instance-search diamond; it is not
an independently variable seminorm or a new norm on the space.
-/

noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators InnerProductSpace
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm Integral.Measure
private def innerPullback {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] (L : V →L[ℝ] W) :
    V →L[ℝ] V →L[ℝ] ℝ :=
  ((ContinuousLinearMap.precompR V (innerSL ℝ)).flip L).comp L

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0) {t : ℝ} (ht : 0 ≤ t)
    (hT : ∀ x, orderedTorsionNorm g D X x ≤ t)

/-- The actual joint d/delta map on the faithful covariant first-order completion. -/
def FrameH1.hodgeDifferential (k : ℕ) :
    FrameH1 g X k →L[ℝ] WithLp 2 (FormL2 g (k + 1) × FormL2 g (k - 1)) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
    (((FormH1.d g k).prod (FormH1.delta g k)).comp
      (frameH1EquivFormH1 g D X hframe horth hD ht hT k).toContinuousLinearMap)

/-- Exact sum of the actual graph d and delta energies. -/
theorem FrameH1.hodgeDifferential_norm_sq {k : ℕ} (u : FrameH1 g X k) :
    ‖hodgeDifferential g D X hframe horth hD ht hT k u‖^2 =
      ‖FormH1.d g k (frameH1EquivFormH1 g D X hframe horth hD ht hT k u)‖^2 +
      ‖FormH1.delta g k (frameH1EquivFormH1 g D X hframe horth hD ht hT k u)‖^2 := by
  exact WithLp.prod_norm_sq_eq_of_L2 _

/-- The completed energy agrees with the ordinary geometric Hodge energy on smooth forms. -/
theorem FrameH1.hodgeDifferential_smooth_norm_sq {k : ℕ} (α : DifferentialForm I M k) :
    ‖hodgeDifferential g D X hframe horth hD ht hT k (toFrameH1 g X k α)‖^2 =
      l2Pairing g (k + 1) (exteriorDerivative α) (exteriorDerivative α) +
      l2Pairing g (k - 1) (codifferentialInDegree g k α) (codifferentialInDegree g k α) := by
  rw [hodgeDifferential_norm_sq, frameH1EquivFormH1_apply_smooth,
    FormH1.d_toFormH1, FormH1.delta_toFormH1, toFormL2_norm_sq, toFormL2_norm_sq]

/-- Scalar completed covariant derivative energy equals actual exterior derivative energy. -/
theorem FrameH1.coefficientDerivative_zero_norm_sq (u : FrameH1 g X 0) :
    ‖coefficientDerivative g X 0 u‖^2 =
      ‖hodgeDifferential g D X hframe horth hD ht hT 0 u‖^2 := by
  refine (toFrameH1_denseRange g X 0).induction ?_
    (isClosed_eq (by fun_prop) (by fun_prop)) u
  rintro _ ⟨α, rfl⟩
  rw [coefficientDerivative_toFrameH1, coefficientDerivativeJet_norm_sq,
    hodgeDifferential_smooth_norm_sq, formDerivativeEnergy_zero_eq_ordinary g D X hframe horth hD]
  simp [codifferentialInDegree, l2Pairing]

/-- Actual all-degree Gaffney estimate on the completed covariant first-order space. -/
theorem FrameH1.coefficientDerivative_norm_sq_le_ordinary {k : ℕ} (u : FrameH1 g X k) :
    ‖coefficientDerivative g X k u‖^2 ≤
      4 * ‖hodgeDifferential g D X hframe horth hD ht hT k u‖^2 +
      (9 * (k : ℝ)^2 * ((2 * k + 1) * (Fintype.card ι : ℝ)^(k + 3) +
        (Fintype.card ι : ℝ)^6)) * t^2 * ‖value g X k u‖^2 := by
  cases k with
  | zero =>
    rw [coefficientDerivative_zero_norm_sq g D X hframe horth hD ht hT]
    norm_num only [Nat.cast_zero, zero_pow two_ne_zero, mul_zero, zero_mul, add_zero]
    nlinarith [sq_nonneg ‖hodgeDifferential g D X hframe horth hD ht hT 0 u‖]
  | succ k =>
    refine (toFrameH1_denseRange g X (k + 1)).induction ?_
      (isClosed_le (by fun_prop) (by fun_prop)) u
    rintro _ ⟨α, rfl⟩
    rw [coefficientDerivative_toFrameH1, value_toFrameH1,
      coefficientDerivativeJet_norm_sq, toFormL2_norm_sq, hodgeDifferential_smooth_norm_sq]
    change formDerivativeEnergy g X α ≤
      4 * (l2Pairing g (k + 2) (exteriorDerivative α) (exteriorDerivative α) +
        l2Pairing g k (codifferential g α) (codifferential g α)) +
        (9 * (↑(k + 1) : ℝ)^2 * ((2 * ↑(k + 1) + 1) *
          (Fintype.card ι : ℝ)^(k + 4) + (Fintype.card ι : ℝ)^6)) * t^2 *
          l2Pairing g (k + 1) α α
    convert formDerivativeEnergy_le_ordinary g D X hframe horth hD ht hT α using 1
    push_cast
    ring

/-- Small actual torsion is absorbed using the transferred scalar Poincare inequality. -/
theorem meanZeroFrameH1_norm_sq_le_ordinary (P b : ℝ) (hP0 : 0 ≤ P)
    (hP : ∀ f : C^∞⟮I, M; ℝ⟯, integralSmooth g (f^2) ≤
      P * l2Pairing g 1 (exteriorDerivative (zeroFormLinearEquiv.symm f))
        (exteriorDerivative (zeroFormLinearEquiv.symm f)) + b * (integralSmooth g f)^2)
    {k : ℕ}
    (hsmall : (9 * (k : ℝ)^2 * ((2 * k + 1) * (Fintype.card ι : ℝ)^(k + 3) +
      (Fintype.card ι : ℝ)^6)) * t^2 * P ≤ 1 / 2)
    (u : meanZeroFrameH1 g X hframe horth k) :
    ‖u‖^2 ≤ 8 * (P + 1) *
      ‖FrameH1.hodgeDifferential g D X hframe horth hD ht hT k u‖^2 := by
  let q := (9 * (k : ℝ)^2 * ((2 * k + 1) * (Fintype.card ι : ℝ)^(k + 3) +
      (Fintype.card ι : ℝ)^6)) * t^2
  have hq : 0 ≤ q := by positivity
  have hp := meanZeroFrameH1_poincare g D X hframe horth hD P b hP u
  have hg := FrameH1.coefficientDerivative_norm_sq_le_ordinary g D X hframe horth hD ht hT
    (u : FrameH1 g X k)
  have hqp := mul_le_mul_of_nonneg_left hp hq
  have hs := mul_le_mul_of_nonneg_right hsmall
    (sq_nonneg ‖FrameH1.coefficientDerivative g X k u‖)
  have hd : ‖FrameH1.coefficientDerivative g X k u‖^2 ≤
      8 * ‖FrameH1.hodgeDifferential g D X hframe horth hD ht hT k u‖^2 := by
    change _ ≤ 4 * _ + q * _ at hg
    change q * P ≤ _ at hsmall
    change q * P * _ ≤ _ at hs
    nlinarith
  have hpd := mul_le_mul_of_nonneg_left hd hP0
  change ‖(u : FrameH1 g X k)‖^2 ≤ _
  rw [FrameH1.norm_sq]
  nlinarith


/-- The actual Hodge bilinear energy restricted to the actual coefficient-mean-zero space. -/
def meanZeroHodgeBilinear (k : ℕ) :
    meanZeroFrameH1 g X hframe horth k →L[ℝ]
      meanZeroFrameH1 g X hframe horth k →L[ℝ] ℝ :=
  innerPullback (V := meanZeroFrameH1 g X hframe horth k)
    (W := WithLp 2 (FormL2 g (k + 1) × FormL2 g (k - 1)))
    ((FrameH1.hodgeDifferential g D X hframe horth hD ht hT k).comp
    (meanZeroFrameH1 g X hframe horth k).subtypeL)

/-- The bounded bilinear form is the inner product of actual joint d/delta images. -/
theorem meanZeroHodgeBilinear_apply {k : ℕ}
    (u v : meanZeroFrameH1 g X hframe horth k) :
    meanZeroHodgeBilinear g D X hframe horth hD ht hT k u v =
      ⟪FrameH1.hodgeDifferential g D X hframe horth hD ht hT k u,
        FrameH1.hodgeDifferential g D X hframe horth hD ht hT k v⟫_ℝ := rfl

/-- Its quadratic form is exactly the actual ordinary Hodge energy. -/
theorem meanZeroHodgeBilinear_self {k : ℕ} (u : meanZeroFrameH1 g X hframe horth k) :
    meanZeroHodgeBilinear g D X hframe horth hD ht hT k u u =
      ‖FrameH1.hodgeDifferential g D X hframe horth hD ht hT k u‖^2 := by
  rw [meanZeroHodgeBilinear_apply, real_inner_self_eq_norm_sq]

/-- Symmetry of the actual Hodge energy. -/
theorem meanZeroHodgeBilinear_symm {k : ℕ}
    (u v : meanZeroFrameH1 g X hframe horth k) :
    meanZeroHodgeBilinear g D X hframe horth hD ht hT k u v =
      meanZeroHodgeBilinear g D X hframe horth hD ht hT k v u := by
  rw [meanZeroHodgeBilinear_apply, meanZeroHodgeBilinear_apply]
  exact real_inner_comm _ _

/-- On actual smooth mean-zero forms, the bilinear form is the geometric d/delta pairing. -/
theorem meanZeroHodgeBilinear_smooth {k : ℕ} (α β : DifferentialForm I M k)
    (hα : toFrameH1 g X k α ∈ meanZeroFrameH1 g X hframe horth k)
    (hβ : toFrameH1 g X k β ∈ meanZeroFrameH1 g X hframe horth k) :
    meanZeroHodgeBilinear g D X hframe horth hD ht hT k ⟨toFrameH1 g X k α, hα⟩
      ⟨toFrameH1 g X k β, hβ⟩ =
      l2Pairing g (k + 1) (exteriorDerivative α) (exteriorDerivative β) +
      l2Pairing g (k - 1) (codifferentialInDegree g k α) (codifferentialInDegree g k β) := by
  rw [meanZeroHodgeBilinear_apply, WithLp.prod_inner_apply]
  change ⟪FormH1.d g k (frameH1EquivFormH1 g D X hframe horth hD ht hT k (toFrameH1 g X k α)),
    FormH1.d g k (frameH1EquivFormH1 g D X hframe horth hD ht hT k (toFrameH1 g X k β))⟫_ℝ +
    ⟪FormH1.delta g k (frameH1EquivFormH1 g D X hframe horth hD ht hT k (toFrameH1 g X k α)),
    FormH1.delta g k (frameH1EquivFormH1 g D X hframe horth hD ht hT k (toFrameH1 g X k β))⟫_ℝ = _
  rw [frameH1EquivFormH1_apply_smooth, frameH1EquivFormH1_apply_smooth,
    FormH1.d_toFormH1, FormH1.d_toFormH1, FormH1.delta_toFormH1, FormH1.delta_toFormH1,
    toFormL2_inner, toFormL2_inner]

/-- Actual Hodge coercivity with an explicit positive constant, derived from geometric estimates. -/
theorem meanZeroHodgeBilinear_isCoercive (P b : ℝ) (hP0 : 0 ≤ P)
    (hP : ∀ f : C^∞⟮I, M; ℝ⟯, integralSmooth g (f^2) ≤
      P * l2Pairing g 1 (exteriorDerivative (zeroFormLinearEquiv.symm f))
        (exteriorDerivative (zeroFormLinearEquiv.symm f)) + b * (integralSmooth g f)^2)
    {k : ℕ}
    (hsmall : (9 * (k : ℝ)^2 * ((2 * k + 1) * (Fintype.card ι : ℝ)^(k + 3) +
      (Fintype.card ι : ℝ)^6)) * t^2 * P ≤ 1 / 2) :
    @IsCoercive (meanZeroFrameH1 g X hframe horth k)
      (inferInstance : NormedAddCommGroup
        (meanZeroFrameH1 g X hframe horth k)).toSeminormedAddCommGroup
      (meanZeroFrameH1NormedSpace g X hframe horth k)
      (meanZeroHodgeBilinear g D X hframe horth hD ht hT k) := by
  have hp : 0 < 8 * (P + 1) := by positivity
  refine ⟨(8 * (P + 1))⁻¹, inv_pos.mpr hp, fun u => ?_⟩
  rw [meanZeroHodgeBilinear_self]
  have h := meanZeroFrameH1_norm_sq_le_ordinary g D X hframe horth hD ht hT P b hP0 hP hsmall u
  have hi := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hp.le)
  calc
    (8 * (P + 1))⁻¹ * ‖u‖ * ‖u‖ = (8 * (P + 1))⁻¹ * ‖u‖^2 := by ring
    _ ≤ (8 * (P + 1))⁻¹ * (8 * (P + 1) * _) := hi
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]

end DifferentialGeometry.Geometry.Hodge.Frame

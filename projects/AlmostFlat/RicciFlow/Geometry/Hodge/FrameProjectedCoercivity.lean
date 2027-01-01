/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameProjectionBounds

/-!
# Coercivity of the actual projected Hodge energy

The blueprint minimizes the Q d / delta energy, where Q removes the genuine
finite coframe-constant modes in the next degree. Orthogonal decomposition
identifies exactly the ordinary energy removed by Pi d. The proved zeroth-order
torsion bound for Pi d and ordinary mean-zero coercivity yield the explicit
bound norm(u)^2 <= 16*(P+1)*projectedEnergy(u), under two displayed small-torsion
conditions. All degrees are included, without a positive-dimension assumption.
The final coercivity contract uses the canonical inherited H1 norm explicitly.
-/
noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators InnerProductSpace
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm Integral.Measure
private def projectedInnerPullback {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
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

/-- The actual joint Q d / delta map used in the variational corrector. -/
def FrameH1.projectedHodgeDifferential (k : ℕ) :
    FrameH1 g X k →L[ℝ] WithLp 2 (FormL2 g (k + 1) × FormL2 g (k - 1)) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
    ((((frameMeanComplementL2 g X hframe horth (k + 1)).comp (FormH1.d g k)).prod
      (FormH1.delta g k)).comp
        (frameH1EquivFormH1 g D X hframe horth hD ht hT k).toContinuousLinearMap)

/-- Exact sum of the actual projected derivative and ordinary codifferential energies. -/
theorem FrameH1.projectedHodgeDifferential_norm_sq {k : ℕ} (u : FrameH1 g X k) :
    ‖projectedHodgeDifferential g D X hframe horth hD ht hT k u‖^2 =
      ‖frameMeanComplementL2 g X hframe horth (k + 1)
        (FormH1.d g k (frameH1EquivFormH1 g D X hframe horth hD ht hT k u))‖^2 +
      ‖FormH1.delta g k (frameH1EquivFormH1 g D X hframe horth hD ht hT k u)‖^2 :=
  WithLp.prod_norm_sq_eq_of_L2 _

/-- Orthogonality gives the exact energy removed by the finite projection. -/
theorem FrameH1.hodgeDifferential_norm_sq_eq_projected {k : ℕ} (u : FrameH1 g X k) :
    ‖hodgeDifferential g D X hframe horth hD ht hT k u‖^2 =
      ‖projectedHodgeDifferential g D X hframe horth hD ht hT k u‖^2 +
      ‖frameMeanProjectionL2 g X hframe horth (k + 1)
        (FormH1.d g k (frameH1EquivFormH1 g D X hframe horth hD ht hT k u))‖^2 := by
  rw [hodgeDifferential_norm_sq, projectedHodgeDifferential_norm_sq]
  have hp := Submodule.norm_sq_eq_add_norm_sq_starProjection
    (FormH1.d g k (frameH1EquivFormH1 g D X hframe horth hD ht hT k u))
    (constantFrameFormsL2 g X hframe horth (k + 1))
  rw [Submodule.starProjection_orthogonal] at hp
  change _ = ‖frameMeanProjectionL2 g X hframe horth (k + 1) _‖^2 +
    ‖frameMeanComplementL2 g X hframe horth (k + 1) _‖^2 at hp
  linarith

/-- Small torsion gives coercivity for the actual projected energy on the mean-zero space. -/
theorem meanZeroFrameH1_norm_sq_le_projected (P b : ℝ) (hP0 : 0 ≤ P)
    (hP : ∀ f : C^∞⟮I, M; ℝ⟯, integralSmooth g (f^2) ≤
      P * l2Pairing g 1 (exteriorDerivative (zeroFormLinearEquiv.symm f))
        (exteriorDerivative (zeroFormLinearEquiv.symm f)) + b * (integralSmooth g f)^2)
    {k : ℕ}
    (hsmall : (9 * (k : ℝ)^2 * ((2 * k + 1) * (Fintype.card ι : ℝ)^(k + 3) +
      (Fintype.card ι : ℝ)^6)) * t^2 * P ≤ 1 / 2)
    (hprojection : (9 * (k + 1 : ℝ)^2 * ((2 * k + 3) *
      (Fintype.card ι : ℝ)^(k + 4) + (Fintype.card ι : ℝ)^6)) * t^2 *
        (8 * (P + 1)) ≤ 1 / 2)
    (u : meanZeroFrameH1 g X hframe horth k) :
    ‖u‖^2 ≤ 16 * (P + 1) *
      ‖FrameH1.projectedHodgeDifferential g D X hframe horth hD ht hT k u‖^2 := by
  let q : ℝ := (9 * (k + 1 : ℝ)^2 * ((2 * k + 3) *
    (Fintype.card ι : ℝ)^(k + 4) + (Fintype.card ι : ℝ)^6)) * t^2
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have ho := meanZeroFrameH1_norm_sq_le_ordinary g D X hframe horth hD ht hT
    P b hP0 hP hsmall u
  rw [FrameH1.hodgeDifferential_norm_sq_eq_projected] at ho
  have hp := FrameH1.meanProjection_d_norm_sq_le g X hframe horth D hD ht hT
    (u : FrameH1 g X k)
  have hv : ‖FrameH1.value g X k u‖^2 ≤ ‖u‖^2 := by
    change _ ≤ ‖(u : FrameH1 g X k)‖^2
    rw [FrameH1.norm_sq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hp' := hp.trans (mul_le_mul_of_nonneg_left hv hq)
  have hs := mul_le_mul_of_nonneg_right hprojection (sq_nonneg ‖u‖)
  have hf := mul_le_mul_of_nonneg_left hp' (show 0 ≤ 8 * (P + 1) by positivity)
  nlinarith

/-- The actual projected symmetric bilinear form on coefficient-mean-zero H1 forms. -/
def meanZeroProjectedHodgeBilinear (k : ℕ) :
    meanZeroFrameH1 g X hframe horth k →L[ℝ]
      meanZeroFrameH1 g X hframe horth k →L[ℝ] ℝ :=
  projectedInnerPullback (V := meanZeroFrameH1 g X hframe horth k)
    (W := WithLp 2 (FormL2 g (k + 1) × FormL2 g (k - 1)))
    ((FrameH1.projectedHodgeDifferential g D X hframe horth hD ht hT k).comp
      (meanZeroFrameH1 g X hframe horth k).subtypeL)

/-- The projected quadratic form is the actual Q d / delta energy. -/
theorem meanZeroProjectedHodgeBilinear_self {k : ℕ}
    (u : meanZeroFrameH1 g X hframe horth k) :
    meanZeroProjectedHodgeBilinear g D X hframe horth hD ht hT k u u =
      ‖FrameH1.projectedHodgeDifferential g D X hframe horth hD ht hT k u‖^2 := by
  exact real_inner_self_eq_norm_sq
    (FrameH1.projectedHodgeDifferential g D X hframe horth hD ht hT k u)

/-- The actual projected bilinear form is coercive with the inherited H1 norm. -/
theorem meanZeroProjectedHodgeBilinear_isCoercive (P b : ℝ) (hP0 : 0 ≤ P)
    (hP : ∀ f : C^∞⟮I, M; ℝ⟯, integralSmooth g (f^2) ≤
      P * l2Pairing g 1 (exteriorDerivative (zeroFormLinearEquiv.symm f))
        (exteriorDerivative (zeroFormLinearEquiv.symm f)) + b * (integralSmooth g f)^2)
    {k : ℕ}
    (hsmall : (9 * (k : ℝ)^2 * ((2 * k + 1) * (Fintype.card ι : ℝ)^(k + 3) +
      (Fintype.card ι : ℝ)^6)) * t^2 * P ≤ 1 / 2)
    (hprojection : (9 * (k + 1 : ℝ)^2 * ((2 * k + 3) *
      (Fintype.card ι : ℝ)^(k + 4) + (Fintype.card ι : ℝ)^6)) * t^2 *
        (8 * (P + 1)) ≤ 1 / 2) :
    @IsCoercive (meanZeroFrameH1 g X hframe horth k)
      (inferInstance : NormedAddCommGroup
        (meanZeroFrameH1 g X hframe horth k)).toSeminormedAddCommGroup
      (meanZeroFrameH1NormedSpace g X hframe horth k)
      (meanZeroProjectedHodgeBilinear g D X hframe horth hD ht hT k) := by
  have hp : 0 < 16 * (P + 1) := by positivity
  refine ⟨(16 * (P + 1))⁻¹, inv_pos.mpr hp, fun u => ?_⟩
  rw [meanZeroProjectedHodgeBilinear_self]
  have h := meanZeroFrameH1_norm_sq_le_projected g D X hframe horth hD ht hT
    P b hP0 hP hsmall hprojection u
  have hi := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hp.le)
  calc
    (16 * (P + 1))⁻¹ * ‖u‖ * ‖u‖ = (16 * (P + 1))⁻¹ * ‖u‖^2 := by ring
    _ ≤ (16 * (P + 1))⁻¹ * (16 * (P + 1) * _) := hi
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]
end DifferentialGeometry.Geometry.Hodge.Frame

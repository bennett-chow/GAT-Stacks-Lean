/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameCoercivity
import RicciFlow.Geometry.Hodge.FrameMeanZeroDensity
import RicciFlow.Analysis.InnerProductSpace.CoerciveQuadratic
/-!
# Actual mean-zero weak Hodge solution and minimizer

For actual L2 forcing, the proved mean-zero Hodge coercivity gives a unique
weak solution and a unique minimizer of the actual ordinary Hodge energy minus
twice the forcing pairing. Its covariant H1 norm is bounded by
`8*(P+1)*norm(f)`. The Hilbert argument reuses `CoerciveQuadratic`; no estimate
or minimizer is supplied as an assumption.

The weak equation is equivalent to testing against actual smooth
coefficient-mean-zero forms, using the separately proved density theorem and
the actual d/delta images of those tests. The equation is constrained to the
mean-zero subspace. This module does not assert an unconstrained Hodge equation,
regularity of the solution, or the collapse-uniform scalar variance producer.
-/

noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators InnerProductSpace
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm Integral.Measure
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

/-- Actual L2 forcing paired with the faithful L2 value on the mean-zero H1 space. -/
def meanZeroL2Forcing (k : ℕ) (f : FormL2 g k) :
    meanZeroFrameH1 g X hframe horth k →L[ℝ] ℝ :=
  (innerSL ℝ f).comp ((FrameH1.value g X k).comp
    (meanZeroFrameH1 g X hframe horth k).subtypeL)

omit [I.Boundaryless] in
/-- The bounded forcing functional uses the actual L2 value. -/
theorem meanZeroL2Forcing_apply {k : ℕ} (f : FormL2 g k)
    (v : meanZeroFrameH1 g X hframe horth k) :
    meanZeroL2Forcing g X hframe horth k f v = ⟪f, FrameH1.value g X k v⟫_ℝ := rfl

/-- Existence and uniqueness of the actual constrained weak Hodge solution. -/
theorem existsUnique_meanZero_hodgeWeakSolution (P b : ℝ) (hP0 : 0 ≤ P)
    (hP : ∀ f : C^∞⟮I, M; ℝ⟯, integralSmooth g (f^2) ≤
      P * l2Pairing g 1 (exteriorDerivative (zeroFormLinearEquiv.symm f))
        (exteriorDerivative (zeroFormLinearEquiv.symm f)) + b * (integralSmooth g f)^2)
    {k : ℕ}
    (hsmall : (9 * (k : ℝ)^2 * ((2 * k + 1) * (Fintype.card ι : ℝ)^(k + 3) +
      (Fintype.card ι : ℝ)^6)) * t^2 * P ≤ 1 / 2) (f : FormL2 g k) :
    ∃! u : meanZeroFrameH1 g X hframe horth k,
      ∀ v : meanZeroFrameH1 g X hframe horth k,
        meanZeroHodgeBilinear g D X hframe horth hD ht hT k u v =
          ⟪f, FrameH1.value g X k v⟫_ℝ := by
  let ell := meanZeroL2Forcing g X hframe horth k f
  have hB := meanZeroHodgeBilinear_isCoercive g D X hframe horth hD ht hT P b hP0 hP hsmall
  refine ⟨CoerciveQuadratic.solution hB (-ell), ?_, ?_⟩
  · intro v
    simpa only [_root_.neg_apply, neg_neg, ell, meanZeroL2Forcing_apply] using
      CoerciveQuadratic.euler hB (-ell) v
  · intro u hu
    apply CoerciveQuadratic.eq_solution_of_euler hB (-ell)
    intro v
    simpa only [_root_.neg_apply, neg_neg, ell, meanZeroL2Forcing_apply] using hu v

/-- The actual constrained geometric Hodge energy has a unique minimizer. -/
theorem existsUnique_meanZero_hodgeMinimizer (P b : ℝ) (hP0 : 0 ≤ P)
    (hP : ∀ f : C^∞⟮I, M; ℝ⟯, integralSmooth g (f^2) ≤
      P * l2Pairing g 1 (exteriorDerivative (zeroFormLinearEquiv.symm f))
        (exteriorDerivative (zeroFormLinearEquiv.symm f)) + b * (integralSmooth g f)^2)
    {k : ℕ}
    (hsmall : (9 * (k : ℝ)^2 * ((2 * k + 1) * (Fintype.card ι : ℝ)^(k + 3) +
      (Fintype.card ι : ℝ)^6)) * t^2 * P ≤ 1 / 2) (f : FormL2 g k) :
    ∃! u : meanZeroFrameH1 g X hframe horth k,
      IsMinOn (fun v : meanZeroFrameH1 g X hframe horth k =>
        ‖FrameH1.hodgeDifferential g D X hframe horth hD ht hT k v‖^2 -
          2 * ⟪f, FrameH1.value g X k v⟫_ℝ) Set.univ u := by
  have hB := meanZeroHodgeBilinear_isCoercive g D X hframe horth hD ht hT P b hP0 hP hsmall
  have hfun : (fun v : meanZeroFrameH1 g X hframe horth k =>
        ‖FrameH1.hodgeDifferential g D X hframe horth hD ht hT k v‖^2 -
          2 * ⟪f, FrameH1.value g X k v⟫_ℝ) =
      CoerciveQuadratic.objective (meanZeroHodgeBilinear g D X hframe horth hD ht hT k)
        (-meanZeroL2Forcing g X hframe horth k f) := by
    funext v
    change _ = meanZeroHodgeBilinear g D X hframe horth hD ht hT k v v +
      2 * (-meanZeroL2Forcing g X hframe horth k f) v
    rw [meanZeroHodgeBilinear_self, _root_.neg_apply, meanZeroL2Forcing_apply]
    ring
  rw [hfun]
  exact CoerciveQuadratic.existsUnique_minimizer hB
    (-meanZeroL2Forcing g X hframe horth k f)
    (meanZeroHodgeBilinear_symm g D X hframe horth hD ht hT)

/-- Explicit covariant H1 bound for the actual L2-forced weak solution. -/
theorem meanZero_hodgeWeakSolution_norm_le (P b : ℝ) (hP0 : 0 ≤ P)
    (hP : ∀ f : C^∞⟮I, M; ℝ⟯, integralSmooth g (f^2) ≤
      P * l2Pairing g 1 (exteriorDerivative (zeroFormLinearEquiv.symm f))
        (exteriorDerivative (zeroFormLinearEquiv.symm f)) + b * (integralSmooth g f)^2)
    {k : ℕ}
    (hsmall : (9 * (k : ℝ)^2 * ((2 * k + 1) * (Fintype.card ι : ℝ)^(k + 3) +
      (Fintype.card ι : ℝ)^6)) * t^2 * P ≤ 1 / 2) (f : FormL2 g k)
    (u : meanZeroFrameH1 g X hframe horth k)
    (hu : ∀ v : meanZeroFrameH1 g X hframe horth k,
      meanZeroHodgeBilinear g D X hframe horth hD ht hT k u v =
        ⟪f, FrameH1.value g X k v⟫_ℝ) :
    ‖u‖ ≤ 8 * (P + 1) * ‖f‖ := by
  have hv : ‖FrameH1.value g X k u‖ ≤ ‖u‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change _ ≤ ‖(u : FrameH1 g X k)‖^2
    rw [FrameH1.norm_sq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have he := hu u
  rw [meanZeroHodgeBilinear_self] at he
  have hn := meanZeroFrameH1_norm_sq_le_ordinary g D X hframe horth hD ht hT P b hP0 hP hsmall u
  rw [he] at hn
  have hf := real_inner_le_norm f (FrameH1.value g X k u)
  have hf' := mul_le_mul_of_nonneg_left hv (norm_nonneg f)
  have hk : 0 ≤ 8 * (P + 1) := by positivity
  have h := hn.trans (mul_le_mul_of_nonneg_left (hf.trans hf') hk)
  by_cases hz : ‖u‖ = 0
  · rw [hz]
    positivity
  · have hu0 : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    apply (mul_le_mul_iff_left₀ hu0).mp
    nlinarith only [h]


/-- Actual geometric d/delta test pairing against a smooth mean-zero form. -/
theorem meanZeroHodgeBilinear_right_smooth {k : ℕ}
    (u : meanZeroFrameH1 g X hframe horth k)
    (β : smoothMeanZeroFrameForms g X hframe horth k) :
    meanZeroHodgeBilinear g D X hframe horth hD ht hT k u
      (toMeanZeroFrameH1 g X hframe horth k β) =
      ⟪(FrameH1.hodgeDifferential g D X hframe horth hD ht hT k u).fst,
        toFormL2 g (k + 1) (exteriorDerivative β.val)⟫_ℝ +
      ⟪(FrameH1.hodgeDifferential g D X hframe horth hD ht hT k u).snd,
        toFormL2 g (k - 1) (codifferentialInDegree g k β.val)⟫_ℝ := by
  rw [meanZeroHodgeBilinear_apply, WithLp.prod_inner_apply]
  change ⟪_, FormH1.d g k (frameH1EquivFormH1 g D X hframe horth hD ht hT k
      (toFrameH1 g X k β.val))⟫_ℝ +
    ⟪_, FormH1.delta g k (frameH1EquivFormH1 g D X hframe horth hD ht hT k
      (toFrameH1 g X k β.val))⟫_ℝ = _
  rw [frameH1EquivFormH1_apply_smooth, FormH1.d_toFormH1, FormH1.delta_toFormH1]
  rfl

/-- Testing the weak equation on the actual smooth mean-zero core is sufficient. -/
theorem meanZero_hodgeWeakEquation_iff_smooth {k : ℕ} (f : FormL2 g k)
    (u : meanZeroFrameH1 g X hframe horth k) :
    (∀ v : meanZeroFrameH1 g X hframe horth k,
      meanZeroHodgeBilinear g D X hframe horth hD ht hT k u v =
        ⟪f, FrameH1.value g X k v⟫_ℝ) ↔
    ∀ β : smoothMeanZeroFrameForms g X hframe horth k,
      ⟪(FrameH1.hodgeDifferential g D X hframe horth hD ht hT k u).fst,
        toFormL2 g (k + 1) (exteriorDerivative β.val)⟫_ℝ +
      ⟪(FrameH1.hodgeDifferential g D X hframe horth hD ht hT k u).snd,
        toFormL2 g (k - 1) (codifferentialInDegree g k β.val)⟫_ℝ =
          ⟪f, toFormL2 g k β.val⟫_ℝ := by
  constructor
  · intro h β
    rw [← meanZeroHodgeBilinear_right_smooth]
    exact h (toMeanZeroFrameH1 g X hframe horth k β)
  · intro h v
    refine (toMeanZeroFrameH1_denseRange g X hframe horth k).induction ?_
      (isClosed_eq (by fun_prop) (by fun_prop)) v
    rintro _ ⟨β, rfl⟩
    rw [meanZeroHodgeBilinear_right_smooth]
    exact h β

end DifferentialGeometry.Geometry.Hodge.Frame

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameSmoothRegularity

/-!
# The actual smooth constrained Hodge solver

The proved scalar variance inequality and explicit small-torsion condition
produce a unique smooth coefficient-mean-zero form solving the ordinary d/delta
variational equation against all smooth coefficient-mean-zero tests. Existence
uses the actual coercive weak solver and the proved smoothness of that same H1
solution. Uniqueness uses the proved density of the smooth mean-zero core.

The public equation contains the ordinary geometric exterior derivative,
codifferential and normalized L2 pairing. The solution retains the actual
covariant H1 bound 8(P+1) times the forcing L2 norm. No smoothness of the weak
solution, unconstrained PDE, or collapse-uniform higher estimate is assumed.
-/
noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators InnerProductSpace
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι] [DecidableEq ι] [T2Space M] [CompactSpace M] [I.Boundaryless]
variable (g : SmoothRiemannianMetric I M)
  (D : CovariantDerivative I E (TangentSpace I))
  (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
  (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
  (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
  (hD : ∀ i x, D (X i) x = 0) {t : ℝ} (ht : 0 ≤ t)
  (hT : ∀ x, orderedTorsionNorm g D X x ≤ t)

omit [NeZero (Module.finrank ℝ E)] in
private theorem smooth_bilinear {k : ℕ}
    (α β : smoothMeanZeroFrameForms g X hframe horth (k + 1)) :
    meanZeroHodgeBilinear g D X hframe horth hD ht hT (k + 1)
      (toMeanZeroFrameH1 g X hframe horth (k + 1) α)
      (toMeanZeroFrameH1 g X hframe horth (k + 1) β) =
      l2Pairing g (k + 2) (exteriorDerivative α.val) (exteriorDerivative β.val) +
      l2Pairing g k (codifferential g α.val) (codifferential g β.val) := by
  rw [meanZeroHodgeBilinear_apply, WithLp.prod_inner_apply]
  change ⟪FormH1.d g (k + 1)
      (frameH1EquivFormH1 g D X hframe horth hD ht hT (k + 1) (toFrameH1 g X (k + 1) α.val)),
    FormH1.d g (k + 1)
      (frameH1EquivFormH1 g D X hframe horth hD ht hT (k + 1) (toFrameH1 g X (k + 1) β.val))⟫_ℝ +
    ⟪FormH1.delta g (k + 1)
      (frameH1EquivFormH1 g D X hframe horth hD ht hT (k + 1) (toFrameH1 g X (k + 1) α.val)),
    FormH1.delta g (k + 1)
      (frameH1EquivFormH1 g D X hframe horth hD ht hT (k + 1) (toFrameH1 g X (k + 1) β.val))⟫_ℝ = _
  rw [frameH1EquivFormH1_apply_smooth, frameH1EquivFormH1_apply_smooth,
    FormH1.d_toFormH1, FormH1.d_toFormH1, FormH1.delta_toFormH1, FormH1.delta_toFormH1,
    toFormL2_inner, toFormL2_inner]
  rfl

omit [NeZero (Module.finrank ℝ E)] in
private theorem smooth_weak_iff {k : ℕ} (F : DifferentialForm I M (k + 1))
    (α : smoothMeanZeroFrameForms g X hframe horth (k + 1)) :
    (∀ w : meanZeroFrameH1 g X hframe horth (k + 1),
      meanZeroHodgeBilinear g D X hframe horth hD ht hT (k + 1)
        (toMeanZeroFrameH1 g X hframe horth (k + 1) α) w =
        ⟪toFormL2 g (k + 1) F, FrameH1.value g X (k + 1) w⟫_ℝ) ↔
    ∀ β : smoothMeanZeroFrameForms g X hframe horth (k + 1),
      l2Pairing g (k + 2) (exteriorDerivative α.val) (exteriorDerivative β.val) +
        l2Pairing g k (codifferential g α.val) (codifferential g β.val) =
          l2Pairing g (k + 1) F β.val := by
  constructor
  · intro h β
    have he := h (toMeanZeroFrameH1 g X hframe horth (k + 1) β)
    rw [smooth_bilinear] at he
    simpa only [toMeanZeroFrameH1_coe, FrameH1.value_toFrameH1, toFormL2_inner] using he
  · intro h w
    refine (toMeanZeroFrameH1_denseRange g X hframe horth (k + 1)).induction ?_
      (isClosed_eq (by fun_prop) (by fun_prop)) w
    rintro _ ⟨β, rfl⟩
    rw [smooth_bilinear]
    simpa only [toMeanZeroFrameH1_coe, FrameH1.value_toFrameH1, toFormL2_inner] using h β

include D hD ht hT in
/-- Scalar variance and small torsion produce a unique actual smooth mean-zero Hodge solution. -/
theorem existsUnique_smooth_meanZero_hodgeSolution (P b : ℝ) (hP0 : 0 ≤ P)
    (hP : ∀ f : C^∞⟮I, M; ℝ⟯, integralSmooth g (f^2) ≤
      P * l2Pairing g 1 (exteriorDerivative (zeroFormLinearEquiv.symm f))
        (exteriorDerivative (zeroFormLinearEquiv.symm f)) + b * (integralSmooth g f)^2)
    {k : ℕ}
    (hsmall : (9 * ((k + 1 : ℕ) : ℝ)^2 *
      ((2 * (k + 1 : ℕ) + 1) * (Fintype.card ι : ℝ)^(k + 4) +
        (Fintype.card ι : ℝ)^6)) * t^2 * P ≤ 1 / 2)
    (F : DifferentialForm I M (k + 1)) :
    ∃! α : smoothMeanZeroFrameForms g X hframe horth (k + 1),
      ∀ β : smoothMeanZeroFrameForms g X hframe horth (k + 1),
        l2Pairing g (k + 2) (exteriorDerivative α.val) (exteriorDerivative β.val) +
          l2Pairing g k (codifferential g α.val) (codifferential g β.val) =
            l2Pairing g (k + 1) F β.val := by
  obtain ⟨u, hu, huniq⟩ := existsUnique_meanZero_hodgeWeakSolution
    g D X hframe horth hD ht hT P b hP0 hP hsmall (toFormL2 g (k + 1) F)
  obtain ⟨α, hα⟩ := exists_smooth_form_of_meanZero_hodge_weak g X hframe horth D hD ht hT F u hu
  have hmem : α ∈ smoothMeanZeroFrameForms g X hframe horth (k + 1) := by
    change toFrameH1 g X (k + 1) α ∈ meanZeroFrameH1 g X hframe horth (k + 1)
    rw [hα]
    exact u.property
  let a : smoothMeanZeroFrameForms g X hframe horth (k + 1) := ⟨α, hmem⟩
  have ha : toMeanZeroFrameH1 g X hframe horth (k + 1) a = u := Subtype.ext hα
  refine ⟨a, (smooth_weak_iff g D X hframe horth hD ht hT F a).mp ?_, ?_⟩
  · rwa [ha]
  · intro β hβ
    apply toMeanZeroFrameH1_injective g X hframe horth (k + 1)
    rw [ha]
    exact huniq _ ((smooth_weak_iff g D X hframe horth hD ht hT F β).mpr hβ)

include D hD ht hT in
omit [NeZero (Module.finrank ℝ E)] in
/-- The smooth geometric solution retains the proved covariant H1 bound. -/
theorem smooth_meanZero_hodgeSolution_norm_le (P b : ℝ) (hP0 : 0 ≤ P)
    (hP : ∀ f : C^∞⟮I, M; ℝ⟯, integralSmooth g (f^2) ≤
      P * l2Pairing g 1 (exteriorDerivative (zeroFormLinearEquiv.symm f))
        (exteriorDerivative (zeroFormLinearEquiv.symm f)) + b * (integralSmooth g f)^2)
    {k : ℕ}
    (hsmall : (9 * ((k + 1 : ℕ) : ℝ)^2 *
      ((2 * (k + 1 : ℕ) + 1) * (Fintype.card ι : ℝ)^(k + 4) +
        (Fintype.card ι : ℝ)^6)) * t^2 * P ≤ 1 / 2)
    (F : DifferentialForm I M (k + 1))
    (α : smoothMeanZeroFrameForms g X hframe horth (k + 1))
    (hα : ∀ β : smoothMeanZeroFrameForms g X hframe horth (k + 1),
      l2Pairing g (k + 2) (exteriorDerivative α.val) (exteriorDerivative β.val) +
        l2Pairing g k (codifferential g α.val) (codifferential g β.val) =
          l2Pairing g (k + 1) F β.val) :
    ‖toFrameH1 g X (k + 1) α.val‖ ≤ 8 * (P + 1) * ‖toFormL2 g (k + 1) F‖ := by
  exact meanZero_hodgeWeakSolution_norm_le g D X hframe horth hD ht hT P b hP0 hP hsmall
    (toFormL2 g (k + 1) F) (toMeanZeroFrameH1 g X hframe horth (k + 1) α)
    ((smooth_weak_iff g D X hframe horth hD ht hT F α).mpr hα)
end DifferentialGeometry.Geometry.Hodge.Frame

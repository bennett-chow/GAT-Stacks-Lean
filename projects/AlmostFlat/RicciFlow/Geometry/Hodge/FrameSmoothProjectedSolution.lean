/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameProjectedRegularity
import RicciFlow.Geometry.Hodge.FrameProjectedMinimizer
/-!
# Smooth solutions of the actual projected Hodge variational problem

The mean-zero Hilbert minimizer is represented by a unique smooth form. Its
stationary equation uses the genuine smooth complementary projection of d and
the ordinary codifferential. The original covariant H1 norm estimate is retained.
Existence uses proved smooth regularity; no smoothness of the unknown is assumed.
The strong equation and its finite parallel forcing remain in
`FrameProjectedRegularity`. No collapse-uniform higher regularity is claimed here.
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

/-- The actual mean-zero projection on smooth forms. -/
def frameMeanComplement (k : ℕ) : DifferentialForm I M k →ₗ[ℝ] DifferentialForm I M k :=
  LinearMap.id - (frameMeanProjection g X hframe horth k).comp (toFormL2 g k)

omit [I.Boundaryless] in
/-- The smooth complement preserves the actual Hilbert orthogonal projection. -/
theorem toFormL2_frameMeanComplement {k : ℕ} (α : DifferentialForm I M k) :
    toFormL2 g k (frameMeanComplement g X hframe horth k α) =
      frameMeanComplementL2 g X hframe horth k (toFormL2 g k α) := by
  change toFormL2 g k (α - frameMeanProjection g X hframe horth k (toFormL2 g k α)) = _
  rw [map_sub, toFormL2_frameMeanProjection]
  rfl

private theorem projected_fst_smooth {k : ℕ} (α : DifferentialForm I M k) :
    (FrameH1.projectedHodgeDifferential g D X hframe horth hD ht hT k
      (toFrameH1 g X k α)).ofLp.1 =
      toFormL2 g (k + 1) (frameMeanComplement g X hframe horth (k + 1) (exteriorDerivative α)) := by
  change frameMeanComplementL2 g X hframe horth (k + 1)
    (FormH1.d g k (frameH1EquivFormH1 g D X hframe horth hD ht hT k (toFrameH1 g X k α))) = _
  rw [frameH1EquivFormH1_apply_smooth, FormH1.d_toFormH1, toFormL2_frameMeanComplement]

private theorem projected_snd_smooth {k : ℕ} (α : DifferentialForm I M (k + 1)) :
    (FrameH1.projectedHodgeDifferential g D X hframe horth hD ht hT (k + 1)
      (toFrameH1 g X (k + 1) α)).ofLp.2 = toFormL2 g k (codifferential g α) := by
  change FormH1.delta g (k + 1)
    (frameH1EquivFormH1 g D X hframe horth hD ht hT (k + 1)
      (toFrameH1 g X (k + 1) α)) = _
  rw [frameH1EquivFormH1_apply_smooth, FormH1.delta_toFormH1]
  rfl

private theorem smooth_projected_inner {k : ℕ} (α β : DifferentialForm I M (k + 1)) :
    ⟪FrameH1.projectedHodgeDifferential g D X hframe horth hD ht hT (k + 1)
        (toFrameH1 g X (k + 1) α),
      FrameH1.projectedHodgeDifferential g D X hframe horth hD ht hT (k + 1)
        (toFrameH1 g X (k + 1) β)⟫_ℝ =
      l2Pairing g (k + 2)
        (frameMeanComplement g X hframe horth (k + 2) (exteriorDerivative α))
        (frameMeanComplement g X hframe horth (k + 2) (exteriorDerivative β)) +
      l2Pairing g k (codifferential g α) (codifferential g β) := by
  rw [WithLp.prod_inner_apply, projected_fst_smooth, projected_fst_smooth,
    projected_snd_smooth, projected_snd_smooth, toFormL2_inner, toFormL2_inner]

private theorem smooth_projected_weak_iff {k : ℕ} (omega : DifferentialForm I M (k + 1))
    (α : smoothMeanZeroFrameForms g X hframe horth (k + 1)) :
    (∀ w : meanZeroFrameH1 g X hframe horth (k + 1),
      ⟪FrameH1.projectedHodgeDifferential g D X hframe horth hD ht hT (k + 1)
          (toFrameH1 g X (k + 1) (omega + α.val)),
        FrameH1.projectedHodgeDifferential g D X hframe horth hD ht hT (k + 1) w⟫_ℝ = 0) ↔
    ∀ β : smoothMeanZeroFrameForms g X hframe horth (k + 1),
      l2Pairing g (k + 2)
        (frameMeanComplement g X hframe horth (k + 2) (exteriorDerivative (omega + α.val)))
        (frameMeanComplement g X hframe horth (k + 2) (exteriorDerivative β.val)) +
      l2Pairing g k (codifferential g (omega + α.val)) (codifferential g β.val) = 0 := by
  constructor
  · intro h β
    have he := h (toMeanZeroFrameH1 g X hframe horth (k + 1) β)
    change ⟪FrameH1.projectedHodgeDifferential g D X hframe horth hD ht hT (k + 1)
        (toFrameH1 g X (k + 1) (omega + α.val)),
      FrameH1.projectedHodgeDifferential g D X hframe horth hD ht hT (k + 1)
        (toFrameH1 g X (k + 1) β.val)⟫_ℝ = 0 at he
    rwa [smooth_projected_inner] at he
  · intro h w
    refine (toMeanZeroFrameH1_denseRange g X hframe horth (k + 1)).induction ?_
      (isClosed_eq (by fun_prop) (by fun_prop)) w
    rintro _ ⟨β, rfl⟩
    change ⟪FrameH1.projectedHodgeDifferential g D X hframe horth hD ht hT (k + 1)
        (toFrameH1 g X (k + 1) (omega + α.val)),
      FrameH1.projectedHodgeDifferential g D X hframe horth hD ht hT (k + 1)
        (toFrameH1 g X (k + 1) β.val)⟫_ℝ = 0
    rw [smooth_projected_inner]
    exact h β

include D hD ht hT in
/-- Small torsion and the scalar variance bound give a unique smooth projected correction. -/
theorem existsUnique_smooth_projectedCorrection [NeZero (Module.finrank ℝ E)]
    (P b : ℝ) (hP0 : 0 ≤ P)
    (hP : ∀ f : C^∞⟮I, M; ℝ⟯, integralSmooth g (f^2) ≤
      P * l2Pairing g 1 (exteriorDerivative (zeroFormLinearEquiv.symm f))
        (exteriorDerivative (zeroFormLinearEquiv.symm f)) + b * (integralSmooth g f)^2)
    {k : ℕ}
    (hsmall : (9 * ((k + 1 : ℕ) : ℝ)^2 *
      ((2 * ((k + 1 : ℕ) : ℝ) + 1) * (Fintype.card ι : ℝ)^(k + 4) +
        (Fintype.card ι : ℝ)^6)) * t^2 * P ≤ 1 / 2)
    (hprojection : (9 * (((k + 1 : ℕ) : ℝ) + 1)^2 *
      ((2 * ((k + 1 : ℕ) : ℝ) + 3) * (Fintype.card ι : ℝ)^(k + 5) +
        (Fintype.card ι : ℝ)^6)) * t^2 * (8 * (P + 1)) ≤ 1 / 2)
    (omega : DifferentialForm I M (k + 1)) :
    ∃! α : smoothMeanZeroFrameForms g X hframe horth (k + 1),
      ∀ β : smoothMeanZeroFrameForms g X hframe horth (k + 1),
        l2Pairing g (k + 2)
          (frameMeanComplement g X hframe horth (k + 2) (exteriorDerivative (omega + α.val)))
          (frameMeanComplement g X hframe horth (k + 2) (exteriorDerivative β.val)) +
        l2Pairing g k (codifferential g (omega + α.val)) (codifferential g β.val) = 0 := by
  obtain ⟨u, hu, huniq⟩ := existsUnique_projectedCorrection g D X hframe horth hD ht hT
    P b hP0 hP hsmall hprojection (toFrameH1 g X (k + 1) omega)
  obtain ⟨α, _, hα, _, _⟩ := exists_smooth_projectedCorrection_strong
    g D X hframe horth hD ht hT omega u hu
  have hmem : α ∈ smoothMeanZeroFrameForms g X hframe horth (k + 1) := by
    change toFrameH1 g X (k + 1) α ∈ meanZeroFrameH1 g X hframe horth (k + 1)
    rw [hα]
    exact u.property
  let a : smoothMeanZeroFrameForms g X hframe horth (k + 1) := ⟨α, hmem⟩
  have ha : toMeanZeroFrameH1 g X hframe horth (k + 1) a = u := Subtype.ext hα
  refine ⟨a, (smooth_projected_weak_iff g D X hframe horth hD ht hT omega a).mp ?_, ?_⟩
  · intro w
    change ⟪FrameH1.projectedHodgeDifferential g D X hframe horth hD ht hT (k + 1)
        (toFrameH1 g X (k + 1) (omega + α)),
      FrameH1.projectedHodgeDifferential g D X hframe horth hD ht hT (k + 1) w⟫_ℝ = 0
    rw [map_add, hα]
    exact hu w
  · intro β hβ
    apply toMeanZeroFrameH1_injective g X hframe horth (k + 1)
    rw [ha]
    apply huniq
    intro w
    have h := (smooth_projected_weak_iff g D X hframe horth hD ht hT omega β).mpr hβ w
    simpa only [map_add, toMeanZeroFrameH1_coe] using h

include D hD ht hT in
/-- The smooth projected correction retains its quantitative covariant H1 energy bound. -/
theorem smooth_projectedCorrection_norm_sq_le (P b : ℝ) (hP0 : 0 ≤ P)
    (hP : ∀ f : C^∞⟮I, M; ℝ⟯, integralSmooth g (f^2) ≤
      P * l2Pairing g 1 (exteriorDerivative (zeroFormLinearEquiv.symm f))
        (exteriorDerivative (zeroFormLinearEquiv.symm f)) + b * (integralSmooth g f)^2)
    {k : ℕ}
    (hsmall : (9 * ((k + 1 : ℕ) : ℝ)^2 *
      ((2 * ((k + 1 : ℕ) : ℝ) + 1) * (Fintype.card ι : ℝ)^(k + 4) +
        (Fintype.card ι : ℝ)^6)) * t^2 * P ≤ 1 / 2)
    (hprojection : (9 * (((k + 1 : ℕ) : ℝ) + 1)^2 *
      ((2 * ((k + 1 : ℕ) : ℝ) + 3) * (Fintype.card ι : ℝ)^(k + 5) +
        (Fintype.card ι : ℝ)^6)) * t^2 * (8 * (P + 1)) ≤ 1 / 2)
    (omega : DifferentialForm I M (k + 1))
    (α : smoothMeanZeroFrameForms g X hframe horth (k + 1))
    (hα : ∀ β : smoothMeanZeroFrameForms g X hframe horth (k + 1),
      l2Pairing g (k + 2)
        (frameMeanComplement g X hframe horth (k + 2) (exteriorDerivative (omega + α.val)))
        (frameMeanComplement g X hframe horth (k + 2) (exteriorDerivative β.val)) +
      l2Pairing g k (codifferential g (omega + α.val)) (codifferential g β.val) = 0) :
    ‖toFrameH1 g X (k + 1) α.val‖^2 ≤ 16 * (P + 1) *
      (l2Pairing g (k + 2)
        (frameMeanComplement g X hframe horth (k + 2) (exteriorDerivative omega))
        (frameMeanComplement g X hframe horth (k + 2) (exteriorDerivative omega)) +
        l2Pairing g k (codifferential g omega) (codifferential g omega)) := by
  have hweak := (smooth_projected_weak_iff g D X hframe horth hD ht hT omega α).mpr hα
  have hn := projectedCorrection_norm_sq_le g D X hframe horth hD ht hT
    P b hP0 hP hsmall hprojection (toFrameH1 g X (k + 1) omega)
    (toMeanZeroFrameH1 g X hframe horth (k + 1) α)
    (fun w => by simpa only [map_add, toMeanZeroFrameH1_coe] using hweak w)
  have he := smooth_projected_inner g D X hframe horth hD ht hT omega omega
  rw [real_inner_self_eq_norm_sq] at he
  rw [he] at hn
  exact hn

end DifferentialGeometry.Geometry.Hodge.Frame

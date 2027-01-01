/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameWeakSolution
import RicciFlow.Geometry.Hodge.FrameMeanRepresenters
/-!
# From the constrained Hodge equation to all actual test forms

The residual of a mean-zero weak solution vanishes on the actual kernel of the
coefficient-integral map. It therefore factors through that finite-dimensional
map. Its Hilbert adjoint is already proved to be represented by explicit smooth
metric-coframe wedges. Adding this constructed smooth correction to the forcing
produces an equation on every covariant H1 test form, hence on every actual
smooth form with its ordinary exterior derivative and codifferential.

No elliptic regularity, maximal-domain identification, quantitative bound on the
multiplier, or scalar Poincare estimate is assumed or asserted here. The input
is the constrained weak equation produced by the preceding variational solver.
-/

noncomputable section
open Bundle
open scoped Manifold ContDiff BigOperators InnerProductSpace
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm
private theorem exists_inner_factor_of_ker_le
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (Q : V →L[ℝ] W) (R : V →L[ℝ] ℝ) (h : Q.ker ≤ R.ker) :
    ∃ a : W, ∀ v, R v = ⟪a, Q v⟫_ℝ := by
  obtain ⟨r, hr⟩ := Q.toLinearMap.rangeRestrict.exists_rightInverse_of_surjective
    Q.toLinearMap.range_rangeRestrict
  obtain ⟨L, hL⟩ := (R.toLinearMap.comp r).exists_extend
  refine ⟨(InnerProductSpace.toDual ℝ W).symm L.toContinuousLinearMap, ?_⟩
  intro v
  rw [InnerProductSpace.toDual_symm_apply]
  have hv : v - r (Q.toLinearMap.rangeRestrict v) ∈ Q.ker := by
    change Q (v - r (Q.toLinearMap.rangeRestrict v)) = 0
    rw [map_sub]
    have hr' := congrArg Subtype.val (LinearMap.congr_fun hr (Q.toLinearMap.rangeRestrict v))
    change Q (r (Q.toLinearMap.rangeRestrict v)) = Q v at hr'
    rw [hr', sub_self]
  have hRv := h hv
  change R (v - r (Q.toLinearMap.rangeRestrict v)) = 0 at hRv
  rw [map_sub, sub_eq_zero] at hRv
  exact hRv.trans (LinearMap.congr_fun hL (Q.toLinearMap.rangeRestrict v)).symm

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

/-- A constrained weak solution satisfies the full equation with an explicit smooth correction. -/
theorem meanZero_hodgeWeakSolution_exists_smooth_correction {k : ℕ} (f : FormL2 g k)
    (u : meanZeroFrameH1 g X hframe horth k)
    (hu : ∀ v : meanZeroFrameH1 g X hframe horth k,
      meanZeroHodgeBilinear g D X hframe horth hD ht hT k u v =
        ⟪f, FrameH1.value g X k v⟫_ℝ) :
    ∃ a : PiLp 2 (fun _ : Fin k → ι => ℝ), ∀ v : FrameH1 g X k,
      ⟪FrameH1.hodgeDifferential g D X hframe horth hD ht hT k u,
        FrameH1.hodgeDifferential g D X hframe horth hD ht hT k v⟫_ℝ =
      ⟪f + toFormL2 g k (meanRepresenter g X k a), FrameH1.value g X k v⟫_ℝ := by
  let L := FrameH1.hodgeDifferential g D X hframe horth hD ht hT k
  let Q := (coefficientIntegralsL2 g X hframe horth k).comp (FrameH1.value g X k)
  let R : FrameH1 g X k →L[ℝ] ℝ :=
    (innerSL ℝ (L u)).comp L - (innerSL ℝ f).comp (FrameH1.value g X k)
  have hker : Q.ker ≤ R.ker := by
    intro v hv
    have hv' : v ∈ meanZeroFrameH1 g X hframe horth k := hv
    change ⟪L u, L v⟫_ℝ - ⟪f, FrameH1.value g X k v⟫_ℝ = 0
    exact sub_eq_zero.mpr (hu ⟨v, hv'⟩)
  obtain ⟨a, ha⟩ := exists_inner_factor_of_ker_le Q R hker
  refine ⟨a, fun v => ?_⟩
  have h := ha v
  change ⟪L u, L v⟫_ℝ - ⟪f, FrameH1.value g X k v⟫_ℝ =
    ⟪a, coefficientIntegralsL2 g X hframe horth k (FrameH1.value g X k v)⟫_ℝ at h
  rw [← inner_meanRepresenter g X hframe horth] at h
  rw [inner_add_left]
  exact sub_eq_iff_eq_add.mp h |>.trans (add_comm _ _)

/-- Pairing the actual joint differential against any smooth test form. -/
theorem FrameH1.hodgeDifferential_inner_right_smooth {k : ℕ}
    (u : FrameH1 g X k) (β : DifferentialForm I M k) :
    ⟪hodgeDifferential g D X hframe horth hD ht hT k u,
      hodgeDifferential g D X hframe horth hD ht hT k (toFrameH1 g X k β)⟫_ℝ =
      ⟪(hodgeDifferential g D X hframe horth hD ht hT k u).fst,
        toFormL2 g (k + 1) (exteriorDerivative β)⟫_ℝ +
      ⟪(hodgeDifferential g D X hframe horth hD ht hT k u).snd,
        toFormL2 g (k - 1) (codifferentialInDegree g k β)⟫_ℝ := by
  rw [WithLp.prod_inner_apply]
  change ⟪_, FormH1.d g k (frameH1EquivFormH1 g D X hframe horth hD ht hT k
      (toFrameH1 g X k β))⟫_ℝ +
    ⟪_, FormH1.delta g k (frameH1EquivFormH1 g D X hframe horth hD ht hT k
      (toFrameH1 g X k β))⟫_ℝ = _
  rw [frameH1EquivFormH1_apply_smooth, FormH1.d_toFormH1, FormH1.delta_toFormH1]
  rfl

/-- The corrected forcing satisfies the actual geometric weak equation on all smooth forms. -/
theorem meanZero_hodgeWeakSolution_exists_full_smooth_tests {k : ℕ} (f : FormL2 g k)
    (u : meanZeroFrameH1 g X hframe horth k)
    (hu : ∀ v : meanZeroFrameH1 g X hframe horth k,
      meanZeroHodgeBilinear g D X hframe horth hD ht hT k u v =
        ⟪f, FrameH1.value g X k v⟫_ℝ) :
    ∃ a : PiLp 2 (fun _ : Fin k → ι => ℝ), ∀ β : DifferentialForm I M k,
      ⟪(FrameH1.hodgeDifferential g D X hframe horth hD ht hT k u).fst,
        toFormL2 g (k + 1) (exteriorDerivative β)⟫_ℝ +
      ⟪(FrameH1.hodgeDifferential g D X hframe horth hD ht hT k u).snd,
        toFormL2 g (k - 1) (codifferentialInDegree g k β)⟫_ℝ =
      ⟪f + toFormL2 g k (meanRepresenter g X k a), toFormL2 g k β⟫_ℝ := by
  obtain ⟨a, ha⟩ := meanZero_hodgeWeakSolution_exists_smooth_correction
    g D X hframe horth hD ht hT f u hu
  refine ⟨a, fun β => ?_⟩
  rw [← FrameH1.hodgeDifferential_inner_right_smooth]
  exact ha (toFrameH1 g X k β)
end DifferentialGeometry.Geometry.Hodge.Frame

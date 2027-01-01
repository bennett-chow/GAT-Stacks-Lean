/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Slicing.HorizontalLift.Gram
import RicciFlow.CheegerNaber2015.Slicing.HorizontalLift.ProfileBounds

/-! The smooth horizontal lift, its exact projected velocity, and metric speed. -/

noncomputable section

open Bundle Manifold Set Filter Finset
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace DifferentialGeometry.HorizontalLift

open Geometry.Operator Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The coefficient of the ath lifted gradient in the direction v. -/
def component (g : SmoothRiemannianMetric I M) {k : ℕ} (u : Fin k → M → ℝ)
    {θ : ℝ} (hθ : 0 < θ) (v : Target k) (a : Fin k) (x : M) : ℝ :=
  coefficient k hθ (gram g u x) v a

/-- The horizontal lift obtained from the cutoff inverse of the original Gram matrix. -/
def field (g : SmoothRiemannianMetric I M) {k : ℕ} (u : Fin k → M → ℝ)
    {θ : ℝ} (hθ : 0 < θ) (v : Target k) (x : M) : TangentSpace I x :=
  ∑ a, component g u hθ v a x • gradFun g (u a) x

/-- The inner weight for the original tuple. -/
def goodWeight (g : SmoothRiemannianMetric I M) {k : ℕ} (u : Fin k → M → ℝ)
    {θ : ℝ} (hθ : 0 < θ) (x : M) : ℝ := weight k hθ (gram g u x)

/-- The projected lift is the cutoff scalar times the prescribed vector, at every point. -/
theorem mfderiv_field_coord (g : SmoothRiemannianMetric I M) {k : ℕ} (u : Fin k → M → ℝ)
    {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (v : Target k) (a : Fin k) (x : M) :
    mfderiv I 𝓘(ℝ, ℝ) (u a) x (field g u hθ v x) = cutoff k hθ (gram g u x) * v a := by
  have hh := congrArg (fun y : Target k => y a) (operator_coefficient_apply hθ hθ1 (gram g u x) v)
  rw [← inner_gradFun g (u a) x, field, map_sum]
  simp only [map_smul, smul_eq_mul]
  change (∑ b, component g u hθ v b x * gram g u x a b) = _
  rw [show (∑ b, component g u hθ v b x * gram g u x a b) =
      operator k (gram g u x) (coefficient k hθ (gram g u x) v) a by
    rw [operator_apply_coord]
    exact sum_congr rfl fun b _ => mul_comm _ _]
  exact hh

/-- The projected velocity is exactly v wherever the inner weight is nonzero. -/
theorem mfderiv_field_coord_of_weight_ne_zero (g : SmoothRiemannianMetric I M) {k : ℕ}
    (u : Fin k → M → ℝ) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (v : Target k) {x : M}
    (hq : goodWeight g u hθ x ≠ 0) (a : Fin k) :
    mfderiv I 𝓘(ℝ, ℝ) (u a) x (field g u hθ v x) = v a := by
  rw [mfderiv_field_coord g u hθ hθ1 v a x,
    cutoff_eq_one_of_mem_weight_tsupport hθ (subset_tsupport _ hq), one_mul]

/-- The lift has speed at most (1+2θ) times the prescribed target speed. -/
theorem speed_field_le (g : SmoothRiemannianMetric I M) {k : ℕ} (u : Fin k → M → ℝ)
    {θ : ℝ} (hθ : 0 < θ) (hθh : θ ≤ 1 / 2) (v : Target k) (x : M) :
    Real.sqrt (g.inner x (field g u hθ v x) (field g u hθ v x)) ≤ (1 + 2 * θ) * ‖v‖ := by
  let X := field g u hθ v x
  let c := coefficient k hθ (gram g u x) v
  let χ := cutoff k hθ (gram g u x)
  have hat (a : Fin k) : g.inner x (gradFun g (u a) x) X = χ * v a :=
    (inner_gradFun g (u a) x X).trans (mfderiv_field_coord g u hθ (by linarith) v a x)
  have he : g.inner x X X = inner ℝ c (χ • v) := by
    change g.inner x (∑ a : Fin k, c a • gradFun g (u a) x) X = _
    simp only [map_sum, _root_.sum_apply, map_smul, _root_.smul_apply, smul_eq_mul, hat,
      PiLp.inner_apply, PiLp.smul_apply, Real.inner_apply]
  have hn : ‖χ • v‖ ≤ ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (cutoff k hθ).nonneg]
    exact mul_le_of_le_one_left (norm_nonneg _) (cutoff k hθ).le_one
  have hnon : 0 ≤ (1 + 2 * θ) * ‖v‖ := by positivity
  apply Real.sqrt_le_iff.mpr ⟨hnon, ?_⟩
  change g.inner x X X ≤ _
  rw [he]
  apply (real_inner_le_norm c (χ • v)).trans
  apply (mul_le_mul (norm_coefficient_apply_le hθ hθh _ v) hn (norm_nonneg _) hnon).trans
  rw [sq]
  exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hθ.le (norm_nonneg v)]) hnon

variable [I.Boundaryless] [T2Space M]

/-- The gradient section is smooth on the open set where its scalar is smooth. -/
theorem contMDiffOn_gradFun_section (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    {U : Set M} (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (fun x => TotalSpace.mk' E x (gradFun g f x)) U := by
  intro x hx
  obtain ⟨F, hF, hFf⟩ := exists_smooth_germ hU hx hf
  apply ContMDiffAt.contMDiffWithinAt
  apply (gradFun_contMDiff_total_section g hF x).congr_of_eventuallyEq
  filter_upwards [hFf.eventuallyEq_nhds] with y hy
  congr 1
  rw [gradFun_def, gradFun_def, hy.mfderiv_eq]
  rfl

/-- Every scalar coefficient is smooth on the original smoothness domain. -/
theorem contMDiffOn_component (g : SmoothRiemannianMetric I M) {k : ℕ} (u : Fin k → M → ℝ)
    {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (v : Target k) (a : Fin k) {U : Set M}
    (hU : IsOpen U) (hu : ∀ a, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u a) U) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (component g u hθ v a) U := by
  let L := (EuclideanSpace.proj a : Target k →L[ℝ] ℝ).comp
    (ContinuousLinearMap.apply ℝ (Target k) v)
  exact (L.contDiff.comp (contDiff_coefficient hθ hθ1)).contMDiff.comp_contMDiffOn
    (contMDiffOn_gradientGram g u hU hu)

/-- The actual vector field is a smooth local section on the original smoothness region. -/
theorem contMDiffOn_field (g : SmoothRiemannianMetric I M) {k : ℕ} (u : Fin k → M → ℝ)
    {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (v : Target k) {U : Set M} (hU : IsOpen U)
    (hu : ∀ a, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u a) U) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (fun x => TotalSpace.mk' E x (field g u hθ v x)) U := by
  apply ContMDiffOn.sum_section (s := univ)
  intro a _
  exact (contMDiffOn_component g u hθ hθ1 v a hU hu).smul_section
    (contMDiffOn_gradFun_section g hU (hu a))

/-- The inner weight is smooth on the same region. -/
theorem contMDiffOn_goodWeight (g : SmoothRiemannianMetric I M) {k : ℕ} (u : Fin k → M → ℝ)
    {θ : ℝ} (hθ : 0 < θ) {U : Set M} (hU : IsOpen U)
    (hu : ∀ a, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u a) U) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (goodWeight g u hθ) U := by
  have hq : ContDiff ℝ ∞ (weight k hθ) := (weight k hθ).contDiff
  exact hq.contMDiff.comp_contMDiffOn (contMDiffOn_gradientGram g u hU hu)

end DifferentialGeometry.HorizontalLift

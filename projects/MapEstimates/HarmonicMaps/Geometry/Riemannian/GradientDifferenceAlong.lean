/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import DifferentialGeometry.Geometry.Comparison.Variation.Covariant.ChainRule
import HarmonicMaps.Geometry.Riemannian.HessianOperatorBounds
import HarmonicMaps.Geometry.Riemannian.CovariantDisplacementIntegral
import DifferentialGeometry.Geometry.Comparison.Variation.Jacobi.Coordinates
import Mathlib.Analysis.Calculus.MeanValue

/-! # Gradient and covector differences along actual curves

Local Hessian estimates are integrated along the given curve and parallel field. -/

noncomputable section
open Set Filter Bundle Manifold MeasureTheory
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open Variation CovariantDerivativeAlong
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem local_grad_smooth
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {U : Set M} {x : M}
    (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ) ∞ f U) (hx : x ∈ U) :
    ContMDiffAt I I.tangent ∞ (T% fun z => gradFun g f z) x := by
  obtain ⟨F, hF, hFf⟩ := DifferentialGeometry.exists_smooth_germ (I := I) hU hx hf
  have heq : (T% fun z => gradFun g F z) =ᶠ[𝓝 x] (T% fun z => gradFun g f z) := by
    filter_upwards [hFf.eventuallyEq_nhds] with y hy
    change TotalSpace.mk' E y (gradFun g F y) = TotalSpace.mk' E y (gradFun g f y)
    congr 1
    unfold gradFun
    rw [hy.mfderiv_eq]
    rfl
  exact (gradFun_contMDiff_total_section g hF x).congr_of_eventuallyEq heq.symm

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Hessian errors for two local potentials control their gradient difference
relative to parallel transport by the integral of the errors times actual speed. -/
theorem norm_grad_difference_sub_parallel_le_integral
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    {f h : M → ℝ} {U W : Set M} {T : Set ℝ} {a b : ℝ}
    (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ) ∞ f U)
    (hW : IsOpen W) (hh : ContMDiffOn I 𝓘(ℝ) ∞ h W)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I (2 : ℕ∞) γ T)
    (hT : IsOpen T) (hab : a ≤ b) (hseg : Icc a b ⊆ T)
    (hγU : MapsTo γ (Icc a b) U) (hγW : MapsTo γ (Icc a b) W)
    (P : ∀ t : ℝ, TangentSpace I (γ t))
    (hPdiff : ∀ t ∈ Icc a b, DifferentiableAt ℝ (chartRepAt (I := I) γ P t) t)
    (hPpar : ∀ t ∈ Icc a b, covDerivAlong (I := I) g γ P t = 0)
    (hPa : P a = gradFun g f (γ a) - gradFun g h (γ a))
    {C D : ℝ → ℝ} (hC : ∀ t ∈ Icc a b, 0 ≤ C t) (hD : ∀ t ∈ Icc a b, 0 ≤ D t)
    (hfb : ∀ t ∈ Icc a b, ∀ v : TangentSpace I (γ t),
      |hessFun g f (γ t) v v - g.inner (γ t) v v| ≤ C t * g.inner (γ t) v v)
    (hhb : ∀ t ∈ Icc a b, ∀ v : TangentSpace I (γ t),
      |hessFun g h (γ t) v v - g.inner (γ t) v v| ≤ D t * g.inner (γ t) v v)
    (hA : IntervalIntegrable (fun t => (C t + D t) *
      Real.sqrt (g.inner (γ t) (curveVelocity (I := I) γ t)
        (curveVelocity (I := I) γ t))) volume a b) :
    let Z := gradFun g f (γ b) - gradFun g h (γ b) - P b
    Real.sqrt (g.inner (γ b) Z Z) ≤ ∫ t in a..b, (C t + D t) *
      Real.sqrt (g.inner (γ t) (curveVelocity (I := I) γ t)
        (curveVelocity (I := I) γ t)) := by
  let F : ∀ t, TangentSpace I (γ t) := fun t => gradFun g f (γ t)
  let H : ∀ t, TangentSpace I (γ t) := fun t => gradFun g h (γ t)
  let V : ∀ t, TangentSpace I (γ t) := fun t => F t - H t
  have hγat t (ht : t ∈ Icc a b) : ContMDiffAt 𝓘(ℝ, ℝ) I 1 γ t :=
    ((hγ t (hseg ht)).contMDiffAt (hT.mem_nhds (hseg ht))).of_le (by norm_num)
  have hFmd t (ht : t ∈ Icc a b) : MDiffAt (T% fun z => gradFun g f z) (γ t) :=
    (local_grad_smooth g hU hf (hγU ht)).mdifferentiableAt (by simp)
  have hHmd t (ht : t ∈ Icc a b) : MDiffAt (T% fun z => gradFun g h z) (γ t) :=
    (local_grad_smooth g hW hh (hγW ht)).mdifferentiableAt (by simp)
  have hFdiff t (ht : t ∈ Icc a b) :
      DifferentiableAt ℝ (chartRepAt (I := I) γ F t) t :=
    (mdifferentiableAt_tangentField_iff.mp
      ((hFmd t ht).comp t ((hγat t ht).mdifferentiableAt (by simp)))).2
  have hHdiff t (ht : t ∈ Icc a b) :
      DifferentiableAt ℝ (chartRepAt (I := I) γ H t) t :=
    (mdifferentiableAt_tangentField_iff.mp
      ((hHmd t ht).comp t ((hγat t ht).mdifferentiableAt (by simp)))).2
  have hVeq : V = fun t => F t + (-1 : ℝ) • H t := by
    funext t
    simp only [V, neg_one_smul, sub_eq_add_neg]
  have hHneg t (ht : t ∈ Icc a b) :
      DifferentiableAt ℝ (chartRepAt (I := I) γ (fun s => (-1 : ℝ) • H s) t) t := by
    rw [chartRepAt_smul]
    exact (hHdiff t ht).const_smul _
  have hVdiff t (ht : t ∈ Icc a b) :
      DifferentiableAt ℝ (chartRepAt (I := I) γ V t) t := by
    rw [hVeq, chartRepAt_add]
    exact (hFdiff t ht).add (hHneg t ht)
  have hcov t (ht : t ∈ Icc a b) : covDerivAlong (I := I) g γ V t =
      (LeviCivita g).toFun (fun z => gradFun g f z) (γ t) (curveVelocity (I := I) γ t) -
      (LeviCivita g).toFun (fun z => gradFun g h z) (γ t) (curveVelocity (I := I) γ t) := by
    rw [hVeq, covDerivAlong_add g γ F _ t (hFdiff t ht) (hHneg t ht), covDerivAlong_smul]
    rw [covDerivAlong_eq_leviCivita_of_eventuallyEq g γ t (hγat t ht) (hFmd t ht)
      (Filter.EventuallyEq.rfl (f := F))]
    rw [covDerivAlong_eq_leviCivita_of_eventuallyEq g γ t (hγat t ht) (hHmd t ht)
      (Filter.EventuallyEq.rfl (f := H))]
    simp only [neg_one_smul, sub_eq_add_neg]
    rfl
  apply norm_sub_parallel_le_integral_covDeriv_bound g γ V P hγ hT hab hseg
    hVdiff hPdiff hPpar hPa hA
  intro t ht
  rw [hcov t ht]
  exact norm_covDeriv_grad_difference_le_of_hessian_bounds g
    hU hf (hγU ht) hW hh (hγW ht) (hC t ht) (hD t ht)
    (hfb t ht) (hhb t ht) (curveVelocity (I := I) γ t)

end DifferentialGeometry.Geometry.Riemannian
end

noncomputable section
open Set Filter Bundle Manifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open Variation CovariantDerivativeAlong
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A local covariant Hessian bound controls the change in the differential
evaluated on an actual parallel vector field along a locally C1 curve. -/
theorem abs_mvfderiv_parallel_sub_le_of_hessian_bound
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {U : Set M}
    (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ) ∞ f U)
    (γ : ℝ → M) {a b : ℝ} (hab : a ≤ b)
    (hγ : ∀ t ∈ Icc a b, ContMDiffAt 𝓘(ℝ, ℝ) I 1 γ t)
    (hmem : MapsTo γ (Icc a b) U)
    (P : ∀ t : ℝ, TangentSpace I (γ t))
    (hPdiff : ∀ t ∈ Icc a b, DifferentiableAt ℝ (chartRepAt (I := I) γ P t) t)
    (hPpar : ∀ t ∈ Icc a b, covDerivAlong (I := I) g γ P t = 0)
    {C L W : ℝ} (hC : 0 ≤ C)
    (hspeed : ∀ t ∈ Icc a b,
      Real.sqrt (g.inner (γ t) (curveVelocity (I := I) γ t)
        (curveVelocity (I := I) γ t)) ≤ L)
    (hPbound : ∀ t ∈ Icc a b, Real.sqrt (g.inner (γ t) (P t) (P t)) ≤ W)
    (hhess : ∀ t ∈ Icc a b, ∀ v w : TangentSpace I (γ t),
      |hessFun g f (γ t) v w| ≤
        C * Real.sqrt (g.inner (γ t) v v) * Real.sqrt (g.inner (γ t) w w)) :
    |mvfderiv I f (γ b) (P b) - mvfderiv I f (γ a) (P a)| ≤
      C * L * W * (b - a) := by
  have hL : 0 ≤ L := (Real.sqrt_nonneg _).trans (hspeed a ⟨le_rfl, hab⟩)
  let F : ∀ t, TangentSpace I (γ t) := fun t => gradFun g f (γ t)
  let q : ℝ → ℝ := fun t => mvfderiv I f (γ t) (P t)
  let q' : ℝ → ℝ := fun t => hessFun g f (γ t) (curveVelocity (I := I) γ t) (P t)
  have hderiv (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt q (q' t) t := by
    have hFmd : MDiffAt (T% fun z => gradFun g f z) (γ t) :=
      (local_grad_smooth g hU hf (hmem ht)).mdifferentiableAt (by simp)
    have hFdiff : DifferentiableAt ℝ (chartRepAt (I := I) γ F t) t :=
      (mdifferentiableAt_tangentField_iff.mp
        (hFmd.comp t ((hγ t ht).mdifferentiableAt (by simp)))).2
    have hd := parInner_deriv (by norm_num : (1 : WithTop ℕ∞) ≤ 1)
      g γ P F t (hγ t ht) (hPdiff t ht) hFdiff (hPpar t ht)
    have hcov := covDerivAlong_eq_leviCivita_of_eventuallyEq g γ t (hγ t ht) hFmd
      (Filter.EventuallyEq.rfl (f := F))
    have heval : (fun s => g.inner (γ s) (P s) (F s)) = q := by
      funext s
      exact inner_gradFun_right g f (γ s) (P s)
    rw [heval, hcov, g.symm] at hd
    rw [← hessFun_eq_cov_local g hU hf (hmem ht)] at hd
    exact hd
  have hbound (t : ℝ) (ht : t ∈ Icc a b) : ‖q' t‖ ≤ C * L * W := by
    rw [Real.norm_eq_abs]
    exact (hhess t ht _ _).trans
      (mul_le_mul
        (mul_le_mul_of_nonneg_left (hspeed t ht) hC)
        (hPbound t ht) (Real.sqrt_nonneg _) (mul_nonneg hC hL))
  have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hderiv t ht).hasDerivWithinAt) hbound
    (show a ∈ Icc a b from ⟨le_rfl, hab⟩)
    (show b ∈ Icc a b from ⟨hab, le_rfl⟩)
  simpa only [q, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] using h

end DifferentialGeometry.Geometry.Riemannian
end

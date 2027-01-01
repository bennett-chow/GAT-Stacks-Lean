/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.HessianLocalComposition

/-! # Finite sums of actual local Hessians -/
set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The actual intrinsic Hessian is additive on smooth scalar functions. -/
theorem hessian_add (g : SmoothRiemannianMetric I M) {f h : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ) ∞ h)
    (x : M) (v w : TangentSpace I x) :
    hessFun g (fun y => f y + h y) x v w = hessFun g f x v w + hessFun g h x v w := by
  have hgrad : (fun y => gradFun g (fun z => f z + h z) y) =
      (fun y => gradFun g f y) + (fun y => gradFun g h y) := by
    funext y
    exact gradientFun_add g (hf.mdifferentiable (by simp) y) (hh.mdifferentiable (by simp) y)
  rw [hessFun_eq_cov_grad g (f := fun y => f y + h y) (hf.add hh), hgrad]
  rw [(LeviCivita g).isCovariantDerivativeOnUniv.add
    ((gradFun_contMDiff_total g hf).mdifferentiable (by simp) x)
    ((gradFun_contMDiff_total g hh).mdifferentiable (by simp) x)]
  simp only [add_apply, map_add]
  rw [← hessFun_eq_cov_grad g hf x v w, ← hessFun_eq_cov_grad g hh x v w]

/-- Finite smooth sums commute with the actual Hessian. -/
theorem hessian_finset_sum (g : SmoothRiemannianMetric I M)
    {ι : Type*} (s : Finset ι) (f : ι → M → ℝ)
    (hf : ∀ i ∈ s, ContMDiff I 𝓘(ℝ) ∞ (f i)) (x : M) (v w : TangentSpace I x) :
    hessFun g (fun y => ∑ i ∈ s, f i y) x v w = ∑ i ∈ s, hessFun g (f i) x v w := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hz := congrArg (fun F => F x v w) (hessFun_smul g 0 (fun _ : M => (0 : ℝ)))
    simp only [zero_smul, Pi.zero_apply, Pi.zero_def] at hz
    change hessFun g (fun _ : M => (0 : ℝ)) x v w = 0 at hz
    simpa only [Finset.sum_empty] using hz
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self _ _)
    have hfs : ∀ i ∈ s, ContMDiff I 𝓘(ℝ) ∞ (f i) :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [hessian_add g hfa (contMDiff_finsetSum hfs), ih hfs]

/-- Local smoothness on a common open set is enough for a finite Hessian sum. -/
theorem hessian_finset_sum_of_contMDiffOn (g : SmoothRiemannianMetric I M)
    {ι : Type*} (s : Finset ι) (f : ι → M → ℝ) {U : Set M} {x : M}
    (hU : IsOpen U) (hf : ∀ i, ContMDiffOn I 𝓘(ℝ) ∞ (f i) U)
    (hx : x ∈ U) (v w : TangentSpace I x) :
    hessFun g (fun y => ∑ i ∈ s, f i y) x v w = ∑ i ∈ s, hessFun g (f i) x v w := by
  classical
  choose F hF he using fun i => exists_smooth_germ hU hx (hf i)
  have hsum : (fun y => ∑ i ∈ s, F i y) =ᶠ[𝓝 x] (fun y => ∑ i ∈ s, f i y) := by
    filter_upwards [(Filter.eventually_all_finset s).mpr (fun i _ => he i)] with y hy
    exact Finset.sum_congr rfl (fun i hi => hy i hi)
  rw [← hessFun_congr g hsum, hessian_finset_sum g s F (fun i _ => hF i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [hessFun_congr g (he i)]

end RicciFlow.Geometry.Operator

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Curvature.NullityNormFour
import DifferentialGeometry.Geometry.Curvature.OperatorRicci
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Identities.ContractedBianchi
import DifferentialGeometry.Geometry.Comparison.Splitting.AffineFunctionFlow

/-! # Four-dimensional curvature with a null direction

The restriction of curvature to the orthogonal three-plane is determined by
its Ricci contractions. We use the three-dimensional algebraic reconstruction
from the pinned differential geometry library. No completeness of the metric
or of its null leaves is required.
-/

noncomputable section
open scoped Manifold ContDiff BigOperators
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator

namespace RicciFlow.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [T2Space M] in
private theorem exists_basis_with_unit_vector
    (g : SmoothRiemannianMetric I M) (x : M) (hd : Module.finrank ℝ E = 4)
    (v : TangentSpace I x) (hv : g.inner x v v = 1) :
    ∃ b : Module.Basis (Fin 4) ℝ (TangentSpace I x), b 0 = v ∧
      ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0 := by
  let D := (tangentMetricData g x).metric
  let _ : InnerProductSpace.Core ℝ (TangentSpace I x) := D.toCore
  let _ : NormedAddCommGroup (TangentSpace I x) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ (TangentSpace I x) _ _ _ D.toCore
  let _ : InnerProductSpace ℝ (TangentSpace I x) :=
    @InnerProductSpace.ofCore ℝ (TangentSpace I x) _ _ _ D.toCore.toCore
  have hv' : inner ℝ v v = 1 := by rw [D.toCore_inner]; exact hv
  have ho : Orthonormal ℝ (({0} : Set (Fin 4)).domRestrict (fun _ => v)) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i = j := Subtype.ext (i.property.trans j.property.symm)
    subst j
    simpa only [Set.domRestrict_apply, ite_true] using hv'
  obtain ⟨b, hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq
    (show Module.finrank ℝ (TangentSpace I x) = Fintype.card (Fin 4) from hd)
  refine ⟨b.toBasis, hb 0 rfl, fun i j => ?_⟩
  change D.inner (b i) (b j) = _
  rw [← D.toCore_inner, b.inner_eq_ite]

variable [I.Boundaryless]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private theorem sum_four_coordinates {ι : Type*} [Fintype ι] (A : ι → ι → ι → ι → ℝ) :
    (∑ s : Fin 4 → ι, A (s 0) (s 1) (s 2) (s 3)) = ∑ i, ∑ j, ∑ k, ∑ l, A i j k l := by
  rw [sum_fin_succ_fun 3]
  simp_rw [sum_fin_succ_fun 2, sum_fin_succ_fun 1, sum_fin_one_fun]
  rfl

/-- On the full curvature tensor, a unit direction in the curvature nullity
yields the exact three-dimensional norm identity at this point. -/
theorem normSq_Rm_add_scalar_sq_of_unit_nullity
    (g : SmoothRiemannianMetric I M) (hd : Module.finrank ℝ E = 4) (x : M)
    (v : TangentSpace I x) (hv : g.inner x v v = 1)
    (hn : ∀ a b : TangentSpace I x, riemannOp (LeviCivita g) x a b v = 0) :
    normSq0S g x 4 (metricRm04At g x) + (metricScalarAt g x) ^ 2 =
      4 * normSq0S g x 2 (metricRicciAt g x) := by
  classical
  obtain ⟨b, hb, horth⟩ := exists_basis_with_unit_vector g x hd v hv
  let R := fun i j k l : Fin 4 => metricRm04StandardAt g x (b i) (b j) (b k) (b l)
  have hR : IsAlgCurvForm (metricRm04StandardAt g x) :=
    mem_algebraicCurvatureTensorSubmodule.mp
      (metricRm04At_mem_algebraicCurvatureTensorSubmodule g x)
  have h₀ (i j k : Fin 4) : R i j 0 k = 0 := by
    dsimp only [R]
    rw [rm04_eq_inner_riem, hb, hn, map_zero]
  let C := fun i j : Fin 4 => ricciTensor g x (b i) (b j)
  let e := finCongr hd
  have hort (a c : Fin (Module.finrank ℝ E)) :
      g.inner x (b (e a)) (b (e c)) = if a = c then 1 else 0 := by
    simp only [horth, Equiv.apply_eq_iff_eq]
  have htrace (i j : Fin 4) : C i j = ∑ a, R a i j a := by
    dsimp only [C]
    rw [ricciTensor_eq_orthonormal_trace g x (b i) (b j) (fun a => b (e a)) hort,
      ← e.sum_comp (fun a => R a i j a)]
    apply Finset.sum_congr rfl
    intro a _
    exact (g.symm x _ _).trans (rm04_eq_inner_riem g x _ _ _ _).symm
  have hscalar : metricScalarAt g x = ∑ i, C i i := by
    rw [metricScalar_eq_scal, scalarCurv_eq_orthonormal_trace g x (fun a => b (e a)) hort]
    exact e.sum_comp (fun a => C a a)
  have h4 (s : Fin 4 → Fin 4) :
      component0S b (metricRm04At g x) s = R (s 0) (s 1) (s 2) (s 3) := by
    have hs : (fun a : Fin 4 => b (s a)) =
        vec4 (I := I) (b (s 0)) (b (s 1)) (b (s 2)) (b (s 3)) := by
      funext a
      fin_cases a <;> rfl
    simp only [component0S_apply, hs]
    rfl
  have h2 (s : Fin 2 → Fin 4) : component0S b (metricRicciAt g x) s = C (s 0) (s 1) := by
    have hs : (fun a : Fin 2 => b (s a)) = vec2 (I := I) (b (s 0)) (b (s 1)) := by
      funext a
      fin_cases a <;> rfl
    simp only [component0S_apply, hs]
    exact metricRicciAt_apply_eq_ricciTensor g x _ _
  have hi := metricInverseInBasis_of_orthonormal g b horth
  rw [normSq0S_identity_eq_sum_sq g x 4 b hi, normSq0S_identity_eq_sum_sq g x 2 b hi, hscalar]
  simp_rw [h4, h2]
  rw [sum_four_coordinates (fun i j k l => (R i j k l) ^ 2), sum_fin_two_fun]
  exact four_curvature_norm_identity_of_nullity R C
    (fun i j k l => hR.anti_first (b i) (b j) (b k) (b l))
    (fun i j k l => hR.anti_last (b i) (b j) (b k) (b l))
    (fun i j k l => hR.pair_swap (b i) (b j) (b k) (b l)) h₀ htrace

/-- The norm identity needs only a nonzero null vector, in any normalization. -/
theorem normSq_Rm_add_scalar_sq_of_nonzero_nullity
    (g : SmoothRiemannianMetric I M) (hd : Module.finrank ℝ E = 4) (x : M)
    (v : TangentSpace I x) (hv : v ≠ 0)
    (hn : ∀ a b : TangentSpace I x, riemannOp (LeviCivita g) x a b v = 0) :
    normSq0S g x 4 (metricRm04At g x) + (metricScalarAt g x) ^ 2 =
      4 * normSq0S g x 2 (metricRicciAt g x) := by
  have hpos := g.pos x v hv
  let c := (Real.sqrt (g.inner x v v))⁻¹
  apply normSq_Rm_add_scalar_sq_of_unit_nullity g hd x (c • v)
  · simp only [map_smul, smul_apply, smul_eq_mul, c]
    rw [← mul_assoc, ← sq, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  · intro a b
    rw [map_smul, hn, smul_zero]

/-- Ricci-flatness and a nonzero null vector imply flatness in dimension four. -/
theorem metricRm04At_eq_zero_of_ricciFlat_nonzero_nullity
    (g : SmoothRiemannianMetric I M) (hd : Module.finrank ℝ E = 4) (x : M)
    (v : TangentSpace I x) (hv : v ≠ 0)
    (hn : ∀ a b : TangentSpace I x, riemannOp (LeviCivita g) x a b v = 0)
    (hr : ∀ a b : TangentSpace I x, ricciTensor g x a b = 0) :
    metricRm04At g x = 0 := by
  have hi := normSq_Rm_add_scalar_sq_of_nonzero_nullity g hd x v hv hn
  have hT : metricRicciAt g x = 0 := by
    ext s
    have hs : s = vec2 (I := I) (s 0) (s 1) := by
      funext i
      fin_cases i <;> rfl
    calc metricRicciAt g x s = metricRicciAt g x (vec2 (s 0) (s 1)) := congrArg _ hs
         _ = 0 := (metricRicciAt_apply_eq_ricciTensor g x _ _).trans (hr _ _)
  rw [hT, (normSq0S_eq_zero_iff g x 2 0).mpr rfl, mul_zero] at hi
  apply (normSq0S_eq_zero_iff g x 4 _).mp
  linarith only [hi, sq_nonneg (metricScalarAt g x), normSq0S_nonneg g x 4 (metricRm04At g x)]

/-- At a Ricci-flat point in dimension four, a unit vector annihilated by
all curvature endomorphisms forces the entire curvature tensor to vanish. -/
theorem metricRm04At_eq_zero_of_ricciFlat_unit_nullity
    (g : SmoothRiemannianMetric I M) (hd : Module.finrank ℝ E = 4) (x : M)
    (v : TangentSpace I x) (hv : g.inner x v v = 1)
    (hn : ∀ a b : TangentSpace I x, riemannOp (LeviCivita g) x a b v = 0)
    (hr : ∀ a b : TangentSpace I x, ricciTensor g x a b = 0) :
    metricRm04At g x = 0 := by
  apply metricRm04At_eq_zero_of_ricciFlat_nonzero_nullity g hd x v _ hn hr
  intro h
  simp [h] at hv

/-- The commutator of covariant derivatives annihilates the gradient of
an affine function. The metric and the affine function may be local. -/
theorem riemannOp_grad_eq_zero_of_hess_eq_zero
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hh : ∀ x, hessFun g f x = 0) (x : M) (v w : TangentSpace I x) :
    riemannOp (LeviCivita g) x v w (gradFun g f x) = 0 := by
  have hp (z : M) (a : TangentSpace I z) : (LeviCivita g) (gradFun g f) z a = 0 :=
    DifferentialGeometry.Geometry.Topology.cov_gradient_eq_zero_of_hessian_eq_zero g hf hh z a
  have hc (U : (z : M) → TangentSpace I z) : covApply (LeviCivita g) U (gradFun g f) = 0 :=
    funext (fun z => hp z (U z))
  have h := riemannOp_apply_smooth (cov := LeviCivita g) (x := x)
    (smoothExtensionTangent_contMDiff (I := I) x v)
    (smoothExtensionTangent_contMDiff (I := I) x w) (gradFun_contMDiff_total_section g hf)
  rw [smoothExtensionTangent_eq, smoothExtensionTangent_eq] at h
  rw [h, riemannSec_def, hc, hc]
  change ((LeviCivita g) 0 x _) - ((LeviCivita g) 0 x _) - ((LeviCivita g) _ x _) = 0
  rw [(LeviCivita g).zero, hp]
  simp

/-- In dimension four a smooth affine height of positive gradient norm at a
Ricci-flat point forces full curvature to vanish there. -/
theorem metricRm04At_eq_zero_of_ricciFlat_affine_height
    (g : SmoothRiemannianMetric I M) (hd : Module.finrank ℝ E = 4) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hh : ∀ x, hessFun g f x = 0)
    (x : M) (hn : 0 < normGradSqFun g f x) (hr : ∀ a b, ricciTensor g x a b = 0) :
    metricRm04At g x = 0 := by
  have hv : gradFun g f x ≠ 0 := by
    intro hv
    change 0 < g.inner x (gradFun g f x) (gradFun g f x) at hn
    rw [hv, map_zero] at hn
    exact (lt_irrefl 0) hn
  exact metricRm04At_eq_zero_of_ricciFlat_nonzero_nullity g hd x _ hv
    (riemannOp_grad_eq_zero_of_hess_eq_zero g hf hh x) hr

end RicciFlow.Geometry.Curvature

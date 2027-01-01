/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Comparison.Block
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross

/-! # Four-dimensional orthonormal frames for the intrinsic Ricci tensor

In these statements the basis is orthonormal with respect to the given Riemannian metric.
The norm is the metric contraction of the actual Ricci tensor. -/

set_option autoImplicit false
noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators

namespace BryantComparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Orthonormality with respect to the metric on the tangent fiber. -/
def IsMetricOrthonormal (g : SmoothRiemannianMetric I M) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I x)) : Prop :=
  ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0

/-- An orthonormal frame, indexed by the four geometric directions. -/
theorem exists_frame (g : SmoothRiemannianMetric I M) (x : M) (hdim : Module.finrank ℝ E = 4) :
    ∃ b, IsMetricOrthonormal g x b := by
  have h := exists_orthonormal_basis g x
  rwa [show Module.finrank ℝ (TangentSpace I x) = 4 from hdim] at h

/-- Extend a prescribed unit normal to an orthonormal frame indexed from the normal.
The construction uses singleton extension of an orthonormal family, as in the pinned
library's dimension-three `CurvatureNullityRank` argument. -/
theorem exists_frame_with_normal (g : SmoothRiemannianMetric I M) (x : M)
    (hdim : Module.finrank ℝ E = 4) (e : TangentSpace I x) (he : g.inner x e e = 1) :
    ∃ b, IsMetricOrthonormal g x b ∧ b 0 = e := by
  let D := (tangentMetricData (I := I) g x).metric
  let _ : InnerProductSpace.Core ℝ (TangentSpace I x) := D.toCore
  let _ : NormedAddCommGroup (TangentSpace I x) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ (TangentSpace I x) _ _ _ D.toCore
  let _ : InnerProductSpace ℝ (TangentSpace I x) :=
    @InnerProductSpace.ofCore ℝ (TangentSpace I x) _ _ _ D.toCore.toCore
  have he' : inner ℝ e e = 1 := by
    rw [D.toCore_inner]
    exact he
  have ho : Orthonormal ℝ (({0} : Set (Fin 4)).domRestrict (fun _ => e)) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i = j := Subtype.ext (i.property.trans j.property.symm)
    subst j
    simpa only [Set.domRestrict_apply, ite_true] using he'
  obtain ⟨b, hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq
    (show Module.finrank ℝ (TangentSpace I x) = Fintype.card (Fin 4) from hdim)
  refine ⟨b.toBasis, ?_, hb 0 rfl⟩
  intro i j
  change D.inner (b i) (b j) = _
  rw [← D.toCore_inner, b.inner_eq_ite]

variable [T2Space M] [I.Boundaryless]

/-- Components of the Ricci tensor in a tangent-space basis. -/
def ricciMatrix (g : SmoothRiemannianMetric I M) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I x)) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => ricciTensor g x (b i) (b j)

theorem ricciMatrix_symm (g : SmoothRiemannianMetric I M) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I x)) : (ricciMatrix g x b).IsSymm := by
  ext i j
  exact ricciTensor_symm g x (b j) (b i)

theorem ricciMatrix_trace (g : SmoothRiemannianMetric I M) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I x)) (hb : IsMetricOrthonormal g x b) :
    (ricciMatrix g x b).trace = metricScalarAt g x := by
  exact (metricScalarAt_eq_orthonormal_trace g x b hb).symm

/-- Contraction of both Ricci slots with the inverse metric in an orthonormal basis. -/
theorem ricciMatrix_norm (g : SmoothRiemannianMetric I M) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I x)) (hb : IsMetricOrthonormal g x b) :
    (∑ i, ∑ j, (ricciMatrix g x b i j) ^ 2) = normSq0S g x 2 (metricRicciAt g x) := by
  rw [normSq0S_identity_eq_sum_sq g x 2 b (metricInverseInBasis_of_orthonormal g b hb),
    sum_fin_succ_fun 1]
  apply Finset.sum_congr rfl
  intro i _
  rw [sum_fin_one_fun]
  apply Finset.sum_congr rfl
  intro j _
  have hslots : (fun a : Fin 2 => b (Fin.cons (α := fun _ => Fin 4) i (fun _ : Fin 1 => j) a)) =
      vec2 (b i) (b j) := by
    funext a
    fin_cases a <;> rfl
  rw [component0S_apply, hslots, metricRicciAt_apply_eq_ricciTensor]
  rfl

/-- Equality in the four-dimensional pointwise Ricci norm–trace inequality. -/
theorem ricci_eq_metric_of_normSq_le (g : SmoothRiemannianMetric I M) (x : M)
    (hdim : Module.finrank ℝ E = 4)
    (h : normSq0S g x 2 (metricRicciAt g x) ≤ (metricScalarAt g x) ^ 2 / 4)
    (v w : TangentSpace I x) :
    ricciTensor g x v w = (metricScalarAt g x / 4) * g.inner x v w := by
  obtain ⟨b, hb⟩ := exists_frame g x hdim
  rw [← ricciMatrix_norm g x b hb, ← ricciMatrix_trace g x b hb] at h
  have he (i j : Fin 4) : ricciTensor g x (b i) (b j) =
      (metricScalarAt g x / 4) * g.inner x (b i) (b j) := by
    have hentry := eq_scalar_of_norm_le (ricciMatrix g x b) h i j
    rw [ricciMatrix_trace g x b hb] at hentry
    rw [hb i j]
    split_ifs at hentry ⊢ <;> simpa [ricciMatrix] using hentry
  conv_lhs => rw [← b.sum_repr v, ← b.sum_repr w]
  conv_rhs => rw [← b.sum_repr v, ← b.sum_repr w]
  simp only [map_sum, sum_apply, map_smul, smul_apply,
    smul_eq_mul, he, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end BryantComparison

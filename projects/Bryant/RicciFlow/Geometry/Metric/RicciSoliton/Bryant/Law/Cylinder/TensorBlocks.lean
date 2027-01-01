/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/

import DifferentialGeometry.Geometry.Metric.Cylinder
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Scaling
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison
import DifferentialGeometry.Geometry.Curvature.Riemann.Tensor

/-! # Norms of the tensor components on the shrinking product cylinder

The tangential part has two covariant link slots and the mixed part has
one. Computing the Hilbert–Schmidt norm in the orthogonal product frame
gives the exact scaling, including the two equal off-diagonal contributions.
See Brendle, Lemma 4.1, and Law, Proposition 3.4.
-/

noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates
namespace BryantLaw

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [T2Space M] in
private theorem normSq_two_in_frame {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) {x : M} (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) (K : Tensor0SSpace 2 I x) :
    normSq0S g x 2 K = ∑ i, ∑ j, K (vec2 (I := I) (b i) (b j)) ^ 2 := by
  rw [normSq0S_two_eq_coord g x b _ (metricInverseInBasis_of_orthonormal g b hb)]
  simp only [identityInvMetric, diagonalInvMetric, ite_mul, mul_ite, one_mul, mul_one,
    zero_mul, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, pow_two]
  rfl

omit [T2Space M] [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Product of a link frame with the positively oriented unit axial vector. -/
def cylinderFrame {ι : Type*} {x : M} (b : Module.Basis ι ℝ (TangentSpace I x)) (z : ℝ) :
    Module.Basis (ι ⊕ Unit) ℝ (TangentSpace (I.prod 𝓘(ℝ)) (x, z)) :=
  b.prod (Module.Basis.singleton Unit ℝ)

omit [T2Space M] [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem cylinderFrame_inl {ι : Type*} {x : M} (b : Module.Basis ι ℝ (TangentSpace I x))
    (z : ℝ) (i : ι) : cylinderFrame b z (.inl i) = (b i, 0) :=
  Prod.ext (b.prod_apply_inl_fst _ i) (b.prod_apply_inl_snd _ i)

omit [T2Space M] [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem cylinderFrame_inr {ι : Type*} {x : M} (b : Module.Basis ι ℝ (TangentSpace I x))
    (z : ℝ) (j : Unit) : cylinderFrame b z (.inr j) = (0, 1) :=
  Prod.ext (b.prod_apply_inr_fst _ j)
    ((b.prod_apply_inr_snd _ j).trans (Module.Basis.singleton_apply Unit ℝ j))

theorem orthonormal_cylinderFrame {ι : Type*} [DecidableEq ι] (g' : SmoothRiemannianMetric I M)
    {x : M} (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g'.inner x (b i) (b j) = if i = j then 1 else 0) (z : ℝ)
    (i j : ι ⊕ Unit) : (cylinderMetric g').inner (x, z) (cylinderFrame b z i)
      (cylinderFrame b z j) = if i = j then 1 else 0 := by
  rw [cylinderMetric_inner g' (x, z) (cylinderFrame b z i) (cylinderFrame b z j)]
  cases i <;> cases j
  · simp only [cylinderFrame_inl, hb, mul_zero, add_zero, Sum.inl.injEq]
  · simp only [cylinderFrame_inl, cylinderFrame_inr, mul_one, add_zero, reduceCtorEq, ↓reduceIte]
    exact (g'.inner x _).map_zero
  · simp only [cylinderFrame_inr, cylinderFrame_inl, mul_zero, add_zero, reduceCtorEq, ↓reduceIte]
    exact congrArg (fun F : TangentSpace I x →L[ℝ] ℝ => F _) ((g'.inner x).map_zero)
  · simp only [cylinderFrame_inr, mul_one, ↓reduceIte, add_eq_right]
    exact (g'.inner x _).map_zero

/-- Exact norm of a symmetric two-tensor from its horizontal, mixed and axial blocks
for `a g + dz²`. The component tensors on the right are measured in the fixed metric. -/
theorem normSq_cylinder_blocks (g : SmoothRiemannianMetric I M) {a : ℝ} (ha : 0 < a)
    (x : M) (z : ℝ) (T : Tensor0SSpace 2 (I.prod 𝓘(ℝ)) (x, z))
    (K : Tensor0SSpace 2 I x) (σ : Tensor0SSpace 1 I x) (χ : ℝ)
    (hhor : ∀ v w : TangentSpace I x, T (vec2 (I := I.prod 𝓘(ℝ)) (v, 0) (w, 0)) =
      K (vec2 (I := I) v w))
    (hmix : ∀ v : TangentSpace I x,
      T (vec2 (I := I.prod 𝓘(ℝ)) (v, 0) (0, 1)) = σ (fun _ => v) ∧
      T (vec2 (I := I.prod 𝓘(ℝ)) (0, 1) (v, 0)) = σ (fun _ => v))
    (hax : T (vec2 (I := I.prod 𝓘(ℝ)) (0, 1) (0, 1)) = χ) :
    normSq0S (cylinderMetric (scaleMetric a ha g)) (x, z) 2 T =
      (a⁻¹) ^ 2 * normSq0S g x 2 K + 2 * a⁻¹ * normSq0S g x 1 σ + χ ^ 2 := by
  classical
  let g' := scaleMetric a ha g
  obtain ⟨b, hb⟩ := Tensor0SBundle.exists_orthonormal_basis g' x
  let ι := Fin (Module.finrank ℝ (TangentSpace I x))
  let B := cylinderFrame b z
  have hl := cylinderFrame_inl b z
  have hr := cylinderFrame_inr b z
  have hB := orthonormal_cylinderFrame g' b hb z
  have hs : normSq0S g' x 1 σ = ∑ i, σ (fun _ => b i) ^ 2 := by
    rw [normSq0S_identity_eq_sum_sq g' x 1 b (metricInverseInBasis_of_orthonormal g' b hb),
      sum_fin_one_fun]
    rfl
  have hval := normSq_two_in_frame (cylinderMetric g') B hB T
  rw [Fintype.sum_sum_type] at hval
  have h₁ (i j : ι) : T (vec2 (I := I.prod 𝓘(ℝ)) (B (.inl i)) (B (.inl j))) =
      K (vec2 (I := I) (b i) (b j)) := by rw [hl, hl]; exact hhor (b i) (b j)
  have h₂ (i : ι) (j : Unit) : T (vec2 (I := I.prod 𝓘(ℝ)) (B (.inl i)) (B (.inr j))) =
      σ (fun _ => b i) := by rw [hl, hr]; exact (hmix (b i)).1
  have h₃ (i : Unit) (j : ι) : T (vec2 (I := I.prod 𝓘(ℝ)) (B (.inr i)) (B (.inl j))) =
      σ (fun _ => b j) := by rw [hr, hl]; exact (hmix (b j)).2
  have h₄ (i j : Unit) : T (vec2 (I := I.prod 𝓘(ℝ)) (B (.inr i)) (B (.inr j))) = χ := by
    cases i
    cases j
    rw [show B (.inr ()) = (0, 1) from hr ()]
    exact hax
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, h₁, h₂, h₃, h₄, Finset.sum_add_distrib]
    at hval
  change normSq0S (cylinderMetric g') (x, z) 2 T = _
  rw [hval, ← normSq_two_in_frame g' b hb, ← hs]
  simp only [g', normSq0S_scale, pow_one]
  ring

end BryantLaw

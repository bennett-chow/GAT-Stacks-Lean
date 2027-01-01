/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameDerivative
import DifferentialGeometry.Geometry.Connection.DivergenceCovariantTrace
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.Expansion
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame

/-!
# Torsion and divergence of a parallel orthonormal frame

The input is an actual finite family of smooth tangent sections, a frame on the
whole manifold, and pointwise orthonormality for the supplied smooth metric.
A connection making those sections parallel supplies the actual torsion tensor.
The torsion/bracket identity and the Koszul formula identify frame divergence
with the torsion trace, without differentiating torsion. No assumption of
trivial holonomy on another manifold is made: these lemmas apply on the cover
where the global frame is actually available.
-/

noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Hodge.Frame
open Integral.Measure Integral.DivergenceTheorem Geometry.Connection Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [Fintype ι] [DecidableEq ι] in
/-- A parallel frame has Lie brackets equal to minus the actual connection torsion. -/
theorem bracket_eq_neg_torsion_of_parallel
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hD : ∀ i x, D (X i) x = 0) (i j : ι) (x : M) :
    VectorField.mlieBracket I (X i) (X j) x = -D.torsion x (X i x) (X j x) := by
  rw [D.torsion_apply ((X i).contMDiff.mdifferentiable (by simp) x)
    ((X j).contMDiff.mdifferentiable (by simp) x), hD, hD]
  simp

omit [Fintype ι] in
/-- The diagonal Levi-Civita coefficient of an orthonormal frame, by Koszul. -/
theorem leviCivita_diagonal_eq_neg_bracket (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (i j : ι) (x : M) :
    g.inner x (leviCivitaConnectionOfMetric g (X i) x (X j x)) (X j x) =
      -g.inner x (VectorField.mlieBracket I (X i) (X j) x) (X j x) := by
  classical
  have hc (a b : ι) : (fun y => g.inner y (X a y) (X b y)) =
      fun _ : M => if a = b then 1 else 0 := funext fun y => horth y a b
  rw [leviCivitaConnectionOfMetric_inner_eq_koszulScalar g (X j) (X i) (X j) x
    ((X j).contMDiff.mdifferentiable (by simp) x)
    ((X i).contMDiff.mdifferentiable (by simp) x)
    ((X j).contMDiff.mdifferentiable (by simp) x)]
  simp only [koszulScalar, hc, directionalDerivAlong, mvfderiv_const,
    zero_apply, VectorField.mlieBracket_self, Pi.zero_apply,
    map_zero, zero_sub, sub_zero, add_zero]
  rw [VectorField.mlieBracket_swap_apply (V := (X j : ∀ x, TangentSpace I x)), map_neg]
  rw [g.symm x (X j x)]
  ring

variable [T2Space M] [I.Boundaryless]

/-- Actual Riemannian divergence in a global smooth orthonormal frame. -/
theorem divergence_eq_neg_sum_bracket
    (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (i : ι) (x : M) :
    divergence g (X i) x =
      -∑ j, g.inner x (VectorField.mlieBracket I (X i) (X j) x) (X j x) := by
  classical
  change divergenceG g (X i) x = _
  rw [divergence_g_eq_leviCivita_divergence_of_isInteriorPoint g (X i)
    (by simp [I.interior_eq_univ])]
  let b := hframe.toBasisAt (x := x) (Set.mem_univ x)
  have hb (j : ι) : b j = X j x := IsLocalFrameOn.toBasisAt_coe ..
  have hbo : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0 := by
    simpa only [hb] using horth x
  rw [Geometry.Operator.divergence]
  rw [linearMap_trace_eq_sum_inv_inner_apply g x b identityInvMetric
    (metricInverseInBasis_identity_of_orthonormal g b hbo)]
  simp only [identityInvMetric, diagonalInvMetric, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, hb]
  change (∑ j, g.inner x (leviCivitaConnectionOfMetric g (X i) x (X j x)) (X j x)) = _
  simp only [leviCivita_diagonal_eq_neg_bracket g X horth, Finset.sum_neg_distrib]


/-- Divergence of a parallel orthonormal frame is the contracted torsion. -/
theorem divergence_eq_sum_torsion_of_parallel
    (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0) (i : ι) (x : M) :
    divergence g (X i) x =
      ∑ j, g.inner x (D.torsion x (X i x) (X j x)) (X j x) := by
  rw [divergence_eq_neg_sum_bracket g X hframe horth]
  simp only [bracket_eq_neg_torsion_of_parallel D X hD, map_neg,
    neg_apply, Finset.sum_neg_distrib, neg_neg]

omit [T2Space M] [I.Boundaryless] [FiniteDimensional ℝ E] in
/-- Reconstruct a tangent vector from its metric coefficients in the actual frame. -/
theorem sum_inner_smul_eq
    (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (x : M) (v : TangentSpace I x) :
    ∑ i, g.inner x v (X i x) • X i x = v := by
  let b := hframe.toBasisAt (x := x) (Set.mem_univ x)
  have hb (j : ι) : b j = X j x := IsLocalFrameOn.toBasisAt_coe ..
  have hbo : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0 := by
    simpa only [hb] using horth x
  have hc (i : ι) : b.repr v i = g.inner x v (X i x) := by
    rw [basis_repr_eq_sum_inv_inner g x b identityInvMetric
      (metricInverseInBasis_identity_of_orthonormal g b hbo)]
    simp only [identityInvMetric, diagonalInvMetric, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, hb]
  simpa only [hc, hb] using b.sum_repr v

omit [T2Space M] [I.Boundaryless] in
/-- The bracket action is a first-order operator with the actual torsion coefficients. -/
theorem bracket_action_eq_neg_sum_torsion_of_parallel
    (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0) (f : C^∞⟮I, M; ℝ⟯) (i j : ι) (x : M) :
    mvfderiv I f x (VectorField.mlieBracket I (X i) (X j) x) =
      -∑ k, g.inner x (D.torsion x (X i x) (X j x)) (X k x) *
        directionalDerivative (X k) f x := by
  rw [bracket_eq_neg_torsion_of_parallel D X hD, map_neg]
  congr 1
  conv_lhs =>
    rw [← sum_inner_smul_eq g X hframe horth x (D.torsion x (X i x) (X j x))]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]
  rfl

end DifferentialGeometry.Geometry.Hodge.Frame

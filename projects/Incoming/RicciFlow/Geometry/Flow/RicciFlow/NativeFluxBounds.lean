/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeWeightedFlux

/-! # Physical tensor bounds for the normalized adjoint flux -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "II" => 𝓘(ℝ, E)
local notation "Sc" => C^∞⟮II, M; ℝ⟯

open DifferentialGeometry.Geometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.DivergenceTheorem
local notation "Met" => SmoothRiemannianMetric II M
local notation "Vec" => Cₛ^∞⟮II; E, (fun p : M => TangentSpace II p)⟯
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- Signed trace, acceleration and the action of a two-tensor on a unit
field, with the actual Hilbert-Schmidt and real tensor norms. -/
def nativeFluxBoundsContract (g : Met) : Prop :=
  ∀ (X : Vec) (x : M), g.inner x (X x) (X x) ≤ 1 →
    let U := LeviCivita g X x (X x)
    |nativeSignedTrace g X x| ≤ ambientGradientSquare g X x ∧
    g.inner x U U ≤ ambientGradientSquare g X x ∧
    ∀ B : BilinearField (E := E) (M := M), |B x (X x) (X x)| ≤ Real.sqrt (tensorSq g B x)

open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.TensorMetric
open private ortho_repr ortho_trace frame_orthonormal from
  RicciFlow.Geometry.Operator.KahlerDirichletHessian

omit [T2Space M] [SigmaCompactSpace M] in
private lemma matrix_trace_bound {n : ℕ} (a : Fin n → Fin n → ℝ) :
    |∑ i, ∑ j, a i j * a j i| ≤ ∑ i, ∑ j, a i j ^ 2 := by
  calc
    _ ≤ ∑ i, ∑ j, |a i j * a j i| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
        Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i, ∑ j, (a i j ^ 2 + a j i ^ 2) / 2 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      exact abs_le.mpr ⟨by linarith only [sq_nonneg (a i j + a j i)],
        by linarith only [sq_nonneg (a i j - a j i)]⟩
    _ = _ := by
      simp only [← Finset.sum_div, Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun i j => a j i ^ 2)]
      ring

omit [T2Space M] [SigmaCompactSpace M] in
private lemma frame_eval (g : Met) (x : M) (v : TangentSpace II x)
    (l : TangentSpace II x →ₗ[ℝ] ℝ) :
    l v = ∑ i, g.inner x (smoothOrthoFrameBasis g x i) v * l (smoothOrthoFrameBasis g x i) := by
  let e := smoothOrthoFrameBasis g x
  conv_lhs => rw [← e.sum_repr v]
  simp only [map_sum, map_smul, smul_eq_mul, ortho_repr g x e (frame_orthonormal g x)]
  rfl

omit [T2Space M] [SigmaCompactSpace M] in
private lemma frame_mass (g : Met) (x : M) (v : TangentSpace II x) :
    g.inner x v v = ∑ i, g.inner x (smoothOrthoFrameBasis g x i) v ^ 2 := by
  have h := frame_eval g x v (g.inner x v)
  simpa only [ContinuousLinearMap.coe_coe, g.symm x v, sq] using h

omit [T2Space M] [SigmaCompactSpace M] in
private lemma physical_entries (g : Met) (x : M)
    (A : TangentSpace II x →ₗ[ℝ] TangentSpace II x) :
    let e := smoothOrthoFrameBasis g x
    let D := (tangentMetricData g x).metric
    (MetricFiberData.hom D D).inner A A = ∑ i, ∑ j, g.inner x (e j) (A (e i)) ^ 2 := by
  intro e D
  rw [MetricFiberData.hom_inner, ortho_trace g x e (frame_orthonormal g x)]
  apply Finset.sum_congr rfl
  intro i _
  rw [← frame_mass g x (A (e i)), g.symm x (e i)]
  exact MetricFiberData.adjoint_inner D D A (A (e i)) (e i)

omit [T2Space M] [SigmaCompactSpace M] in
private lemma eval_unit (g : Met) (x : M) (v : TangentSpace II x)
    (hv : g.inner x v v ≤ 1) (l : TangentSpace II x →ₗ[ℝ] ℝ) :
    l v ^ 2 ≤ ∑ i, l (smoothOrthoFrameBasis g x i) ^ 2 := by
  rw [frame_eval g x v l]
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  rw [← frame_mass g x v]
  exact mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) hv

omit [T2Space M] [SigmaCompactSpace M] in
private lemma signed_trace_le (g : Met) (X : Vec) (x : M) :
    |nativeSignedTrace g X x| ≤ ambientGradientSquare g X x := by
  let e := smoothOrthoFrameBasis g x
  let A := (LeviCivita g X x).toLinearMap
  let a := fun i j => g.inner x (e j) (A (e i))
  have ht : nativeSignedTrace g X x = ∑ i, ∑ j, a i j * a j i := by
    apply Finset.sum_congr rfl
    intro i _
    rw [g.symm]
    exact frame_eval g x (A (e i)) ((g.inner x (e i)).toLinearMap.comp A)
  rw [ht]
  exact (matrix_trace_bound a).trans_eq (physical_entries g x A).symm

omit [T2Space M] [SigmaCompactSpace M] in
private lemma acceleration_le (g : Met) (X : Vec) (x : M)
    (hv : g.inner x (X x) (X x) ≤ 1) :
    let U := LeviCivita g X x (X x)
    g.inner x U U ≤ ambientGradientSquare g X x := by
  intro U
  let e := smoothOrthoFrameBasis g x
  let A := (LeviCivita g X x).toLinearMap
  rw [frame_mass g x U]
  refine le_trans ?_ (physical_entries g x A).symm.le
  rw [Finset.sum_comm (f := fun i j => g.inner x (e j) (A (e i)) ^ 2)]
  exact Finset.sum_le_sum fun j _ =>
    eval_unit g x (X x) hv ((g.inner x (e j)).toLinearMap.comp A)

omit [T2Space M] [SigmaCompactSpace M] in
/-- Use the same real frame for the Hom energy and the two-tensor action. -/
theorem native_flux_bounds (g : Met) : nativeFluxBoundsContract g := by
  intro X x hv U
  refine ⟨signed_trace_le g X x, acceleration_le g X x hv, ?_⟩
  intro B
  apply Real.abs_le_sqrt
  refine (eval_unit g x (X x) hv ((B x).flip (X x))).trans ?_
  apply Finset.sum_le_sum
  intro i _
  have h := eval_unit g x (X x) hv (B x (smoothOrthoFrameBasis g x i))
  simp only [sq] at h ⊢
  exact h

end DifferentialGeometry.PDE.RicciFlow
end

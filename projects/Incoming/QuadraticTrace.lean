/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SignedLossInputs

/-! # Signed curvature error in the actual smoothing metric -/

noncomputable section

open Bundle Set Filter Manifold ComplexManifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.CurvedMapEnergy
open scoped Manifold ContDiff BigOperators

open MeasureTheory DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Topology ENNReal

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    {B : Type*} [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(ℂ, F) ∞ B]

local notation "I" => 𝓘(ℝ, E)
local notation "J" => 𝓘(ℝ, F)


private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩
local notation "vol" => riemannianVolumeMeasure I G

open ContinuousLinearMap
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

open MixedTrace
open ComplexManifold.PotentialCurrent

/-- Project each orthonormal vector away from v after multiplying it by
the squared length. Sum the nonnegative values, leaving exactly the
trace minus the contribution of v. -/
theorem quadratic_trace (g : SmoothRiemannianMetric I G) : QuadraticTrace g := by
  intro x T pos
  classical
  let b := frame g x
  let q := fun w => g.inner x (T w) w
  have ht : LinearMap.trace ℝ _ T = ∑ i, q (b i) :=
    trace_eq_ortho_sum g x T b (frame_orthonormal g x)
  rw [ht]
  refine ⟨Finset.sum_nonneg fun i _ => pos _, ?_⟩
  intro v
  by_cases hv : v = 0
  · simp [hv]
  let a := g.inner x v v
  have hp : 0 < a := g.pos x v hv
  let c := fun i => g.inner x (b i) v
  have e : v = ∑ i, c i • b i := eq_sum_frame g x v
  have e₁ : (∑ i, c i * g.inner x (T (b i)) v) = q v := by
    change _ = g.inner x (T v) v
    conv_rhs => arg 1; rw [e]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
  have e₂ : (∑ i, c i * g.inner x (T v) (b i)) = q v := by
    change _ = g.inner x (T v) v
    conv_rhs => arg 2; rw [e]
    simp only [map_sum, map_smul, smul_eq_mul]
  have e₃ : (∑ i, c i ^ 2) = a := by
    unfold a
    rw [g_inner_eq_orthonormal_parseval_sum g x v v b (frame_orthonormal g x)]
    apply Finset.sum_congr rfl
    intro i _
    rw [g.symm x v]
    exact pow_two _
  have step (i) : 0 ≤
      a ^ 2 * q (b i) - a * (c i * g.inner x (T (b i)) v) -
      a * (c i * g.inner x (T v) (b i)) + c i ^ 2 * q v := by
    have h := pos (a • b i - c i • v)
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul] at h
    unfold q
    convert h using 1
    ring
  have hs := Finset.sum_nonneg (s := Finset.univ) (fun i _ => step i)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul,
    e₁, e₂, e₃] at hs
  change q v ≤ (∑ i, q (b i)) * a
  apply le_of_mul_le_mul_left _ hp
  nlinarith

end MMPCheck.Projective
end

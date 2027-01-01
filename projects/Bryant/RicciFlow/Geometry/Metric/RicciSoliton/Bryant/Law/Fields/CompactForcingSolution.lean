/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.LinearGraph
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.WeakBarrier

/-! # The global energy solution operator for compact forcing

The ambient manifold itself serves as the test domain. Compact forcing is
square-integrable against the outward exponential density. The zero-boundary
energy completion at infinity selects a unique solution with linear dependence
on the forcing.
-/

noncomputable section
open Bundle Filter Set Manifold MeasureTheory
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace BryantBlueprint

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
  [IsManifold I₄ ∞ M] [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M}
  {f : C^∞⟮I₄, M; ℝ⟯} (F : MeasurableTangentFrame g) (h : PositiveSolitonChart g f)
local notation "ι" => Fin (Module.finrank ℝ (Euc 4))
local notation "μ" => riemannianVolumeMeasure I₄ M g
local notation "D" => dirichletTestFields (Set.univ : Set M)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "J" => Lp (EuclideanSpace ℝ ι) 2 μ × Lp (EuclideanSpace ℝ (ι × ι)) 2 μ

include F h

private theorem compactDataSolvable (Q : D) :
    ∃! Z ∈ F.dirichletGraph f univ, ∀ W : D, inner ℝ Z.2 (F.derivL2 f W) =
      -∫ x, Real.exp (f x) * g.inner x (Q.val x) (W.val x) ∂μ :=
  h.existsUnique_dirichlet_solution_on F Q.val univ
    ⟨Q.val, dirichletTestFields_hasCompactSupport Q, fun _ _ => rfl⟩

/-- Global energy solution for a compactly supported smooth source. -/
def compactDataSolution : D →ₗ[ℝ] J := by
  let S := fun Q : D => Classical.choose (compactDataSolvable F h Q)
  have hS (Q : D) := (compactDataSolvable F h Q).choose_spec
  refine { toFun := S, map_add' := ?_, map_smul' := ?_ }
  · intro Q P
    apply Eq.symm
    apply (hS (Q+P)).2
    refine ⟨(F.dirichletGraphSubmodule f univ).add_mem (hS Q).1.1 (hS P).1.1, fun W => ?_⟩
    change inner ℝ ((S Q).2 + (S P).2) (F.derivL2 f W) = _
    rw [inner_add_left, (hS Q).1.2 W, (hS P).1.2 W, ← neg_add, ← integral_add
      (weighted_pairing_integrable g f _ _ (dirichletTestFields_hasCompactSupport W))
      (weighted_pairing_integrable g f _ _ (dirichletTestFields_hasCompactSupport W))]
    apply congrArg Neg.neg
    apply integral_congr_ae
    refine .of_forall fun x => ?_
    change _ = Real.exp (f x) * g.inner x (Q.val x + P.val x) (W.val x)
    rw [map_add, add_apply, mul_add]
  · intro a Q
    apply Eq.symm
    apply (hS (a • Q)).2
    refine ⟨(F.dirichletGraphSubmodule f univ).smul_mem a (hS Q).1.1, fun W => ?_⟩
    change inner ℝ (a • (S Q).2) (F.derivL2 f W) = _
    rw [real_inner_smul_left, (hS Q).1.2 W, mul_neg, ← integral_const_mul]
    apply congrArg Neg.neg
    apply integral_congr_ae
    refine .of_forall fun x => ?_
    change a * (Real.exp (f x) * g.inner x (Q.val x) (W.val x)) =
      Real.exp (f x) * g.inner x (a • Q.val x) (W.val x)
    rw [map_smul, smul_apply, smul_eq_mul]
    ring

/-- The solution lies in the zero-at-infinity Sobolev graph. -/
theorem compactDataSolution_mem (Q : D) :
    compactDataSolution F h Q ∈ F.dirichletGraph f univ :=
  (compactDataSolvable F h Q).choose_spec.1.1

/-- The compact-forcing solution satisfies the weak equation against every smooth test. -/
theorem compactDataSolution_test (Q W : D) :
    inner ℝ (compactDataSolution F h Q).2 (F.derivL2 f W) =
      -∫ x, Real.exp (f x) * g.inner x (Q.val x) (W.val x) ∂μ :=
  (compactDataSolvable F h Q).choose_spec.1.2 W

/-- The pointwise corrected power bound for the selected global solution. -/
theorem compactDataSolution_decay (Q : D) {e a B : ℝ} (he : 0 < e)
    (ha : 2 * (1 + e) ≤ a) (hB : 0 < B)
    (hQ : ∀ x, Real.sqrt (g.inner x (Q.val x) (Q.val x)) ≤ B * (a + f x) ^ (-e - 1)) :
    ∀ᵐ x ∂μ, ‖(compactDataSolution F h Q).1 x‖ ≤
      Real.exp (f x / 2) * ((4 * B / e) * (a + f x) ^ (-e)) :=
  h.weak_dirichlet_power_bound F Q.val he ha hB hQ (compactDataSolution_mem F h Q)
    (compactDataSolution_test F h Q)

end BryantBlueprint

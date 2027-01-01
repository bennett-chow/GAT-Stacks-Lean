import Continuation.SignatureScalarCurvature.TracePair
/-! Original coordinate and metric-trace producers, retained on native bundles. -/
noncomputable section
open Bundle Set DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology BigOperators
namespace DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x

open DifferentialGeometry.Geometry.Curvature

omit [FiniteDimensional ℝ E] in
private theorem metricInverseInBasis_contract_left
    (g : SmoothRiemannianMetric I M)
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : MetricInverseInBasis (I := I) g x basis gInv)
    (j k : Idx) :
    (∑ i : Idx, gInv i k * g.inner x (basis i) (basis j)) =
      (if j = k then 1 else 0) := by
  calc
    (∑ i : Idx, gInv i k * g.inner x (basis i) (basis j))
        = ∑ i : Idx, g.inner x (basis j) (basis i) * gInv i k := by
          apply Finset.sum_congr rfl
          intro i _
          rw [g.symm x (basis i) (basis j)]
          ring
    _ = (if j = k then 1 else 0) := (hinv j k).2

omit [FiniteDimensional ℝ E] in
private theorem metricInverseInBasis_contract_metric
    (g : SmoothRiemannianMetric I M)
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : MetricInverseInBasis (I := I) g x basis gInv)
    (k l : Idx) :
    (∑ i : Idx, ∑ j : Idx,
      gInv i k * gInv j l * g.inner x (basis i) (basis j)) =
        gInv k l := by
  calc
    (∑ i : Idx, ∑ j : Idx,
      gInv i k * gInv j l * g.inner x (basis i) (basis j))
        = ∑ j : Idx,
            (∑ i : Idx, gInv i k * g.inner x (basis i) (basis j)) *
              gInv j l := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          ring
    _ = ∑ j : Idx, (if j = k then 1 else 0) * gInv j l := by
          apply Finset.sum_congr rfl
          intro j _
          rw [metricInverseInBasis_contract_left (I := I) g basis gInv hinv j k]
    _ = gInv k l := by
          rw [Finset.sum_eq_single k]
          · simp
          · intro b _ hb
            simp [hb]
          · intro hk
            simp at hk

theorem metricTracePair0SAt_eq_sum_basis
    (g : SmoothRiemannianMetric I M)
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : MetricInverseInBasis (I := I) g x basis gInv)
    (B : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x) :
    metricTracePair0SAt (I := I) g B =
      ∑ i : Idx, ∑ j : Idx,
        gInv i j * B (vec2 (I := I) (basis i) (basis j)) := by
  classical
  rw [metricTracePair0SAt]
  rw [inner0S_two_eq_coord (I := I) g x basis gInv hinv
    (metricTensor0S (I := I) g x) B]
  simp only [metricTensor0S_apply]
  calc
    (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
      gInv i k * gInv j l * g.inner x (basis i) (basis j) *
        B (fun a : Fin 2 => if a = 0 then basis k else basis l))
        =
      ∑ i : Idx, ∑ k : Idx, ∑ j : Idx, ∑ l : Idx,
        gInv i k * gInv j l * g.inner x (basis i) (basis j) *
          B (fun a : Fin 2 => if a = 0 then basis k else basis l) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_comm]
    _ =
      ∑ k : Idx, ∑ i : Idx, ∑ j : Idx, ∑ l : Idx,
        gInv i k * gInv j l * g.inner x (basis i) (basis j) *
          B (fun a : Fin 2 => if a = 0 then basis k else basis l) := by
          rw [Finset.sum_comm]
    _ =
      ∑ k : Idx, ∑ i : Idx, ∑ l : Idx, ∑ j : Idx,
        gInv i k * gInv j l * g.inner x (basis i) (basis j) *
          B (fun a : Fin 2 => if a = 0 then basis k else basis l) := by
          apply Finset.sum_congr rfl
          intro k _
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_comm]
    _ =
      ∑ k : Idx, ∑ l : Idx, ∑ i : Idx, ∑ j : Idx,
        gInv i k * gInv j l * g.inner x (basis i) (basis j) *
          B (fun a : Fin 2 => if a = 0 then basis k else basis l) := by
          apply Finset.sum_congr rfl
          intro k _
          rw [Finset.sum_comm]
    _ =
      ∑ k : Idx, ∑ l : Idx,
        (∑ i : Idx, ∑ j : Idx,
          gInv i k * gInv j l * g.inner x (basis i) (basis j)) *
          B (fun a : Fin 2 => if a = 0 then basis k else basis l) := by
          apply Finset.sum_congr rfl
          intro k _
          apply Finset.sum_congr rfl
          intro l _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_mul]
    _ = ∑ k : Idx, ∑ l : Idx,
        gInv k l * B (fun a : Fin 2 => if a = 0 then basis k else basis l) := by
          apply Finset.sum_congr rfl
          intro k _
          apply Finset.sum_congr rfl
          intro l _
          rw [metricInverseInBasis_contract_metric (I := I) g basis gInv hinv k l]
    _ = ∑ k : Idx, ∑ l : Idx,
        gInv k l * B (vec2 (I := I) (basis k) (basis l)) := by
          apply Finset.sum_congr rfl
          intro k _
          apply Finset.sum_congr rfl
          intro l _
          congr 1

end DifferentialGeometry.Geometry.Operator

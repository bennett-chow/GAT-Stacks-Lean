/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.Hessian.Exponential
import DifferentialGeometry.Geometry.Operator.Laplacian.LocalTrace

/-!
# The actual Laplacian from canonical exponential rays

A finite orthonormal frame of full cardinality is converted to a basis internally.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Manifold Set
open scoped Topology ContDiff
open DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
namespace DifferentialGeometry.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- The actual Laplacian is the trace of second derivatives along canonical exponential rays. -/
theorem laplacian_eq_sum_secondDeriv_expMap
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) {p : M} (hp : p ∈ U)
    {n : ℕ} (P : Fin n → TangentSpace I p) (hcard : n = Module.finrank ℝ E)
    (hP : ∀ i j, g.inner p (P i) (P j) = if i = j then 1 else 0) :
    laplacian
      (DifferentialGeometry.Geometry.Connection.LeviCivita g) g f p =
      ∑ i, deriv (deriv (fun s : ℝ => f (expMap g p (s • P i)))) 0 := by
  classical
  have hlin : LinearIndependent ℝ P := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    have hh := congrArg ((g.inner p) (P i)) hc
    simpa [map_sum, hP] using hh
  have hcard' : Fintype.card (Fin n) = Module.finrank ℝ (TangentSpace I p) := by
    rw [Fintype.card_fin]
    change n = Module.finrank ℝ E
    exact hcard
  let B := basisOfLinearIndependentOfCardEqFinrank' P hlin hcard'
  have hBP : ∀ i, B i = P i :=
    fun i => congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' P hlin hcard') i
  have hB : ∀ i j, g.inner p (B i) (B j) = if i = j then 1 else 0 := by
    simpa only [hBP] using! hP
  rw [laplacian_eq_sum_hessFun_of_contMDiffOn
    g hU hf hp B hB]
  apply Finset.sum_congr rfl
  intro i _
  rw [hBP]
  exact hessFun_eq_secondDeriv_expMap g hg hU hf hp (P i)

end DifferentialGeometry.Geometry.Operator

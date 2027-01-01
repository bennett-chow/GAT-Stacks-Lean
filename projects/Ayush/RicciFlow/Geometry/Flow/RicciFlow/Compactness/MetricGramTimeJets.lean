/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.UniformTimeJetConvergence
import DifferentialGeometry.Analysis.Calculus.IteratedDerivative.WithinTower

/-! # Actual scalar Gram time jets from the intrinsic metric time jets -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Flow.Compactness
open DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Analysis
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- Evaluation of the actual metric tensor on fixed tangent vectors commutes
with every time derivative within the same closed time window. -/
theorem iteratedDerivWithin_metricTensorField_apply
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hcarrier : D.carrier = Icc a b) (hreg : Ioo a b ⊆ D.regular)
    (q : ℕ) {t : ℝ} (ht : t ∈ Icc c b) (x : M) (v : Fin 2 → TangentSpace I x) :
    iteratedDerivWithin q (fun s => metricTensorField (S.base.metric s) x v) (Icc c b) t =
      (iteratedDerivWithin q (fun s => metricTensorField (S.base.metric s) x) (Icc c b) t) v := by
  let L : Tensor0SSpace 2 I x →ₗ[ℝ] ℝ :=
    { toFun := fun A => A v
      map_add' := fun A B => Tensor0SSpace.add_apply 2 x A B v
      map_smul' := fun r A => Tensor0SSpace.smul_apply 2 x r A v }
  let C : Tensor0SSpace 2 I x →L[ℝ] ℝ := L.toContinuousLinearMap
  obtain ⟨B, hB₀, hB⟩ := exists_ordinary_metric_time_jets_on_closed_interval
    S hS hac hcb hcarrier hreg
  have heq := iteratedDerivWithin_eq_of_hasDerivWithinAt (uniqueDiffOn_Icc hcb)
    (fun s => metricTensorField (S.base.metric s) x v) (fun r s => C (B r s x))
    (fun r s hs => C.hasFDerivAt.comp_hasDerivWithinAt s (hB r s hs x).2)
    (fun s _ => by dsimp only; rw [hB₀]; rfl) q ht
  dsimp only at heq
  rw [(hB q t ht x).1] at heq
  exact heq

/-- The scalar Gram time derivative is exactly the corresponding component of
the intrinsic metric time derivative, using the unchanged chart basis. -/
theorem iteratedDerivWithin_chartGram_eq_metric_component
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hcarrier : D.carrier = Icc a b) (hreg : Ioo a b ⊆ D.regular)
    (p : M) (i j : Fin (Module.finrank ℝ E)) (q : ℕ)
    {t : ℝ} (ht : t ∈ Icc c b) (y : E) :
    iteratedDerivWithin q (fun s => chartGramOnE (S.base.metric s) p i j y) (Icc c b) t =
      (iteratedDerivWithin q
        (fun s => metricTensorField (S.base.metric s) ((extChartAt I p).symm y)) (Icc c b) t)
        (fun l => chartBasisVecFiber (I := I) p (![i, j] l) ((extChartAt I p).symm y)) := by
  exact iteratedDerivWithin_metricTensorField_apply S hS hac hcb hcarrier hreg q ht
    ((extChartAt I p).symm y)
    (fun l => chartBasisVecFiber (I := I) p (![i, j] l) ((extChartAt I p).symm y))

end RicciFlow.Geometry.Flow.Compactness

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.OrthonormalFrame.FiniteReductionTorsionFree
import RicciFlow.Geometry.Metric.OrthonormalFrame.FiniteReductionLieCoframe
import RicciFlow.Geometry.Connection.TorsionFreeLieCoframe
import RicciFlow.Geometry.Metric.CompactDiameter

/-! # The same finite torsion-free cover supplies the normalized Lie coframe

Compactness gives a strictly positive diameter bound even for a one-point
cover. Constant normalization preserves the original connection and deck rows.
The exact closed metric coframe then enters the common quantitative contract.
-/

noncomputable section
open Bundle Set MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace FiberBundle.SmoothCoframeAtlas
open DifferentialGeometry DifferentialGeometry.Topology.Manifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M]
section MetricFiberInstances
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  {ι : Type*} (A : SmoothCoframeAtlas I E (TangentSpace I : M → Type _) ι)
  (J : Subgroup (E ≃ₗᵢ[ℝ] E)) [Finite J]
  (hJ : ∀ i j x, x ∈ A.domain i → x ∈ A.domain j →
    (A.coframe i x).symm.trans (A.coframe j x) ∈ J)
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

/-- A genuine torsion-free parallelism on the canonical connected cover
produces the same normalized equivariant weak-coframe output as the iteration,
for every nonnegative bracket bound, including zero. -/
theorem exists_quantitativeLieComponentParallelism_of_torsionFree
    {κ : Type*} [Fintype κ] [DecidableEq κ] (b : OrthonormalBasis κ ℝ E)
    (z₀ : (A.reductionCore J hJ).TotalSpace) (g : SmoothRiemannianMetric I M)
    (htf : A.HasTorsionFreeComponentParallelism J hJ b z₀ g)
    {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ B : ℝ, ∃ hB : 0 < B,
      A.HasQuantitativeLieComponentParallelism J hJ b z₀ g B hB ε := by
  let hc := A.reduction_connected_component_cover J hJ z₀
  let hp := hc.2.2.2.1
  let _ := coveringChartedSpace (H := H) hp.isLocalHomeomorph
  let _ := covering_isManifold hp.isLocalHomeomorph I
  let _ : CompactSpace (connectedComponent z₀) := hc.2.2.1
  let _ : ConnectedSpace (connectedComponent z₀) := hc.2.1
  let _ : MeasurableSpace (connectedComponent z₀) := borel _
  let _ : BorelSpace (connectedComponent z₀) := ⟨rfl⟩
  obtain ⟨P, hP, hmetric, hframe, hT, hflat, hsym⟩ := htf
  obtain ⟨B, hB, hbound⟩ := exists_pos_riemannianEDiamOf_univ_le P.metric
  have hdiam := (riemannianEDiamOf_le_iff P.metric univ _).mp hbound
  refine ⟨B, hB, P, hP, hmetric, hframe, hflat, ?_, ?_, ?_⟩
  · intro x y
    change riemannianEDistOf
      (scaleMetric (B⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hB)) P.metric) x y ≤ _
    rw [edistOf_scale, Real.sqrt_sq (inv_nonneg.mpr hB.le)]
    calc
      _ ≤ ENNReal.ofReal B⁻¹ * ENNReal.ofReal B := by
        gcongr
        exact hdiam x (mem_univ x) y (mem_univ y)
      _ = ENNReal.ofReal 1 := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hB.le), inv_mul_cancel₀ hB.ne']
  · intro a
    exact P.normalize_symmetry B hB (A.componentDeckDiffeomorph J hJ z₀ a)
      (fun i j => (b.repr ((a.1 : E ≃ₗᵢ[ℝ] E) (b i))) j) (hsym a).1 (hsym a).2
  · exact (P.normalize B hB).hasQuantitativeEquivariantLieCoframe_of_torsion_eq_zero
      hT ⟨z₀, mem_connectedComponent⟩ hε (Real.one_le_exp (by norm_num))

end MetricFiberInstances
end FiberBundle.SmoothCoframeAtlas

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.OneFormCoordinates

/-! # Actual coordinate pullbacks commute with exterior differentiation

Every form is pulled back through the actual inverse-chart derivative. The
comparison with the pinned tensor trivialization is proved on the chart target.
-/

noncomputable section
open Bundle Manifold Set ContinuousAlternatingMap
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.DifferentialForm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual inverse-chart pullback of a smooth scalar differential form. -/
def formInExtChart {k : ℕ} (α : DifferentialForm I M k) (p : M) (z : E) :
    E [⋀^Fin k]→L[ℝ] ℝ :=
  (α ((extChartAt I p).symm z)).compContinuousLinearMap
    (mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm z)

variable [I.Boundaryless]
private theorem chart_eq_rep {k : ℕ} (α : DifferentialForm I M k) (p : M)
    {z : E} (hz : z ∈ (extChartAt I p).target) :
    formInExtChart α p z =
      (trivializationAt (E [⋀^Fin k]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin k) E (TangentSpace I) ℝ
          (Bundle.Trivial M ℝ)) p
        ⟨(extChartAt I p).symm z, α ((extChartAt I p).symm z)⟩).2 := by
  ext v
  rw [continuousAlternatingMap_trivializationAt_apply]
  have hy : (extChartAt I p).symm z ∈ (chartAt H p).source := by
    simpa only [extChartAt_source] using (extChartAt I p).map_target hz
  have he := TangentBundle.symmL_trivializationAt (I := I) hy
  rw [I.range_eq_univ, mfderivWithin_univ, (extChartAt I p).right_inv hz] at he
  rw [he]
  rfl

/-- Actual inverse-chart form coefficients are smooth on the chart target. -/
theorem contDiffOn_formInExtChart {k : ℕ} (α : DifferentialForm I M k) (p : M) :
    ContDiffOn ℝ ∞ (formInExtChart α p) (extChartAt I p).target := by
  apply (localRep_contDiffOn α p).congr
  intro z hz
  exact chart_eq_rep α p hz

/-- Exterior differentiation in the vector-space chart equals the actual
pullback of the manifold exterior derivative. -/
theorem extDeriv_formInExtChart {k : ℕ} (α : DifferentialForm I M k) (p : M)
    {z : E} (hz : z ∈ (extChartAt I p).target) :
    extDeriv (formInExtChart α p) z = formInExtChart (exteriorDerivative α) p z := by
  let rep : E → E [⋀^Fin k]→L[ℝ] ℝ := fun y =>
    (trivializationAt (E [⋀^Fin k]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin k) E (TangentSpace I) ℝ
        (Bundle.Trivial M ℝ)) p
      ⟨(extChartAt I p).symm y, α ((extChartAt I p).symm y)⟩).2
  have he : formInExtChart α p =ᶠ[𝓝 z] rep := by
    filter_upwards [(isOpen_extChartAt_target p).mem_nhds hz] with y hy
    exact chart_eq_rep α p hy
  have hd : extDeriv (formInExtChart α p) z = extDeriv rep z := by
    unfold extDeriv
    rw [he.fderiv_eq]
  rw [hd, chart_eq_rep (exteriorDerivative α) p hz]
  have hloc := exteriorDerivative_localRepresentation α
    ((extChartAt I p).map_target hz)
    (BoundarylessManifold.isInteriorPoint (I := I) (M := M)
      (x := (extChartAt I p).symm z))
  rw [(extChartAt I p).right_inv hz] at hloc
  exact hloc.symm

end DifferentialGeometry.DifferentialForm

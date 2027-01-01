import Continuation.DeterminantCurvature.Tensor.Exterior.ExteriorDerivative
import TauCeti.Geometry.Manifold.DifferentialForm.Continuity

/-! Exact comparison for the unchanged original exterior derivative. -/
noncomputable section
open Bundle Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.DifferentialForm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  inferInstanceAs (NormedAddCommGroup E)
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  inferInstanceAs (NormedSpace ℝ E)

private theorem form_trivialization_center {k : ℕ} (α : DifferentialForm I M k) (x : M) :
    (trivializationAt (E [⋀^Fin k]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin k) E (TangentSpace I) ℝ
        (Bundle.Trivial M ℝ)) x ⟨x, α x⟩).2 = α x := by
  have h := TauCeti.RoughForm.inChartAt_eq_trivializationAt (fun y => α y) x
    ((extChartAt I x).map_source (mem_extChartAt_source x))
  rw [extChartAt_to_inv, TauCeti.RoughForm.inChartAt_extChartAt_self] at h
  exact h.symm

/-- The already defined original exterior derivative equals the pinned invariant
exterior derivative on its original form values. This is a proved comparison,
not a replacement of the original operator or carrier. -/
theorem exteriorDerivative_eq_mextDeriv [BoundarylessManifold I M] {k : ℕ}
    (α : DifferentialForm I M k) (x : M) :
    exteriorDerivative α x = TauCeti.mextDeriv (fun y => α y) x := by
  let rep : E → E [⋀^Fin k]→L[ℝ] ℝ := fun z =>
    (trivializationAt (E [⋀^Fin k]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin k) E (TangentSpace I) ℝ
        (Bundle.Trivial M ℝ)) x ⟨(extChartAt I x).symm z, α ((extChartAt I x).symm z)⟩).2
  have hxi := BoundarylessManifold.isInteriorPoint (I := I) (M := M) (x := x)
  have htarget : (extChartAt I x).target ∈ 𝓝 (extChartAt I x x) :=
    mem_interior_iff_mem_nhds.mp ((ModelWithCorners.isInteriorPoint_iff (I := I)).mp hxi)
  have heq : rep =ᶠ[𝓝 (extChartAt I x x)]
      (TauCeti.RoughForm.inChartAt (fun y => α y) x) := by
    filter_upwards [htarget] with z hz
    exact (TauCeti.RoughForm.inChartAt_eq_trivializationAt (fun y => α y) x hz).symm
  have hlocal := exteriorDerivative_localRepresentation α (mem_extChartAt_source x) hxi
  change (trivializationAt (E [⋀^Fin (k + 1)]→L[ℝ] ℝ)
    (Bundle.continuousAlternatingMap ℝ (Fin (k + 1)) E (TangentSpace I) ℝ
      (Bundle.Trivial M ℝ)) x ⟨x, exteriorDerivative α x⟩).2 = extDeriv rep (extChartAt I x x)
      at hlocal
  rw [form_trivialization_center] at hlocal
  rw [hlocal, heq.extDeriv_eq, TauCeti.mextDeriv_def]
  unfold extDerivWithin extDeriv
  rw [fderivWithin_of_mem_nhds (mem_of_superset htarget (extChartAt_target_subset_range x))]

end DifferentialGeometry.DifferentialForm

/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeExteriorLine
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.JPullback

/-! # The fixed background on a chart neighborhood -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold

local notation "II" => 𝓘(ℝ, E)
local notation "JJ" => ComplexManifold.canonicalRealTangentJ (E := E) (M := M)

/-- The background has a local quadratic bound in the same chart
directions used in the differential identity for every two-form. -/
def nativeFormLineBoundContract : Prop :=
  ∀ (θ : DifferentialForm II M 2) (x : M),
    let c := chartAt E x
    ∃ U : Set E, ∃ D : ℝ, U ∈ 𝓝 (c x) ∧ 0 ≤ D ∧
      ∀ p ∈ U ∩ c.target, ∀ v : E,
        let y := c.symm p
        let w := mfderiv II II c.symm p v
        θ y ![w, JJ y w] ≤ D * ‖v‖ ^ 2 ∧
          ∀ η : DifferentialForm II M 2, η y ![w, JJ y w] =
            DifferentialForm.chartPullback c η p ![v, Complex.I • v]

open IsManifold

omit [FiniteDimensional ℂ E] in
/-- Bound the fixed background by its local alternating operator
norm. The second slot uses the same inverse derivative as the first. -/
theorem native_form_line_bound : nativeFormLineBoundContract (E := E) (M := M) := by
  intro θ x c
  have hc : c ∈ maximalAtlas 𝓘(ℂ, E) ∞ M := chart_mem_maximalAtlas x
  have hr : c ∈ maximalAtlas II ∞ M := chart_mem_maximalAtlas x
  have hx := c.map_source (mem_chart_source E x)
  let T := DifferentialForm.chartPullback c θ
  have ht : ContinuousAt T (c x) :=
    (DifferentialForm.contDiffOn_chartPullback c
      (contMDiffOn_symm_of_mem_maximalAtlas hr) θ).continuousOn.continuousAt
        (c.open_target.mem_nhds hx)
  let D := ‖T (c x)‖ + 1
  have hD : ‖T (c x)‖ < D := lt_add_one _
  refine ⟨{p | ‖T p‖ < D}, D, ht.norm.eventually (gt_mem_nhds hD),
    (norm_nonneg _).trans hD.le, ?_⟩
  intro p hp v y w
  have he (η : DifferentialForm II M 2) : η y ![w, JJ y w] =
      DifferentialForm.chartPullback c η p ![v, Complex.I • v] := by
    have hj : JJ y w = mfderiv II II c.symm p (Complex.I • v) :=
      ComplexManifold.PotentialCurrent.canonicalJ_mfderiv_symm hc hp.2 v
    rw [hj]
    change _ = η y (fun i => mfderiv II II c.symm p (![v, Complex.I • v] i))
    apply congrArg (η y)
    funext i
    fin_cases i <;> rfl
  refine ⟨?_, he⟩
  rw [he θ]
  have hn : ‖T p‖ < D := hp.1
  have ht' := (T p).le_opNorm ![v, Complex.I • v]
  rw [Real.norm_eq_abs] at ht'
  apply (le_abs_self _).trans (ht'.trans _)
  simpa [Fin.prod_univ_two, norm_smul, sq] using
    mul_le_mul_of_nonneg_right hn.le (sq_nonneg ‖v‖)

end DifferentialGeometry.PDE.RicciFlow
end

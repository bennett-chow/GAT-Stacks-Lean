/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeExteriorLine
import OriginalExponentialTraceSources
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.JPullback

/-! # The original scalar ddᶜ on holomorphic charts -/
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

/-- On the actual inverse chart, the complex line evaluation of
the manifold form is half the real Hessian trace. -/
def nativeChartDdcContract : Prop :=
  ∀ (x : M) (f : C^∞⟮II, M; ℝ⟯) (p : E), p ∈ (chartAt E x).target →
    let c := chartAt E x
    let u := fun z => f (c.symm z)
    ContDiffAt ℝ ∞ u p ∧ ∀ v : E,
      DifferentialForm.chartPullback c (manifoldDdc JJ f f.contMDiff) p
        ![v, Complex.I • v] =
      (fderiv ℝ (fderiv ℝ u) p v v +
        fderiv ℝ (fderiv ℝ u) p (Complex.I • v) (Complex.I • v)) / 2

open IsManifold

/-- Use the inverse chart derivative on its target. The complex
structure intertwines with that derivative pointwise. -/
theorem native_chart_ddc : nativeChartDdcContract (E := E) (M := M) := by
  intro x f p hp c u
  have hc : c ∈ maximalAtlas 𝓘(ℂ, E) ∞ M := chart_mem_maximalAtlas x
  have hr : c ∈ maximalAtlas II ∞ M := chart_mem_maximalAtlas x
  have he := contMDiffOn_of_mem_maximalAtlas hr
  have hs := contMDiffOn_symm_of_mem_maximalAtlas hr
  have hu : ContDiffAt ℝ ∞ u p := contMDiffAt_iff_contDiffAt.mp
    (f.contMDiff.contMDiffAt.comp p (contMDiffAt_symm_of_mem_maximalAtlas hr hp))
  let β := manifoldDc JJ f f.contMDiff
  let α := DifferentialForm.chartPullback c β
  have hα : DifferentiableAt ℝ α p :=
    ((DifferentialForm.contDiffOn_chartPullback c hs β).contDiffAt
      (c.open_target.mem_nhds hp)).differentiableAt (by simp)
  have hh (v : E) : ∀ᶠ z in 𝓝 p, α z ![v] = -(fderiv ℝ u z (Complex.I • v)) / 2 := by
    filter_upwards [c.open_target.mem_nhds hp] with z hz
    have h₁ : α z ![v] = β (c.symm z) ![mfderiv II II c.symm z v] := by
      change β (c.symm z) (fun i => mfderiv II II c.symm z (![v] i)) = _
      apply congrArg (β (c.symm z))
      funext i
      rw [Subsingleton.elim i 0]
      rfl
    have h₂ : JJ (c.symm z) (mfderiv II II c.symm z v) =
        mfderiv II II c.symm z (Complex.I • v) :=
      ComplexManifold.PotentialCurrent.canonicalJ_mfderiv_symm hc hz v
    have h₃ := mvfderiv_comp_apply z (f.contMDiff.mdifferentiable (by simp) (c.symm z))
      ((contMDiffAt_symm_of_mem_maximalAtlas hr hz).mdifferentiableAt (by simp)) (Complex.I • v)
    rw [mvfderiv_eq_fderiv] at h₃
    rw [h₁]
    unfold β
    rw [manifoldDc_apply_vec, h₂, ← h₃]
    rfl
  refine ⟨hu, fun v => ?_⟩
  unfold manifoldDdc
  rw [DifferentialForm.chartPullback_exteriorDerivative c he hs _ hp]
  exact native_exterior_line u α p (hu.of_le (by simp)) hα hh v

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_chart_ddc))

end DifferentialGeometry.PDE.RicciFlow
end

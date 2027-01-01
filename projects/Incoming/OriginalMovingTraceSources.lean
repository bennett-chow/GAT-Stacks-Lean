/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeMovingTrace
import OriginalAffineProductSources
import RicciFlow.Analysis.Complex.CanonicalKahlerParallelism
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.JPullback

/-! # Orthonormal frames on the actual chart -/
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

open FCapacityCanonicalApproximation

open ComplexManifold

local notation "Frame" => Module.Basis (Fin (Module.finrank ℝ E)) ℝ E

/-- The actual chart supplies pointwise frames and hence a
derivative formula even for traces defined by pointwise tests. -/
def nativeChartTraceContract : Prop :=
  ∀ Ω : DifferentialForm II M 2, IsReal11 Ω → (∀ y, PosAt Ω y) →
    DifferentialForm.exteriorDerivative Ω = 0 → ∀ x : M,
    let c := chartAt E x
    let α := DifferentialForm.chartPullback c Ω
    ∀ G : E → E →L[ℝ] E →L[ℝ] ℝ, (∀ p v w, G p v w = α p ![v, Complex.I • w]) →
      nativeFrameCover c.target G ∧ ∀ z ∈ c.target, ∀ (e : Frame)
        (Q : E → E →L[ℝ] E →L[ℝ] ℝ) (f : E → ℝ),
      Matrix.of (fun i j => G z (e i) (e j)) = 1 → DifferentiableAt ℝ Q z →
      (∀ p ∈ c.target, ∀ d : Frame, Matrix.of (fun i j => G p (d i) (d j)) = 1 →
        f p = ∑ i, Q p (d i) (d i)) →
      let Γ := nativeKahlerGamma G
      DifferentiableAt ℝ f z ∧ ∀ v, fderiv ℝ f z v =
        ∑ i, (fderiv ℝ Q z v (e i) (e i) - Q z (Γ z v (e i)) (e i) -
          Q z (e i) (Γ z v (e i)))

open IsManifold ComplexManifold.PotentialCurrent

/-- At the chart point use the inverse of the derivative of the
inverse chart to move the physical frame into the model space. -/
theorem native_chart_trace : nativeChartTraceContract (E := E) (M := M) := by
  intro Ω ho hp hc x c α G hg
  obtain ⟨H, hh, hpos, _⟩ := native_chart_connection Ω ho hp hc x
  have he : H = G := by
    ext p a b
    exact (hh p a b).trans (hg p a b).symm
  subst H
  suffices h : nativeFrameCover c.target G from
    ⟨h, native_moving_trace E c.target G hpos h⟩
  intro p hpt
  let y := c.symm p
  let g := metricOfPositiveReal11Form JJ Ω canonicalRealTangentJ_sq ho hp
  let b := smoothOrthoFrameBasis g y
  have hm : c.MDifferentiable II II := mdifferentiable_chart x
  have hj : c ∈ maximalAtlas 𝓘(ℂ, E) ∞ M := chart_mem_maximalAtlas x
  let T : E ≃ₗ[ℝ] E := (hm.symm.mfderiv hpt).toLinearEquiv
  let d : Frame := b.map T.symm
  have ht (i) : mfderiv II II c.symm p (d i) = b i := T.apply_symm_apply (b i)
  refine ⟨d, ?_⟩
  ext i j
  have hj' : JJ y (mfderiv II II c.symm p (d j)) =
      mfderiv II II c.symm p (Complex.I • d j) :=
    canonicalJ_mfderiv_symm hj hpt (d j)
  have h₁ : α p ![d i, Complex.I • d j] = Ω y ![b i, JJ y (b j)] := by
    rw [← ht i, ← ht j, hj']
    change Ω y (fun k => mfderiv II II c.symm p (![d i, Complex.I • d j] k)) = _
    apply congrArg (Ω y)
    funext k
    fin_cases k <;> rfl
  rw [Matrix.of_apply, Matrix.one_apply, hg, h₁,
    ← metricOfPositiveReal11Form_inner JJ Ω canonicalRealTangentJ_sq ho hp]
  let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
  simpa only [b, smoothOrthoFrameBasis_apply] using smoothOrthoFrame_orthonormal_at_center g y i j

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_chart_trace))

end DifferentialGeometry.PDE.RicciFlow
end

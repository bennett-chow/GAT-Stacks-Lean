/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeCoerciveTrace
import OriginalCutoffMaximumSources
import RicciFlow.Analysis.Complex.CanonicalKahlerParallelism
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.JPullback

/-! # Trace control in the original chart -/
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

/-- The actual metric equation bounds the component square
by the trace defect measured in the original fixed basis. -/
def nativeChartCoercivityContract : Prop :=
  ∀ Ω : DifferentialForm II M 2, IsReal11 Ω → (∀ y, PosAt Ω y) →
    DifferentialForm.exteriorDerivative Ω = 0 → ∀ x : M,
    let c := chartAt E x
    let α := DifferentialForm.chartPullback c Ω
    let W := fun (b : Frame) (p : E) =>
      Matrix.of fun i j => α p ![b i, Complex.I • b j]
    ∃ G : E → E →L[ℝ] E →L[ℝ] ℝ, (∀ p v w, G p v w = α p ![v, Complex.I • w]) ∧
      nativePositiveChart c.target G ∧
      ∀ z ∈ c.target, ∀ b e : Frame, W e z = 1 →
      let L := fun p => Real.log (Real.sqrt (W b p).det)
      let Γ := nativeKahlerGamma G z
      let T := fun p => ∑ i, G p (b i) (b i)
      let H := (∑ i, nativeKahlerForcing L (b i) (b i) z) - nativeMetricTrace e z T
      ContDiffAt ℝ ∞ T z ∧ 0 ≤ H ∧
      ∀ a d v : E, G z a a = 1 → G z d d = 1 →
        2 * (G z (Γ v d) a) ^ 2 ≤ (∑ i, (b.repr v i) ^ 2) * H

/-- In the actual metric the trace defect is twice the sum of
squares. It controls every component with a and d of unit length. -/
theorem native_chart_coercivity : nativeChartCoercivityContract (E := E) (M := M) := by
  intro Ω ho hp hc x c α W
  obtain ⟨G, hg, hpos, h⟩ := native_chart_equation Ω ho hp hc x
  refine ⟨G, hg, hpos, ?_⟩
  intro z hz b e he L Γ T H
  have he' : Matrix.of (fun i j => G z (e i) (e j)) = 1 := by
    simp only [hg]
    exact he
  obtain ⟨ht, hq, htr, hbound⟩ := native_coercive_trace E c.target G hpos z hz b e L he'
    (fun v => h z hz b e he v v)
  have hH : H = 2 * ∑ i, ∑ j, G z (Γ (b i) (e j)) (Γ (b i) (e j)) := by
    unfold H T
    rw [htr, sub_sub_cancel]
  refine ⟨ht, by rw [hH]; exact mul_nonneg (by norm_num) hq, ?_⟩
  intro a d v ha hd
  rw [hH, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hbound a d v ha hd) (by norm_num)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_chart_coercivity))

end DifferentialGeometry.PDE.RicciFlow
end

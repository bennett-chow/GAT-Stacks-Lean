/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeTraceProduct
import OriginalParallelAffineSources
import RicciFlow.Analysis.Complex.CanonicalKahlerParallelism
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.JPullback

/-! # Normalization at contact in the original chart -/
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

/-- The product of the three squared lengths has zero differential
and its signed trace is exactly the sum of the three forcings. -/
def nativeChartDenominatorContract : Prop :=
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
      let P := nativeParallelField G z
      let N := fun (a p : E) => G p (P a p) (P a p)
      ∀ a d v : E, G z a a = 1 → G z d d = 1 → G z v v = 1 →
        let D := N a * N d * N v
        let S := nativeConnectionComponent G (P a) (P d) (P v)
        D z = 1 ∧ ContDiffAt ℝ ∞ D z ∧ fderiv ℝ D z = 0 ∧
        nativeMetricTrace e z D = nativeKahlerForcing L a a z +
          nativeKahlerForcing L d d z + nativeKahlerForcing L v v z ∧
        S z = G z (nativeKahlerGamma G z v d) a ∧ ContDiffAt ℝ ∞ S z ∧
        2 * nativeMetricTrace e z S =
          fderiv ℝ (nativeKahlerForcing L a d) z v +
          fderiv ℝ (nativeKahlerForcing L (Complex.I • a) d) z (Complex.I • v)

/-- Use the same three parallel fields as in the component
formula. Each mixed gradient product vanishes at the point. -/
theorem native_chart_denominator : nativeChartDenominatorContract (E := E) (M := M) := by
  intro Ω ho hp hc x c α W
  obtain ⟨G, hg, hpos, h⟩ := native_chart_parallel Ω ho hp hc x
  refine ⟨G, hg, hpos, ?_⟩
  intro z hz b e he L P N a d v ha hd hv D S
  obtain ⟨hn, hs⟩ := h z hz b e he
  have h₀ (w : E) : N w z = G z w w := by
    unfold N P
    rw [(hn w).1]
  have h₁ (w : E) : ContDiffAt ℝ ∞ (N w) z := (hn w).2.1
  have h₂ (w : E) : fderiv ℝ (N w) z = 0 := (hn w).2.2.1
  have h₃ (w : E) : nativeMetricTrace e z (N w) = nativeKahlerForcing L w w z :=
    (hn w).2.2.2
  have had : ContDiffAt ℝ ∞ (N a * N d) z := (h₁ a).mul (h₁ d)
  have hder (w : E) := (h₁ w).differentiableAt (by simp)
  have hzero : fderiv ℝ (N a * N d) z = 0 := by
    rw [fderiv_mul (hder a) (hder d), h₂, h₂, smul_zero, smul_zero, add_zero]
  refine ⟨?_, had.mul (h₁ v), ?_, ?_, hs a d v⟩
  · simp only [D, Pi.mul_apply, h₀, ha, hd, hv, one_mul]
  · unfold D
    rw [fderiv_mul (had.differentiableAt (by simp)) (hder v), hzero, h₂, smul_zero,
      smul_zero, add_zero]
  · unfold D
    rw [native_trace_product E e z _ _ had (h₁ v),
      native_trace_product E e z _ _ (h₁ a) (h₁ d)]
    simp only [Pi.mul_apply, h₀, ha, hd, hv, h₃, hzero, h₂, zero_apply,
      Finset.sum_const_zero, mul_zero, one_mul, sub_zero]
    ring

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_chart_denominator))

end DifferentialGeometry.PDE.RicciFlow
end

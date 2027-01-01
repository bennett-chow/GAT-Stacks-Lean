/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeCutoffMaximum
import OriginalTraceProductSources
import RicciFlow.Analysis.Complex.CanonicalKahlerParallelism
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.JPullback

/-! # The interior maximum inequality on the actual chart -/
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

/-- Keep the actual component and the three prescribed directions
in the two forcing terms of the maximum inequality. -/
def nativeChartMaximumContract : Prop :=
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
        ∀ (ρ T : E → ℝ) (A m : ℝ), ContDiffAt ℝ ∞ ρ z → ContDiffAt ℝ ∞ T z →
          m = (ρ z * S z) ^ 2 + A * T z →
          IsLocalMax (fun p => (ρ p * S p) ^ 2 + (A * T p - m) * D p) z →
          let F := nativeKahlerForcing L
          let R := nativeMetricTrace e z
          0 ≤ (ρ z) ^ 2 * S z * (fderiv ℝ (F a d) z v +
            fderiv ℝ (F (Complex.I • a) d) z (Complex.I • v)) +
            2 * ρ z * (S z) ^ 2 * R ρ +
            6 * (S z) ^ 2 * (∑ i, (fderiv ℝ ρ z (e i)) ^ 2) +
            A * R T - (ρ z * S z) ^ 2 * (F a a z + F d d z + F v v z)

/-- Use the trace identities of the same fields at which the
local comparison is tested. No bounds on their derivatives are inputs. -/
theorem native_chart_maximum : nativeChartMaximumContract (E := E) (M := M) := by
  intro Ω ho hp hc x c α W
  obtain ⟨G, hg, hpos, h⟩ := native_chart_denominator Ω ho hp hc x
  refine ⟨G, hg, hpos, ?_⟩
  intro z hz b e he L P N a d v ha hd hv D S ρ T A m hr ht hm hmax F R
  obtain ⟨h₀, hD, h₁, h₂, _, hS, h₃⟩ := h z hz b e he a d v ha hd hv
  have hi := native_cutoff_maximum E e z ρ S T D A m hr hS ht hD h₀ h₁ hm hmax
  change 2 * R S = fderiv ℝ (F a d) z v +
    fderiv ℝ (F (Complex.I • a) d) z (Complex.I • v) at h₃
  change R D = F a a z + F d d z + F v v z at h₂
  rw [← h₃, ← h₂]
  exact hi

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_chart_maximum))

end DifferentialGeometry.PDE.RicciFlow
end

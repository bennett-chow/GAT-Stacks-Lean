/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeParallelAffine
import OriginalAffineComponentSources
import RicciFlow.Analysis.Complex.CanonicalKahlerParallelism
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.JPullback

/-! # Freezing three affine fields on the original chart -/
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

/-- Evaluate both the length data and the scalar component
on the constructed fields for arbitrary contact vectors. -/
def nativeChartParallelContract : Prop :=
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
      (∀ a : E, let N := fun p => G p (P a p) (P a p)
        P a z = a ∧ ContDiffAt ℝ ∞ N z ∧ fderiv ℝ N z = 0 ∧
          nativeMetricTrace e z N = nativeKahlerForcing L a a z) ∧
      ∀ a d v : E, let S := nativeConnectionComponent G (P a) (P d) (P v)
        S z = G z (nativeKahlerGamma G z v d) a ∧ ContDiffAt ℝ ∞ S z ∧
        2 * nativeMetricTrace e z S =
          fderiv ℝ (nativeKahlerForcing L a d) z v +
          fderiv ℝ (nativeKahlerForcing L (Complex.I • a) d) z (Complex.I • v)

/-- Use the uniqueness of the actual chart entries to align
the two equations, then apply both to the constructed fields. -/
theorem native_chart_parallel : nativeChartParallelContract (E := E) (M := M) := by
  intro Ω ho hp hc x c α W
  obtain ⟨G, hg, hpos, heq⟩ := native_chart_affine Ω ho hp hc x
  obtain ⟨H, hh, _, hcomp⟩ := native_chart_component Ω ho hp hc x
  have h₀ : H = G := by
    ext p a b
    exact (hh p a b).trans (hg p a b).symm
  subst H
  refine ⟨G, hg, hpos, ?_⟩
  intro z hz b e he L P
  have hfield := native_parallel_affine E c.target G hpos z hz
  have hv (v : E) : P v z = v := (hfield v).1
  have hj (v : E) : nativeAffineJet (P v) (-nativeKahlerGamma G z v) := (hfield v).2.1
  constructor
  · intro a N
    refine ⟨hv a, (hfield a).2.2.1, (hfield a).2.2.2, ?_⟩
    have h₁ := heq z hz b e he _ _ _ _ (hj a) (hj a)
    simpa only [hv, neg_apply, neg_add_cancel, map_zero, zero_apply,
      Finset.sum_const_zero, mul_zero, sub_zero] using h₁
  · intro a d v S
    have h₁ := hcomp z hz b e he _ _ _ _ _ _ (hj a) (hj d) (hj v)
      (by rw [hv]) (by rw [hv]) (by rw [hv])
    refine ⟨?_, h₁.1, ?_⟩
    · unfold S nativeConnectionComponent
      rw [hv, hv, hv]
    · simpa only [hv] using h₁.2

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_chart_parallel))

end DifferentialGeometry.PDE.RicciFlow
end

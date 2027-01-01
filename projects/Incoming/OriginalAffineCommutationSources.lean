/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeAffineCommutation
import OriginalMovingTraceSources
import RicciFlow.Analysis.Complex.CanonicalKahlerParallelism
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.JPullback

/-! # Commuting the third affine field on the actual chart -/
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

/-- Differentiate the actual forcing including both affine
arguments. The negative trace uses the basis at z only. -/
def nativeChartCommutationContract : Prop :=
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
      let Γ := nativeKahlerGamma G
      ∀ (u w V : E → E) (A D C : E →L[ℝ] E),
        nativeAffineJet u A → nativeAffineJet w D → nativeAffineJet V C →
        A = -Γ z (u z) → D = -Γ z (w z) → C = -Γ z (V z) →
        let f := fun p => G p (u p) (w p)
        nativeMetricTrace e z (fun p => fderiv ℝ f p (V p)) =
          fderiv ℝ (fun p => nativeKahlerForcing L (u p) (w p) p) z (V z)

open private affine_regular from RicciFlow.Geometry.Flow.RicciFlow.NativeAffineProduct

/-- The original test fields use one fixed log volume throughout
the open chart, including the variation of its two arguments. -/
theorem native_chart_commutation : nativeChartCommutationContract (E := E) (M := M) := by
  intro Ω ho hp hc x c α W
  obtain ⟨G, hg, hpos, heq⟩ := native_chart_affine Ω ho hp hc x
  refine ⟨G, hg, hpos, ?_⟩
  intro z hz b e he L Γ u w V A D C hu hw hv ha hd hv₀ f
  have hcov := (native_chart_trace Ω ho hp hc x G hg).1
  have h₁ (p : E) (d : Frame) : Matrix.of (fun i j => G p (d i) (d j)) = W d p := by
    ext i j
    exact hg p _ _
  have hf : ContDiffAt ℝ ∞ f z :=
    ((hpos.2 z hz).1.clm_apply (affine_regular u A hu.1).contDiffAt).clm_apply
      (affine_regular w D hw.1).contDiffAt
  refine native_affine_commutation E c.target G hpos hcov z hz e ((h₁ z e).trans he)
    u w V A D C f (fun p => nativeKahlerForcing L (u p) (w p) p) hu hw hv ha hd hv₀ hf ?_
  intro p hpt d hde
  exact heq p hpt b d ((h₁ p d).symm.trans hde) u w A D hu hw

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_chart_commutation))

end DifferentialGeometry.PDE.RicciFlow
end

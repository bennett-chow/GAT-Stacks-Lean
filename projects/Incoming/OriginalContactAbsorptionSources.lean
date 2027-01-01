/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeContactAbsorption
import OriginalCoerciveTraceSources
import RicciFlow.Analysis.Complex.CanonicalKahlerParallelism
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.JPullback

/-! # Quantitative interior contact in the original chart -/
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

/-- The contact control holds for the same chart log volume and
the actual metric for all choices of the fixed basis. -/
def nativeChartAbsorptionContract : Prop :=
  ∀ Ω : DifferentialForm II M 2, IsReal11 Ω → (∀ y, PosAt Ω y) →
    DifferentialForm.exteriorDerivative Ω = 0 → ∀ x : M,
    let c := chartAt E x
    let α := DifferentialForm.chartPullback c Ω
    let W := fun (b : Frame) (p : E) =>
      Matrix.of fun i j => α p ![b i, Complex.I • b j]
    ∃ G : E → E →L[ℝ] E →L[ℝ] ℝ, (∀ p v w, G p v w = α p ![v, Complex.I • w]) ∧
      nativePositiveChart c.target G ∧
      ∀ b : Frame, nativeContactControl c.target G b
        (fun p => Real.log (Real.sqrt (W b p).det))

/-- Identify the chart metric before using the two estimates.
The bound on the contact value now uses only lower order data. -/
theorem native_chart_absorption : nativeChartAbsorptionContract (E := E) (M := M) := by
  intro Ω ho hp hc x c α W
  obtain ⟨G, hg, hpos, h⟩ := native_chart_maximum Ω ho hp hc x
  obtain ⟨H, hh, _, hq⟩ := native_chart_coercivity Ω ho hp hc x
  have heq : H = G := by
    ext p a d
    exact (hh p a d).trans (hg p a d).symm
  subst H
  refine ⟨G, hg, hpos, ?_⟩
  intro b z hz e he ρ K hr hk hd P N T A a d v ha hD hv D S m hm hmax
  have hw : W e z = 1 := by
    simp only [hg] at he
    exact he
  obtain ⟨hT, h₀, h₁⟩ := hq z hz b e hw
  have h₂ := h z hz b e hw a d v ha hD hv ρ T A m hr hT hm hmax
  have h₃ := h₁ a d v ha hD
  have hs : S z = G z (nativeKahlerGamma G z v d) a := by
    simp [S, nativeConnectionComponent, P, nativeParallelField]
  rw [← hs] at h₃
  obtain ⟨hr₀, hc, hj, ht, hf, hvec⟩ := hd
  obtain ⟨hV, hn, hb⟩ := hvec a d v ha hD hv
  rw [hm]
  exact native_contact_absorption K _ _ _ _ _ _ _ _ _ _ hk hr₀ ht hV hf hb hc hj hn h₀ h₃ h₂

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_chart_absorption))

end DifferentialGeometry.PDE.RicciFlow
end

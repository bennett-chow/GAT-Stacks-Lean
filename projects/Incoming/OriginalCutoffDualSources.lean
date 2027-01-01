/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeCutoffDual
import OriginalRowEnergyTransferSources

/-! # Test the divergence of the weighted vector density -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)

open DifferentialGeometry.Geometry DifferentialGeometry.Integral.DivergenceTheorem
local notation "Sc" => C^∞⟮II, M; ℝ⟯

local notation "PP" => ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
local notation "Vec" => Cₛ^∞⟮II; E, (fun p : M => TangentSpace II p)⟯

open DifferentialGeometry.Tensor.Coordinates

/-- Recover the square of the actual divergence at an arbitrary proper
clock. The positive representative and all cutoffs come from one family. -/
def nativeDivergenceTestingContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  ∀ a T B K₀ d : ℝ, ∀ ρ : ℝ → Sc, nativeFisherFamily S a T B K₀ d ρ →
    ∀ s c m : ℝ, a < s → s < c → c < T → 0 ≤ m →
    ∀ (ν : Measure M), IsFiniteMeasure ν → ∀ A : Vec,
    let F := rowAdjointDivergence (S.family.metric s) (ρ s) A
    (∀ h : Sc, HasCompactSupport h →
      2 * (c - s) * (∫ x, h x * F x ∂ν) ^ 2 ≤ m * ∫ x, h x ^ 2 ∂ν) →
    Integrable (fun x => F x ^ 2) ν ∧ 2 * (c - s) * (∫ x, F x ^ 2 ∂ν) ≤ m ∧
      ∃ h : ℕ → Sc, (∀ j, HasCompactSupport (h j)) ∧
        Tendsto (fun j => ∫ x, (F x - h j x) ^ 2 ∂ν) atTop (𝓝 0)

/-- The positive density on the original clock gives a smooth weighted
divergence, and the Fisher slab supplies its cutoff sequence. -/
theorem native_divergence_testing {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeDivergenceTestingContract S := by
  intro a T B K₀ d ρ hf s c m hs hc ht hm ν hν A F hb
  have hp (x) : 0 < ρ s x := ((hf.2.1 s ⟨hs, hc.trans ht⟩).2 x).1.1
  have hF : ContMDiff II 𝓘(ℝ) ∞ F :=
    ((ρ s).contMDiff.inv₀ fun x => (hp x).ne').mul (divergence_g_contMDiff _ A)
  obtain ⟨χ, hχ, hr, hl, _⟩ := (hf.2.2 s c hs hc ht).1.2.2.2
  exact native_cutoff_dual (I := II) ν hν ⟨F, hF⟩ (c - s) m (sub_pos.mpr hc) hm
    ⟨χ, hχ, hr, hl⟩ hb

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_divergence_testing))

end DifferentialGeometry.PDE.RicciFlow
end

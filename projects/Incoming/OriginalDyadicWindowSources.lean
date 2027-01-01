/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDyadicWindow
import OriginalCompactEntropySources

/-! # Completed-pole dyadic action bound -/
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

/-- Every completed row has the quantitative estimate before
normalization at zero lag. The vanishing criterion is polewise. -/
def nativeCompletedDyadicWindowContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (a T B : ℝ), a < T → 0 ≤ B →
    (∀ t ∈ Ico a T, ∀ x, -B ≤ S.scalar t x) →
    let g := S.family.metric
    let μ := fun t => riemannianVolumeMeasure II M (g t)
    ∀ {X : Type*} [MetricSpace X] (G : Set X) (j : G → M)
      (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ) (k : ∀ t, X → Lp ℝ 2 (μ t))
      (ρ : X → ℝ → C^∞⟮II, M; ℝ⟯),
    (∀ t ∈ Ico a T, nativeRegularClock S G j t T (k t) ∧
      CanonicalKahlerPotential.IsKahler (g t) ∧
      ∀ b ∈ Ioo t T, nativeForcingSlab S t b T ∧ nativeForcingHeat S t b T P) →
    (∀ s ∈ Ioo a T, ∀ b ∈ Ioo s T, nativeSublevelGeometry S s b) →
    (∀ z, nativeFixedPoleHeat a T (fun r => nativeRowMeasure (μ r) (k r z)) P) →
    (∀ z, ∀ r ∈ Ioo a T, ⇑(ρ z r) =ᵐ[μ r] k r z) →
    ∀ K₀ d : ℝ, (∀ z, nativeFisherFamily S a T B K₀ d (ρ z)) →
    ∀ z,
      let ν := fun r => nativeRowMeasure (μ r) (k r z)
      let q := fun r => T - r
      let m : ℝ := Module.finrank ℝ E
      let I₀ := fun r => ∫ x, normGradSqFun (g r) (fun y => Real.log (ρ z r y)) x ∂ν r
      let R := fun r => ∫ x, S.scalar r x ∂ν r
      let G₀ := fun r => m / 2 * q r - q r ^ 2 * (I₀ r + R r)
      let L := nativeEntropyEnvelope a G₀
      let H := fun t => ∫ x, Real.log (ρ z t x) ∂ν t
      let N := nativeNormalizedEntropy T m H
      let W := fun t => ∫ x, nativeSolitonSquare (g t) (ρ z t) (q t) x ∂ν t
      (∀ s ∈ Ioo a T, ∀ b ∈ Ioo s T,
        L b * ((T - b)⁻¹ - (T - s)⁻¹) ≤ N b - N s) ∧
      nativeDyadicControl a T N W

/-- Combine the exact entropy increment and exhausted action on the same row. -/
theorem native_completed_dyadic_window {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeCompletedDyadicWindowContract S := by
  intro hS a T B ha hB hl g μ X _ G j P k ρ hclock hsub hrow hver K₀ d hF z
    ν q m I₀ R G₀ L H N W
  obtain ⟨hL, hG, hW⟩ := native_completed_soliton_action S hS a T B hB hl
    G j P k ρ hclock hsub hrow hver K₀ d hF z
  have hu : Ioo a T ⊆ D.regular :=
    fun t ht => (hclock t ⟨ht.1.le, ht.2⟩).1.2.1
  have hp := native_physical_entropy S hS a T B K₀ d hu hB hl P (fun t => k t z) (ρ z)
    (fun t ht => (hclock t ht).2.2) (hrow z) (hver z) (hF z)
  refine native_dyadic_window a T m H (fun t => I₀ t + R t) L W ha hL hG ?_ ?_
  · intro t
    exact integral_nonneg (tensorSq_nonneg _ _)
  intro s hs b hb
  obtain ⟨hi, hr, he⟩ := hp s b hs.1 hb.1 hb.2
  exact ⟨hi.add hr, he, (hW s hs b hb).2.2.2.2⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_completed_dyadic_window))

end DifferentialGeometry.PDE.RicciFlow
end

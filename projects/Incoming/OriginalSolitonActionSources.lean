/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeSolitonAction
import OriginalEntropyLocalizationSources

/-! # Global spatial soliton action on each completed row -/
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

/-- Exhaustion at each completed pole, with no choice of
trial, cutoff or representative left in the measured action. -/
def nativeCompletedSolitonActionContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (a T B : ℝ), 0 ≤ B →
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
      AntitoneOn L (Ioo a T) ∧ (∀ s ∈ Ioo a T, 0 ≤ L s ∧ L s ≤ G₀ s) ∧
        let F := fun t => nativeSolitonSquare (g t) (ρ z t) (q t)
        let W := fun t => ∫ x, F t x ∂ν t
        ∀ s ∈ Ioo a T, ∀ b ∈ Ioo s T,
          (∀ᵐ t ∂volume.restrict (Ioc s b), Integrable (F t) (ν t)) ∧
            IntegrableOn W (Ioc s b) ∧ IntegrableOn (fun t => q t ^ 2 * W t) (Ioc s b) ∧
            2 * (∫ t in Ioc s b, q t ^ 2 * W t) ≤ L s - L b ∧
            2 * q b ^ 2 * (∫ t in Ioc s b, W t) ≤ L s - L b

open private slice_cont from RicciFlow.Geometry.Flow.RicciFlow.NativeHessianAction

/-- Reuse the compact budget on the original row. A proper
logarithm is taken from the forcing slab for the same interval. -/
theorem native_completed_soliton_action {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeCompletedSolitonActionContract S := by
  intro hS a T B hB hl g μ X _ G j P k ρ hclock hsub hrow hver K₀ d hF z ν q m I₀ R G₀ L
  obtain ⟨hL, hG, v, hv, hc, hm⟩ := native_compact_soliton_budget S hS a T B hB hl
    G j P k ρ hclock hsub hrow hver K₀ d hF z
  refine ⟨hL, hG, ?_⟩
  intro F W s hs b hb
  have ht : Icc s b ⊆ Ioo a T := fun _ h => ⟨hs.1.trans_le h.1, h.2.trans_lt hb.2⟩
  have hslab := ((hclock s ⟨hs.1.le, hs.2⟩).2.2 b hb).1
  obtain ⟨φ, _, hφ, hk, _⟩ := (hslab.2 s ⟨le_rfl, hb.1⟩).1
  refine native_soliton_action g ν (ρ z) v φ s b T (L s - L b) hb.1 hb.2 hφ hk ?_ ?_ ?_
  · intro t h x
    exact ⟨(((hF z).2.1 t (ht h)).2 x).1.1, hv t (ht h) x⟩
  · intro t h
    exact slice_cont hc.continuousOn (ht h)
  · intro χ hχ hn
    obtain ⟨hi, hh, he⟩ := hm χ hχ hn
    exact ⟨fun t h => hi t (ht h), hh.mono ht, he s hs b hb⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_completed_soliton_action))

end DifferentialGeometry.PDE.RicciFlow
end

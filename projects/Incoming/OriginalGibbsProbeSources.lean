/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeGibbsProbe
import OriginalPoleEntropySources

/-! # From regular tests to the fixed-pole limit -/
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

/-- Both test constants precede the regular pole. The gap threshold
can depend on the pole. No singular-pole test is required. -/
def nativeSolitonLimitOfProbesContract {D : RealTimeInterval}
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
    Dense G → ∀ A D₀ : ℝ,
    (∀ y : G, ∀ᶠ t in 𝓝[<] T, nativeEntropyProbe S t T (j y) A D₀) →
    let ν := fun z t => nativeRowMeasure (μ t) (k t z)
    let m : ℝ := Module.finrank ℝ E
    let H := fun z t => ∫ x, Real.log (ρ z t x) ∂ν z t
    let N := fun z => nativeNormalizedEntropy T m (H z)
    let W := fun z t => ∫ x, nativeSolitonSquare (g t) (ρ z t) (T - t) x ∂ν z t
    (∀ z, ∀ t ∈ Ioo a T, N z t ≤ A - 1 + D₀) ∧
    ∀ z, ∀ c₁ c₂ : ℝ, 0 < c₁ → c₁ < c₂ →
      Tendsto (fun r => r * ∫ t in Ioc (T - c₂ * r) (T - c₁ * r), W z t)
        (𝓝[>] 0) (𝓝 0)

/-- Take the bump lower estimate from the actual regular heat.
The two geometric constants survive the extension to the completion. -/
theorem native_soliton_limit_of_probes {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeSolitonLimitOfProbesContract S := by
  intro hS a T B ha hB hl g μ X _ G j P k ρ hclock hsub hrow hver K₀ d hF hG
    A D₀ htest ν m H N W
  refine (native_completed_entropy_bound S hS a T B ha hB hl G j P k ρ
    hclock hsub hrow hver K₀ d hF hG).2 (A - 1 + D₀) ?_
  intro y
  filter_upwards [htest y, Ioo_mem_nhdsLT ha] with t ht ht'
  obtain ⟨hs, hs', hv, hsl, hμ, Z, L, u, hL, hu, he, h0, F, K, hf, hk⟩ :=
    (hclock t ⟨ht'.1.le, ht'.2⟩).1
  have hb := native_regular_bump S j (Subtype.val : G → X) hS t T hs hs' hv hsl hμ
    Z L u hL hu he h0 F K (k t) hf hk y
  exact native_gibbs_probe S t T (j y) A D₀ hs hμ (k t y) (ρ y t)
    (K₀ / (T - t) ^ d) (hver y t ht') (fun x => (((hF y).2.1 t ht').2 x).1) hb ht

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_soliton_limit_of_probes))

end DifferentialGeometry.PDE.RicciFlow
end

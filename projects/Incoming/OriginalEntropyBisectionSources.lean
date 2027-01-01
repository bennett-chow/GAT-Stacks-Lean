/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeEntropyBisection
import OriginalEntropyGradientSources

/-! # Local tensor transfers on a completed row -/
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

/-- Each local tensor transfer gives a budget with the same
entropy envelope. K can depend on the pole and spatial test. -/
def nativeLocalEntropyBudgetContract {D : RealTimeInterval}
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
      ∀ H K : ℝ → ℝ,
      (∀ s ∈ Ioo a T, ∀ b ∈ Ioo s T, IntegrableOn H (Ioc s b) ∧ IntegrableOn K (Ioc s b)) →
      (∀ t ∈ Ioo a T, ∀ v : C^∞⟮II, M; ℝ⟯,
        let Z := nativeEntropyCost (g t) v (q t)
        let Y := nativeEntropyGradientCost (g t) (ρ z t) v (q t)
        Integrable Z (ν t) → Integrable Y (ν t) → ∀ r : ℝ, 0 < r →
          r * H t ≤ 2 * r * (∫ x, Z x ∂ν t) + (∫ x, Y x ∂ν t) + r ^ 2 * K t) →
      AntitoneOn L (Ioo a T) ∧ (∀ s ∈ Ioo a T, 0 ≤ L s ∧ L s ≤ G₀ s) ∧
        ∀ s ∈ Ioo a T, ∀ b ∈ Ioo s T, (∫ t in Ioc s b, H t) ≤ L s - L b

/-- Apply scalar trial elimination to the measured gradient and
tensor costs on one completed row. The test-dependent spatial
transfer and integrability of its two time functions are explicit. -/
theorem native_local_entropy_budget {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeLocalEntropyBudgetContract S := by
  intro hS a T B hB hl g μ X _ G j P k ρ hclock hsub hrow hver K₀ d hF z ν q m I₀ R G₀ L H K hi hx
  obtain ⟨hn, ht⟩ := native_log_trial_comparison S hS a T B hB hl G j P k ρ hclock
    hsub hrow hver K₀ d hF z
  refine native_entropy_bisection a T G₀ H K hn hi ?_
  intro s hs b hb ε hε
  obtain ⟨u, _, _, hw, hwI, htrial⟩ := ht s hs b hb ε hε
  let W := fun t => ∫ x, nativeEntropyCost (g t) (u t) (q t) x ∂ν t
  let Y := fun t => ∫ x, nativeEntropyGradientCost (g t) (ρ z t) (u t) (q t) x ∂ν t
  refine ⟨W, Y, hw, hwI, ?_⟩
  filter_upwards [htrial, ae_restrict_mem measurableSet_Ioc] with t hgood ht'
  obtain ⟨hz, hy, hp, he⟩ := hgood
  exact ⟨integral_nonneg hp, he, hx t ⟨hs.1.trans ht'.1, ht'.2.trans_lt hb.2⟩ (u t) hz hy⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_local_entropy_budget))

end DifferentialGeometry.PDE.RicciFlow
end

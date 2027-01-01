/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativePoleEntropy
import OriginalDyadicWindowSources

/-! # Fixed-lag passage to singular poles -/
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

/-- Only the bound is common to all regular poles. The threshold
may depend on the regular pole. Vanishing then holds at each
fixed completed pole with no uniform rate in that pole. -/
def nativeCompletedEntropyBoundContract {D : RealTimeInterval}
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
    Dense G →
    let ν := fun z t => nativeRowMeasure (μ t) (k t z)
    let m : ℝ := Module.finrank ℝ E
    let H := fun z t => ∫ x, Real.log (ρ z t x) ∂ν z t
    let N := fun z => nativeNormalizedEntropy T m (H z)
    let W := fun z t => ∫ x, nativeSolitonSquare (g t) (ρ z t) (T - t) x ∂ν z t
    (∀ t ∈ Ioo a T, Continuous (fun z => N z t)) ∧
    ∀ C : ℝ, (∀ y : G, ∀ᶠ t in 𝓝[<] T, N y t ≤ C) →
      (∀ z, ∀ t ∈ Ioo a T, N z t ≤ C) ∧
      ∀ z, ∀ c₁ c₂ : ℝ, 0 < c₁ → c₁ < c₂ →
        Tendsto (fun r => r * ∫ t in Ioc (T - c₂ * r) (T - c₁ * r), W z t)
          (𝓝[>] 0) (𝓝 0)

/-- Fix the lag before approaching the pole. The final limit uses a single pole. -/
theorem native_completed_entropy_bound {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeCompletedEntropyBoundContract S := by
  intro hS a T B ha hB hl g μ X _ G j P k ρ hclock hsub hrow hver K₀ d hF hG
    ν m H N W
  have hn (z : X) : nativeDyadicControl a T (N z) (W z) :=
    (native_completed_dyadic_window S hS a T B ha hB hl G j P k ρ
      hclock hsub hrow hver K₀ d hF z).2
  have hc (t : ℝ) (ht : t ∈ Ioo a T) : Continuous (fun z => N z t) := by
    obtain ⟨_, _, _, _, hμ, _, _, _, _, _, _, _, F, K, _, hk⟩ :=
      (hclock t ⟨ht.1.le, ht.2⟩).1
    let : IsFiniteMeasure (μ t) := hμ
    have hh : Continuous (fun z => H z t) :=
      native_pole_entropy (μ t) (Subtype.val : G → X) K (T - t) F (k t)
        (fun z => ρ z t) (sub_pos.mpr ht.2) hk (fun z => hver z t ht)
        (fun z x => (((hF z).2.1 t ht).2 x).1.1)
    exact hh.neg.sub continuous_const
  refine ⟨hc, ?_⟩
  intro C hcap
  have hbound (z : X) (s) (hs : s ∈ Ioo a T) : N z s ≤ C := by
    refine hG.induction (P := fun w => N w s ≤ C) ?_
      (isClosed_le (hc s hs) continuous_const) z
    intro w hw
    obtain ⟨t, hle, ht⟩ := ((hcap ⟨w, hw⟩).and (Ioo_mem_nhdsLT hs.2)).exists
    exact ((hn w).1 hs ⟨hs.1.trans ht.1, ht.2⟩ ht.1.le).trans hle
  refine ⟨hbound, fun z c₁ c₂ h₁ h₂ => ((hn z).2 c₁ c₂ h₁ h₂).2 ?_⟩
  refine ⟨C, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact hbound z t ht

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_completed_entropy_bound))

end DifferentialGeometry.PDE.RicciFlow
end

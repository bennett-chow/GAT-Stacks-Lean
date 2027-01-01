/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of weak currents and coefficient tests.
-/
import ChartComplement
import GivenSolution

/-! # Weak attainment of the prescribed current in regular charts

Use smooth complementary forms supported inside each coordinate
domain. Each integral uses the top coefficient in the same frame and
the same Haar measure. The pullback is needed only on the test domain.
-/

noncomputable section

open Bundle Manifold ComplexManifold Set Filter MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology
open FCapacityPotentialRicciFlowProof ComplexManifold.PotentialCurrent

namespace MMPCheck

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {V : Type*} [TopologicalSpace V] [ChartedSpace E V] [IsManifold 𝓘(ℂ, E) ∞ V]
    {m : ℕ}
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
private local instance : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)
local notation "IC" => 𝓘(ℂ, E)

/-- The coefficient of the pullback of a smooth two-form at a chart point. -/
def chartTwoForm (A : DifferentialForm II V 2) (ψ : E → V) (z : E) :
    E [⋀^Fin 2]→L[ℝ] ℝ :=
  (A (ψ z)).compContinuousLinearMap (mfderiv II II ψ z)

/-- Weak convergence in holomorphic parameters against arbitrary smooth
complementary forms with compact support. Both integrals defining the
initial current use the same frame as the moving forms. -/
def ChartCurrentTests (b : Module.Basis (Fin (m + 2)) ℝ E)
    (ωₜ : ℝ → DifferentialForm II V 2) (A : DifferentialForm II V 2) (u : V → ℝ) : Prop :=
  ∀ (D : Set E) (ψ : E → V), IsOpen D → InjOn ψ D →
    (∀ z ∈ D, ContMDiffAt IC IC ∞ ψ z ∧ Function.Injective (mfderiv II II ψ z)) →
    ∀ (K : Set E), IsCompact K → K ⊆ D →
    ∀ τ : Form E E m, VanishesOff τ K →
    Tendsto (fun t => ∫ z, chartWedge b (chartTwoForm (ωₜ t) ψ z) (τ z) ∂modelHaar)
      (𝓝[>] 0) (𝓝 ((∫ z, chartWedge b (chartTwoForm A ψ z) (τ z) ∂modelHaar) +
        ∫ z, u (ψ z) * formDdc jPullbackSmooth τ z b ∂modelHaar))

/-- One compactly supported test form suffices for each ordered pair of
constant vectors and scalar test. This direction needs no partition of unity. -/
theorem initial_forms_of_chart_currents (b : Module.Basis (Fin (m + 2)) ℝ E)
    {ωₜ : ℝ → DifferentialForm II V 2} {A : DifferentialForm II V 2} {u : V → ℝ}
    (hc : ChartCurrentTests b ωₜ A u) : WeakInitialForms ωₜ A u := by
  intro D ψ ho hi hψ v w η hη hk hs
  obtain ⟨τ, ht, hL, hP⟩ := chart_complement b v w η hη
  have h := hc D ψ ho hi hψ (tsupport η) hk hs τ ht
  have he (C : DifferentialForm II V 2) (z : E) :
      chartWedge b (chartTwoForm C ψ z) (τ z) = currentComponent C ψ v w z * η z := by
    rw [hL]
    apply congrArg (· * η z)
    apply congrArg (C (ψ z))
    funext i
    fin_cases i <;> rfl
  simp only [he, hP] at h
  exact h

end MMPCheck
end

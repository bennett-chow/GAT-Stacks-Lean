/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison with the current on the entire regular locus.
-/
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.ConvergenceRestriction
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.FormDdcBound

/-! # Restricting a weak initial current to a chart

Use the global test forms and the potential current of the prescribed
initial data on the regular manifold. Compact support in one chart
gives local formulas on both sides of the convergence assertion.
-/

noncomputable section
open Set Filter MeasureTheory Bundle IsManifold Manifold
open ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff Topology

namespace MMPCheck

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace V] [ChartedSpace E V] [IsManifold 𝓘(ℂ, E) ∞ V]
    {m n : ℕ}
attribute [local instance] ComplexManifold.realIsManifold
private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)
local notation "IC" => 𝓘(ℂ, E)

variable [FiniteDimensional ℂ E] [T2Space V] [SecondCountableTopology V]

/-- A bounded upper semicontinuous initial potential is locally integrable
for the measure of any smooth reference metric. -/
theorem initial_physical_integrable (g : SmoothRiemannianMetric II V) {u : V → ℝ}
    (hu : UpperSemicontinuous u) (hb : ∃ L, ∀ x, |u x| ≤ L) : IsPhysicalL1Loc g u := by
  obtain ⟨L, hL⟩ := hb
  have hc := isPhysicalL1Loc_of_continuous g (continuous_const (y := L))
  apply LocallyIntegrable.mono hc hu.measurable.aestronglyMeasurable
  exact Eventually.of_forall fun x => (hL x).trans (le_abs_self L)

/-- Weak attainment of the potential current on the regular manifold
against all global smooth compactly supported real test forms. -/
def RegularCurrentTests (b : Module.Basis (Fin (n * 2)) ℝ E) (hm : m + 2 = n * 2)
    (ωₜ : ℝ → Form E V 2) (A : Form E V 2) (u : V → ℝ) : Prop :=
  ∀ σ : TestForm E V m,
    Tendsto (fun s => topIntegral b (castForm (by omega) (wedge (ωₜ s) σ.val)))
      (𝓝[>] 0) (𝓝 (currentValue jPullbackSmooth b hm A u σ.val))

/-- Compute all three pairings in a single chart. -/
theorem regular_current_local (b : Module.Basis (Fin (n * 2)) ℝ E) (hm : m + 2 = n * 2)
    (g : SmoothRiemannianMetric II V) {ωₜ : ℝ → Form E V 2} {A : Form E V 2} {u : V → ℝ}
    (hu : UpperSemicontinuous u) (hb : ∃ L, ∀ x, |u x| ≤ L)
    (hw : RegularCurrentTests b hm ωₜ A u)
    {c : OpenPartialHomeomorph V E} (hc : c ∈ maximalAtlas IC ∞ V)
    {K : Set V} (hK : IsCompact K) (hs : K ⊆ c.source)
    {σ : Form E V m} (hσ : VanishesOff σ K) :
    Tendsto (fun s => chartTopIntegral c b (castForm (by omega) (wedge (ωₜ s) σ)))
      (𝓝[>] 0) (𝓝 (chartTopIntegral c b (castForm (by omega) (wedge A σ)) +
        weightedChartIntegral c b u (castForm hm (formDdc jPullbackSmooth σ)))) := by
  let : LocallyCompactSpace V := Manifold.locallyCompact_of_finiteDimensional IC
  have h := hw ⟨σ, K, hK, hσ⟩
  have hφ := initial_physical_integrable g hu hb
  rw [output5a_clause jPullbackSmooth b hm g A hφ c hc σ K hK hs hσ] at h
  apply h.congr'
  exact Eventually.of_forall fun s =>
    topIntegral_eq_chartTopIntegral hc b _ hK hs
      (vanishesOff_castForm _ (vanishesOff_wedge_right (ωₜ s) hσ))

end MMPCheck
end

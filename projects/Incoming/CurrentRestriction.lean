/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted restriction of the prescribed global current.
-/
import ChartPairing
import RegularParameters
import ExtendTest

/-! # Weak convergence on the regular manifold gives the local tests

The parametrization is the inverse of a chart. Extend the complementary
form by zero and compute the three global integrals in this chart. A
single positive factor accounts for the normalization of Haar measure.
-/

noncomputable section
open Set Filter MeasureTheory Bundle IsManifold Manifold
open ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.DifferentialForm
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

namespace MMPCheck

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace V] [ChartedSpace E V] [IsManifold 𝓘(ℂ, E) ∞ V] {n m : ℕ}
    [T2Space V] [SecondCountableTopology V]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)

/-- Restriction uses only tests supported in a single regular chart. -/
theorem regular_current_charts (b : Module.Basis (Fin (n * 2)) ℝ E) (hm : m + 2 = n * 2)
    (g : SmoothRiemannianMetric II V) {ωₜ : ℝ → Form E V 2} {A : Form E V 2} {u : V → ℝ}
    (hu : UpperSemicontinuous u) (hb : ∃ L, ∀ x, |u x| ≤ L)
    (hw : RegularCurrentTests b hm ωₜ A u) :
    ChartCurrentTests (b.reindex (finCongr hm).symm) ωₜ A u := by
  intro D ψ ho hi hψ
  obtain ⟨c, hc, rfl, rfl⟩ := regular_parameters ho hi hψ
  intro K hK hs τ hτ
  obtain ⟨σ, hσ, he⟩ := extend_test_chart hc τ hK hs hτ
  have hk := hK.image_of_continuousOn (c.symm.continuousOn.mono hs)
  have hs' : c.symm '' K ⊆ c.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact c.map_target (hs hz)
  have hl := regular_current_local b hm g hu hb hw hc hk hs' hσ
  let B := b.reindex (finCongr hm).symm
  let r := |B.det (modelBasisFin B)|
  have hr : r ≠ 0 := (chart_frame_factor_pos B).ne'
  let L := fun C : Form E V 2 =>
    ∫ z, chartWedge B (chartTwoForm C c.symm z) (τ z) ∂modelHaar
  let P := ∫ z, u (c.symm z) * formDdc jPullbackSmooth τ z B ∂modelHaar
  have hL (C : Form E V 2) :
      chartTopIntegral c b (castForm (by omega) (wedge C σ)) = r * L C :=
    (chartTopIntegral_cast_wedge hm c b C σ).trans (chart_pair_form B hs hτ he C)
  have hP : weightedChartIntegral c b u (castForm hm (formDdc jPullbackSmooth σ)) = r * P :=
    (weightedChartIntegral_cast hm c b u _).trans (chart_pair_potential B hc hK hs hτ he u)
  rw [hL A, hP, ← mul_add] at hl
  have hh : Tendsto (fun s => r * L (ωₜ s)) (𝓝[>] 0) (𝓝 (r * (L A + P))) :=
    hl.congr' (Eventually.of_forall fun s => hL (ωₜ s))
  simpa only [inv_mul_cancel_left₀ hr] using hh.const_mul r⁻¹

end MMPCheck
end

/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted identification of the initial current in the regular atlases.
-/
import AtlasTestIntegral

/-! # The two terms of the initial current under a change of atlas -/

noncomputable section

open Bundle Manifold ComplexManifold ComplexManifold.PotentialCurrent Set MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.DifferentialForm DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold

universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {V U : Type u} [TopologicalSpace V] [TopologicalSpace U]
    [ChartedSpace E V] [ChartedSpace E U]
    [IsManifold 𝓘(ℂ, E) ∞ V] [IsManifold 𝓘(ℂ, E) ∞ U]

local notation "II" => 𝓘(ℝ, E)
local notation "IC" => 𝓘(ℂ, E)

private local instance : MeasurableSpace V := borel V
private local instance : MeasurableSpace U := borel U
private local instance : BorelSpace V := ⟨rfl⟩
private local instance : BorelSpace U := ⟨rfl⟩
variable [T2Space V] [T2Space U] [SigmaCompactSpace V] [SigmaCompactSpace U]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

variable {m n : ℕ}

/-- Pullback of a smooth two-form preserves its pairing with each
compactly supported complementary form. -/
theorem atlas_wedge_test (b : V ≃ₘ⟮II, II⟯ U) (hb : ContMDiff IC IC ∞ b)
    (g : SmoothRiemannianMetric II U)
    (e : Module.Basis (Fin (n * 2)) ℝ E) (hm : 2 + m = n * 2)
    (A : Form E U 2) (η : Form E U m) (hη : IsTestForm η) :
    topIntegral e (castForm hm (wedge (pullback b b.contMDiff A) (pullback b b.contMDiff η))) =
      topIntegral e (castForm hm (wedge A η)) := by
  obtain ⟨K, hK, hk⟩ := hη
  rw [← pullback_wedge, atlas_cast_form]
  exact atlas_top_test b hb g e _ ⟨K, hK, vanishesOff_castForm _ (vanishesOff_wedge_right A hk)⟩

/-- The initial current is evaluated by putting both derivatives on
the test form. The weight is exactly the original potential composed
with the fixed change of atlas. -/
theorem atlas_current_pairing (b : V ≃ₘ⟮II, II⟯ U) (hb : ContMDiff IC IC ∞ b)
    (g : SmoothRiemannianMetric II U) {u : U → ℝ}
    (hu : UpperSemicontinuous u) (hl : ∃ L, ∀ y, |u y| ≤ L)
    (e : Module.Basis (Fin (n * 2)) ℝ E) (hm : m + 2 = n * 2)
    (A : Form E U 2) (η : Form E U m) (hη : IsTestForm η) :
    currentValue jPullbackSmooth e hm (pullback b b.contMDiff A) (u ∘ b)
      (pullback b b.contMDiff η) = currentValue jPullbackSmooth e hm A u η := by
  let : SecondCountableTopology V := ChartedSpace.secondCountable_of_sigmaCompact E V
  let : SecondCountableTopology U := ChartedSpace.secondCountable_of_sigmaCompact E U
  unfold currentValue
  rw [atlas_wedge_test b hb g e _ A η hη, atlas_test_hessian b hb, atlas_cast_form]
  obtain ⟨K, hK, hk⟩ := hη
  rw [atlas_weighted_test b hb g hu hl e _
    ⟨K, hK, vanishesOff_castForm_formDdc jPullbackSmooth hm hK hk⟩]

end MMPCheck
end

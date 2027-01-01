/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted identification of the initial current in the regular atlases.
-/
import AtlasCurrentPairing

/-! # Transport of the full initial current on the regular manifold -/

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

open Filter

/-- Test the original convergence with the inverse pullback of the
requested form. No partition or restriction of its support is needed.
The assumptions on the varying forms are confined to proper times. -/
theorem atlas_initial_current (b : V ≃ₘ⟮II, II⟯ U) (hb : ContMDiff IC IC ∞ b)
    (g : SmoothRiemannianMetric II U) {u : U → ℝ}
    (hu : UpperSemicontinuous u) (hl : ∃ L, ∀ y, |u y| ≤ L)
    {n m : ℕ} (e : Module.Basis (Fin (n * 2)) ℝ E) (hm : m + 2 = n * 2)
    {A : Form E U 2} {C : Form E V 2} (ha : C = pullback b b.contMDiff A)
    {F : ℝ → Form E U 2} {G : ℝ → Form E V 2}
    (hf : ∀ᶠ s in 𝓝[>] (0 : ℝ), G s = pullback b b.contMDiff (F s))
    (hw : let : SecondCountableTopology U := ChartedSpace.secondCountable_of_sigmaCompact E U
          RegularCurrentTests e hm F A u) :
    let : SecondCountableTopology V := ChartedSpace.secondCountable_of_sigmaCompact E V
    RegularCurrentTests e hm G C (u ∘ b) := by
  let : SecondCountableTopology V := ChartedSpace.secondCountable_of_sigmaCompact E V
  let : SecondCountableTopology U := ChartedSpace.secondCountable_of_sigmaCompact E U
  intro _ σ
  let η := pullback b.symm b.symm.contMDiff σ.val
  have hη : IsTestForm η := atlas_test_support b.symm σ.property
  have he : pullback b b.contMDiff η = σ.val := by
    unfold η
    simp only [← pullback_comp, show (b.symm : U → V) ∘ b = id from funext b.symm_apply_apply,
      pullback_id]
  have h := hw ⟨η, hη⟩
  rw [ha, ← he, atlas_current_pairing b hb g hu hl e hm A η hη]
  apply h.congr'
  filter_upwards [hf] with s hs
  rw [hs]
  exact (atlas_wedge_test b hb g e (by omega) (F s) η hη).symm

end MMPCheck
end

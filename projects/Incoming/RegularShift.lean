/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted change of representative for the global initial current.
-/
import RegularCurrent

/-! # The weak initial current under a smooth change of background -/

noncomputable section
open MeasureTheory Bundle IsManifold Manifold
open ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open scoped Manifold ContDiff

namespace MMPCheck

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace V] [ChartedSpace E V] [IsManifold 𝓘(ℂ, E) ∞ V]
    [FiniteDimensional ℂ E] [T2Space V] [SecondCountableTopology V] {m n : ℕ}
attribute [local instance] ComplexManifold.realIsManifold
private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)
local notation "J" => canonicalRealTangentJ (E := E) (M := V)

/-- Adding the complex Hessian of a smooth function to the background
and subtracting the function from the initial potential preserves every
weak initial test on the regular manifold. -/
theorem regular_shift {A A' : Form E V 2} {ωₜ : ℝ → Form E V 2} {u : V → ℝ}
    (g : SmoothRiemannianMetric II V) (a : C^∞⟮II, V; ℝ⟯)
    (hA : A = A' + manifoldDdc J a a.contMDiff)
    (hu : UpperSemicontinuous u) (hb : ∃ L, ∀ x, |u x| ≤ L)
    {b : Module.Basis (Fin (n * 2)) ℝ E} {hm : m + 2 = n * 2}
    (hw : RegularCurrentTests b hm ωₜ A' u) :
    RegularCurrentTests b hm ωₜ A (fun x => u x - a x) := by
  have ha : IsPhysicalL1Loc g a := isPhysicalL1Loc_of_continuous g a.contMDiff.continuous
  have hd : IsPhysicalL1Loc g (fun x => u x - a x) :=
    LocallyIntegrable.sub (initial_physical_integrable g hu hb) ha
  intro σ
  obtain ⟨K, hK, hs⟩ := σ.property
  have ht : IsTestForm (castForm hm (formDdc jPullbackSmooth σ.val)) :=
    ⟨K, hK, vanishesOff_castForm_formDdc jPullbackSmooth hm hK hs⟩
  have hadd := weightedTopIntegral_add_weight g b ha hd ht
  rw [show (fun x => a x + (u x - a x)) = u by
    funext x
    rw [add_comm, sub_add_cancel]] at hadd
  have he : currentValue jPullbackSmooth b hm A (fun x => u x - a x) σ.val =
      currentValue jPullbackSmooth b hm A' u σ.val := by
    unfold currentValue
    rw [hA, ← output2c_clause jPullbackSmooth b hm A' a a.contMDiff σ.val σ.property, hadd]
    exact add_assoc _ _ _
  rw [he]
  exact hw σ

end MMPCheck
end

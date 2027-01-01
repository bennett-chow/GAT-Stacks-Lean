/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import HeightComparison

/-! # Changing the factors of the mixed measure by compact Stokes -/

noncomputable section

open Set Filter MeasureTheory DifferentialGeometry ComplexManifold
open DifferentialGeometry.DifferentialForm (exteriorDerivative wedge)
open DifferentialGeometry.ComplexDifferential
open ComplexManifold.PotentialCurrent
open scoped ContDiff Manifold Topology NNReal ENNReal

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
    [MeasurableSpace X] [BorelSpace X] [T2Space X] [SecondCountableTopology X] [CompactSpace X]

local notation "I" => 𝓘(ℝ, E)

/-- Test on the whole resolution at each positive smoothing scale.
The differentiated test costs a bounded amount per changed factor
before division by the height. -/
theorem compact_mixed_weight {n d : ℕ} (h : 2 + 2 * d = n * 2)
    (b : Module.Basis (Fin (n * 2)) ℝ E)
    (t : C^∞⟮I, X; ℝ⟯) (δ : ℕ → ℝ) (ν : Measure X) [IsFiniteMeasure ν]
    (P : ℕ → ℕ → Measure X) : CompactMixedWeight h b t δ ν P := by
  intro ht null hd small fin C M R base hM u hu slots
  refine mixed_weight t δ ν P d t.contMDiff.continuous.measurable ht null hd small fin C
    (2 * M * R) base ?_
  intro j i hi
  obtain ⟨T, l, r, closed, real, fl, fr, mass, change, density⟩ := slots j i hi
  have reg (a : ℝ) (ha : 0 < a) : ContMDiff I 𝓘(ℝ) ∞ (fun x => Real.log (a + t x)) := by
    have ca : ContMDiff I 𝓘(ℝ) ∞ (fun x => a + t x) := contMDiff_const.add t.contMDiff
    exact fun x => (Real.contDiffAt_log.mpr
      (add_pos_of_pos_of_nonneg ha (ht x)).ne').contMDiffAt.comp x (ca x)
  let ψ : C^∞⟮I, X; ℝ⟯ :=
    ⟨fun x => sectionHeight (δ j) (t x), (reg 1 one_pos).sub (reg _ (hd j).1)⟩
  refine (change ψ).trans_le ?_
  exact (le_abs_self _).trans (stokes_cutoff_error h b (u j) ψ T closed real l r
    (density ψ (fun _ => rfl)) hM (hu j) mass)

end MMPCheck.Projective
end

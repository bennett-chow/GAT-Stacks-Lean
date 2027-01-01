/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.FiniteMeasure

/-!
# Gluing local measures by compactly supported tests

Compatibility is required only for tests supported inside an exhaustion set.
Boundary masses of the separate finite measures need not agree. The result is
a regular measure, finite on compact sets, with the prescribed local tests.
-/
open Set MeasureTheory
open scoped CompactlySupported
noncomputable section
namespace MeasureTheory
variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- Compatible finite local measures on a compact-cofinal exhaustion determine
one regular measure through their interior compactly supported tests. -/
theorem exists_regular_measure_of_compatible_local_tests
    (U : ℕ → Set X) (hU : Monotone U)
    (hcover : ∀ K : Set X, IsCompact K → ∃ j, K ⊆ U j)
    (μ : ℕ → FiniteMeasure X)
    (hcompat : ∀ i j, i ≤ j → ∀ f : C_c(X, ℝ), tsupport f ⊆ U i →
      (∫ x, f x ∂(μ i : Measure X)) = ∫ x, f x ∂(μ j : Measure X)) :
    ∃ ν : Measure X, ν.Regular ∧ IsFiniteMeasureOnCompacts ν ∧
      ∀ j (f : C_c(X, ℝ)), tsupport f ⊆ U j →
        (∫ x, f x ∂ν) = ∫ x, f x ∂(μ j : Measure X) := by
  let index (f : C_c(X, ℝ)) : ℕ := (hcover (tsupport f) f.hasCompactSupport).choose
  have hi (f : C_c(X, ℝ)) : tsupport f ⊆ U (index f) :=
    (hcover (tsupport f) f.hasCompactSupport).choose_spec
  let I (f : C_c(X, ℝ)) : ℝ := ∫ x, f x ∂(μ (index f) : Measure X)
  have hI (j : ℕ) (f : C_c(X, ℝ)) (hf : tsupport f ⊆ U j) :
      I f = ∫ x, f x ∂(μ j : Measure X) := by
    exact (hcompat (index f) (max (index f) j) (le_max_left _ _) f (hi f)).trans
      (hcompat j (max (index f) j) (le_max_right _ _) f hf).symm
  have hcommon (f g : C_c(X, ℝ)) : ∃ j, tsupport f ⊆ U j ∧ tsupport g ⊆ U j := by
    refine ⟨max (index f) (index g), (hi f).trans (hU (le_max_left _ _)),
      (hi g).trans (hU (le_max_right _ _))⟩
  let Λ : C_c(X, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := I
      map_add' := by
        intro f g
        obtain ⟨j, hf, hg⟩ := hcommon f g
        have hfg : tsupport (f + g) ⊆ U j :=
          (tsupport_add f g).trans (union_subset hf hg)
        rw [hI j (f + g) hfg, hI j f hf, hI j g hg]
        exact integral_add f.integrable g.integrable
      map_smul' := by
        intro c f
        have hcf : tsupport (c • f) ⊆ U (index f) :=
          (tsupport_smul_subset_right (fun _ : X => c) f).trans (hi f)
        rw [hI (index f) (c • f) hcf, hI (index f) f (hi f)]
        exact integral_smul c f
      monotone' := by
        intro f g hfg
        obtain ⟨j, hf, hg⟩ := hcommon f g
        rw [hI j f hf, hI j g hg]
        exact integral_mono f.integrable g.integrable hfg }
  refine ⟨RealRMK.rieszMeasure Λ, inferInstance, inferInstance, ?_⟩
  intro j f hf
  exact (RealRMK.integral_rieszMeasure Λ f).trans (hI j f hf)
end MeasureTheory

/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.MeasureTheory.Measure.LocalMass
import Mathlib.MeasureTheory.Measure.Real

/-! # A lower bound for the mass of a mixture

Keep one nonnegative term of the mixed expansion on each of two
complementary regions. The missing mass is controlled by the fixed
total, even if the functions approach the edge of the class.
-/

open MeasureTheory Set

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X]

/-- Mixing two admissible potentials with weight t retains at least
the unmixed term of degree d in the first potential. -/
def HasMixingMass (P : Set (X → ℝ)) (m : (X → ℝ) → Measure X) (d : ℕ) : Prop :=
  ∀ u ∈ P, ∀ v ∈ P, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    (fun x => (1 - t) * u x + t * v x) ∈ P ∧
      ∀ S : Set X, MeasurableSet S →
        (1 - t) ^ d * (m u).real S ≤ (m (fun x => (1 - t) * u x + t * v x)).real S

variable [TopologicalSpace X] [OpensMeasurableSpace X] {P : Set (X → ℝ)}
  {m : (X → ℝ) → Measure X} {d : ℕ} {K G : Set X} {u v a b : X → ℝ}

/-- If two admissible potentials cross between K and G, charge their
masses on K and the complement of G to the same total. -/
theorem IsLocalFixedMass.crossing_budget (h : IsLocalFixedMass P m)
    (hu : u ∈ P) (hv : v ∈ P) (hg : MeasurableSet G)
    (inside : ∀ x ∈ K, v x < u x) (outside : ∀ x ∉ G, u x ≤ v x) :
    (m u).real K + (m v).real Gᶜ ≤ (m v).real univ := by
  have : IsFiniteMeasure (m v) := ⟨lt_top_iff_ne_top.mpr (h.finite v hv)⟩
  have sub : {x | v x < u x} ⊆ G := fun x hx => by
    by_contra out
    exact (outside x out).not_gt hx
  have cmp : m u K ≤ m v G :=
    (measure_mono (show K ⊆ {x | v x < u x} from fun x => inside x)).trans
      ((h.measure_lt_le hu hv).trans (measure_mono sub))
  exact (add_le_add_left (ENNReal.toReal_mono (measure_ne_top _ _) cmp) _).trans
    (measureReal_add_measureReal_compl hg).le

/-- A crossing for the perturbed potentials controls the original
measures on the two separated regions. -/
theorem IsLocalFixedMass.mixed_budget (h : IsLocalFixedMass P m)
    (mix : HasMixingMass P m d) (hu : u ∈ P) (hv : v ∈ P) (ha : a ∈ P) (hb : b ∈ P)
    {t : ℝ} (ht : 0 ≤ t) (one : t ≤ 1) (hk : MeasurableSet K) (hg : MeasurableSet G)
    (inside : ∀ x ∈ K, (1 - t) * v x + t * b x < (1 - t) * u x + t * a x)
    (outside : ∀ x ∉ G, (1 - t) * u x + t * a x ≤ (1 - t) * v x + t * b x) :
    (1 - t) ^ d * ((m u).real K + (m v).real Gᶜ) ≤ (m u).real univ := by
  obtain ⟨pu, lu⟩ := mix u hu a ha t ht one
  obtain ⟨pv, lv⟩ := mix v hv b hb t ht one
  rw [mul_add]
  refine (add_le_add (lu K hk) (lv Gᶜ hg.compl)).trans
    ((h.crossing_budget pu pv hg inside outside).trans ?_)
  exact (congrArg ENNReal.toReal (h.mass _ pv u hu)).le

end MeasureTheory

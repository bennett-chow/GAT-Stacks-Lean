/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.TorusLocalProjection

/-! # Disjoint actual antipodal quotient neighbourhoods of the singular torus points -/

public section
noncomputable section

open Set Topology Metric

namespace Smoothability.Kummer

theorem torusFixedPoint_two_nsmul (i : TorusFixedIndex) : 2 • torusFixedPoint i = 0 := by
  rw [two_smul]
  exact neg_eq_iff_add_eq_zero.mp (torusFixedPoint_fixed i)

private theorem two_nsmul_mem_half_ball {z : ℂ × ℂ} (hz : ‖z‖ < 1 / 4) :
    2 • z ∈ ball 0 (1 / 2) := by
  rw [mem_ball, dist_zero_right]
  calc
    ‖2 • z‖ ≤ ‖z‖ + ‖z‖ := by simpa only [two_smul] using norm_add_le z z
    _ < 1 / 2 := by linarith

private theorem fixed_translate_eq_iff (i j : TorusFixedIndex) {z w : ℂ × ℂ}
    (hz : ‖z‖ < 1 / 4) (hw : ‖w‖ < 1 / 4)
    (h : torusFixedPoint i + torusProjection z = torusFixedPoint j + torusProjection w) :
    i = j ∧ z = w := by
  have htwo := congrArg (fun x : Torus => (2 : ℕ) • x) h
  simp only [nsmul_add, torusFixedPoint_two_nsmul, zero_add, ← map_nsmul] at htwo
  have hzw : z = w := nsmul_right_injective (by decide : (2 : ℕ) ≠ 0)
    (torusProjection_injOn_ball (two_nsmul_mem_half_ball hz)
      (two_nsmul_mem_half_ball hw) htwo)
  refine ⟨torusFixedPoint_injective ?_, hzw⟩
  rw [hzw] at h
  exact add_right_cancel h

/-- On quarter-unit quotient balls, equality of images forces both the same
singular centre and the same antipodal orbit. Thus the sixteen charts are disjoint. -/
theorem localTorusQuotientMap_eq_iff (i j : TorusFixedIndex) {x y : AntipodalQuotient}
    (hx : antipodalNorm x < 1 / 4) (hy : antipodalNorm y < 1 / 4) :
    localTorusQuotientMap i x = localTorusQuotientMap j y ↔ i = j ∧ x = y := by
  induction x using Quotient.inductionOn with
  | h z =>
    induction y using Quotient.inductionOn with
    | h w =>
      change ‖z‖ < 1 / 4 at hx
      change ‖w‖ < 1 / 4 at hy
      constructor
      · intro h
        rcases (torusQuotientMk_eq_iff _ _).mp h with h | h
        · obtain ⟨hij, hzw⟩ := fixed_translate_eq_iff i j hx hy h
          exact ⟨hij, congrArg (Quotient.mk _) hzw⟩
        · have hn : ‖-w‖ < 1 / 4 := by simpa only [norm_neg] using hy
          have he : torusFixedPoint i + torusProjection z =
              torusFixedPoint j + torusProjection (-w) := by
            simpa only [neg_add, torusFixedPoint_fixed, map_neg] using h
          obtain ⟨hij, hzw⟩ := fixed_translate_eq_iff i j hx hn he
          exact ⟨hij, Quotient.sound ((antipodal_orbitRel_iff z w).mpr (Or.inr hzw))⟩
      · rintro ⟨rfl, h⟩
        exact congrArg (localTorusQuotientMap i) h

/-- The standard small quotient ball used in each singular chart. -/
abbrev SingularModelBall := antipodalBall (1 / 4)

theorem antipodalVertex_mem_singularModelBall : antipodalVertex ∈ SingularModelBall := by
  change antipodalNorm antipodalVertex < 1 / 4
  rw [antipodalNorm_vertex]
  norm_num

/-- The actual singular chart into the full torus quotient. -/
@[expose] def singularChart (i : TorusFixedIndex) : C(SingularModelBall, TorusQuotient) :=
  (localTorusQuotientMap i).comp ⟨Subtype.val, continuous_subtype_val⟩

theorem isOpenEmbedding_singularChart (i : TorusFixedIndex) : IsOpenEmbedding (singularChart i) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap (singularChart i).continuous
    (fun x y h => Subtype.ext ((localTorusQuotientMap_eq_iff i i x.property y.property).mp h).2)
    ((isOpenMap_localTorusQuotientMap i).comp SingularModelBall.isOpen.isOpenMap_subtype_val)

/-- Distinct singular neighbourhoods are actually disjoint subsets of the quotient. -/
theorem singularChart_ranges_disjoint {i j : TorusFixedIndex} (hij : i ≠ j) :
    Disjoint (range (singularChart i)) (range (singularChart j)) := by
  rw [disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  exact hij ((localTorusQuotientMap_eq_iff i j x.property y.property).mp hy.symm).1

@[simp]
theorem singularChart_vertex (i : TorusFixedIndex) :
    singularChart i ⟨antipodalVertex, antipodalVertex_mem_singularModelBall⟩ =
      torusSingularPoint i := localTorusQuotientMap_vertex i

end Smoothability.Kummer

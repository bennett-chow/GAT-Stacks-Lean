/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.TorusCarrier
public import Mathlib.SetTheory.Cardinal.Finite

/-! # The sixteen actual fixed points of the torus sign involution -/

public section
noncomputable section

open Set

namespace Smoothability.Kummer

/-- The two half-period points of the original real circle. -/
@[expose] def periodFixedPoint (i : Fin 2) : PeriodCircle := ((i.1 : ℝ) / 2 : ℝ)

theorem period_neg_eq_self_iff (x : PeriodCircle) : -x = x ↔ 2 • x = 0 := by
  rw [neg_eq_iff_add_eq_zero, two_smul]

theorem periodFixedPoint_fixed (i : Fin 2) : -periodFixedPoint i = periodFixedPoint i := by
  apply (period_neg_eq_self_iff _).mpr
  apply (AddCircle.nsmul_eq_zero_iff (p := (1 : ℝ)) (n := 2) (by omega)).mpr
  exact ⟨i.1, i.2, by simp [periodFixedPoint]⟩

theorem periodFixedPoint_injective : Function.Injective periodFixedPoint := by
  intro i j h
  have hi : (i.1 : ℝ) / 2 ∈ Ico 0 (0 + 1) := by
    constructor
    · positivity
    · have hi : (i.1 : ℝ) < 2 := by exact_mod_cast i.2
      linarith
  have hj : (j.1 : ℝ) / 2 ∈ Ico 0 (0 + 1) := by
    constructor
    · positivity
    · have hj : (j.1 : ℝ) < 2 := by exact_mod_cast j.2
      linarith
  have he := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) hi hj).mp h
  apply Fin.ext
  have hv : (i.1 : ℝ) = j.1 := by linarith
  exact_mod_cast hv

theorem exists_periodFixedPoint (x : PeriodCircle) (hx : -x = x) :
    ∃ i : Fin 2, periodFixedPoint i = x := by
  obtain ⟨m, hm, he⟩ := (AddCircle.nsmul_eq_zero_iff
    (p := (1 : ℝ)) (n := 2) (by omega)).mp ((period_neg_eq_self_iff x).mp hx)
  exact ⟨⟨m, hm⟩, by simpa [periodFixedPoint] using he⟩

/-- The indices enumerate half-periods in the four actual circle coordinates. -/
abbrev TorusFixedIndex := (Fin 2 × Fin 2) × (Fin 2 × Fin 2)

@[expose] def torusFixedPoint (i : TorusFixedIndex) : Torus :=
  ((periodFixedPoint i.1.1, periodFixedPoint i.1.2),
    (periodFixedPoint i.2.1, periodFixedPoint i.2.2))

theorem torusFixedPoint_fixed (i : TorusFixedIndex) : -torusFixedPoint i = torusFixedPoint i :=
  Prod.ext (Prod.ext (periodFixedPoint_fixed _) (periodFixedPoint_fixed _))
    (Prod.ext (periodFixedPoint_fixed _) (periodFixedPoint_fixed _))

theorem torusFixedPoint_injective : Function.Injective torusFixedPoint := by
  intro i j h
  exact Prod.ext
    (Prod.ext (periodFixedPoint_injective (congrArg (fun x : Torus => x.1.1) h))
      (periodFixedPoint_injective (congrArg (fun x : Torus => x.1.2) h)))
    (Prod.ext (periodFixedPoint_injective (congrArg (fun x : Torus => x.2.1) h))
      (periodFixedPoint_injective (congrArg (fun x : Torus => x.2.2) h)))

theorem exists_torusFixedPoint (x : Torus) (hx : -x = x) :
    ∃ i : TorusFixedIndex, torusFixedPoint i = x := by
  obtain ⟨a, ha⟩ := exists_periodFixedPoint x.1.1 (congrArg (fun x : Torus => x.1.1) hx)
  obtain ⟨b, hb⟩ := exists_periodFixedPoint x.1.2 (congrArg (fun x : Torus => x.1.2) hx)
  obtain ⟨c, hc⟩ := exists_periodFixedPoint x.2.1 (congrArg (fun x : Torus => x.2.1) hx)
  obtain ⟨d, hd⟩ := exists_periodFixedPoint x.2.2 (congrArg (fun x : Torus => x.2.2) hx)
  exact ⟨((a, b), (c, d)), Prod.ext (Prod.ext ha hb) (Prod.ext hc hd)⟩

/-- Enumeration of the fixed locus is bijective, rather than merely a list of
sixteen candidate points. -/
@[expose] def torusFixedEquiv : TorusFixedIndex ≃ {x : Torus // -x = x} :=
  Equiv.ofBijective (fun i => ⟨torusFixedPoint i, torusFixedPoint_fixed i⟩)
    ⟨fun i j h => torusFixedPoint_injective (congrArg Subtype.val h),
      fun x => by
        obtain ⟨i, hi⟩ := exists_torusFixedPoint x.1 x.property
        exact ⟨i, Subtype.ext hi⟩⟩

instance : Fintype {x : Torus // -x = x} := Fintype.ofEquiv TorusFixedIndex torusFixedEquiv

/-- There are exactly sixteen fixed points of the actual torus involution. -/
theorem torus_fixed_card : Fintype.card {x : Torus // -x = x} = 16 := by
  rw [← Fintype.card_congr torusFixedEquiv]
  decide

theorem torus_fixed_finite : Set.Finite {x : Torus | -x = x} := by
  apply (Set.finite_range torusFixedPoint).subset
  exact fun x hx => exists_torusFixedPoint x hx

end Smoothability.Kummer

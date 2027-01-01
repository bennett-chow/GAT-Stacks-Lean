/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The two circle directions on the orientable thickening of the Klein bottle

Use a torus of periods two and one as a two-sheeted coordinate cover at heights
s ∈ ℝ. The twist translates the first coordinate by one, reflects the second,
and reverses height. Restriction to a symmetric closed height interval gives
the compact interval bundle. -/

set_option autoImplicit false
noncomputable section

open Function Set

namespace RicciFlow.Geometrization.KleinBottleFibers

abbrev LongCircle := AddCircle (2 : ℝ)
abbrev ShortCircle := AddCircle (1 : ℝ)
abbrev Sheet := LongCircle × ShortCircle × ℝ

private instance : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
private instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

/-- One turn in x is half a turn in its period-two coordinate circle. -/
def halfTurn : LongCircle := ((1 : ℝ) : LongCircle)

private theorem halfTurn_add : halfTurn + halfTurn = 0 := by
  rw [halfTurn, ← AddCircle.coe_add]
  norm_num only [one_add_one_eq_two]
  exact AddCircle.coe_period _

theorem halfTurn_ne_zero : halfTurn ≠ 0 := by
  apply mt (AddCircle.coe_eq_zero_iff_of_mem_Ico
    (show (1 : ℝ) ∈ Ico 0 2 by constructor <;> norm_num)).mp
  norm_num

/-- The deck transformation on the double cover. -/
def twist (p : Sheet) : Sheet := (p.1 + halfTurn, -p.2.1, -p.2.2)

theorem twist_involutive : Involutive twist := by
  rintro ⟨x,y,s⟩
  simp [twist, add_assoc, halfTurn_add]

theorem twist_free (p : Sheet) : twist p ≠ p := by
  intro hp
  have : p.1 + halfTurn = p.1 + 0 := by simpa [twist] using congrArg Prod.fst hp
  exact halfTurn_ne_zero (add_left_cancel this)

def samePoint : Setoid Sheet where
  r p q := q = p ∨ q = twist p
  iseqv := {
    refl := fun _ => Or.inl rfl
    symm := by
      rintro p q (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (twist_involutive _).symm
    trans := by
      rintro p q r (rfl | rfl) (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inl (twist_involutive _)
  }

abbrev Block := Quotient samePoint

/-- The actual point of the quotient represented by a coordinate triple. -/
def point (x : LongCircle) (y : ShortCircle) (s : ℝ) : Block :=
  Quotient.mk samePoint (x,y,s)

/-- Two lifted points of the interval bundle agree precisely under an allowed deck map. -/
theorem point_eq_iff (x x' : LongCircle) (y y' : ShortCircle) (s s' : ℝ) :
    point x y s = point x' y' s' ↔
      (x' = x ∧ y' = y ∧ s' = s) ∨
      (x' = x + halfTurn ∧ y' = -y ∧ s' = -s) := by
  change (Quotient.mk samePoint (x,y,s) = Quotient.mk samePoint (x',y',s')) ↔ _
  rw [Quotient.eq]
  change ((x',y',s') = (x,y,s) ∨ (x',y',s') = twist (x,y,s)) ↔ _
  simp [twist]

/-- A positive boundary face gives one injective parametrization of the common boundary torus. -/
theorem positive_face_injective {s : ℝ} (hs : 0 < s) :
    Injective (fun p : LongCircle × ShortCircle => point p.1 p.2 s) := by
  rintro ⟨x,y⟩ ⟨x',y'⟩ h
  rcases (point_eq_iff _ _ _ _ _ _).mp h with ⟨hx,hy,_⟩ | ⟨_,_,hs'⟩
  · exact Prod.ext hx.symm hy.symm
  · linarith

/-- Translation in x commutes with the twist and acts on the quotient. -/
def translate (d : LongCircle) : Block → Block :=
  Quotient.map (fun p => (p.1 + d,p.2)) (by
    rintro p q (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (by simp [twist, add_right_comm]))

theorem translate_continuous (d : LongCircle) : Continuous (translate d) := by
  apply (isQuotientMap_quotient_mk' (s := samePoint)).continuous_iff.mpr
  change Continuous (fun p : Sheet => Quotient.mk samePoint (p.1 + d, p.2))
  exact (continuous_quotient_mk' (s := samePoint)).comp
    ((continuous_fst.add continuous_const).prodMk continuous_snd)

theorem orbit_continuous (x : LongCircle) (y : ShortCircle) (s : ℝ) :
    Continuous (fun d => translate d (point x y s)) := by
  change Continuous (fun d => Quotient.mk samePoint (x + d, (y,s)))
  exact (continuous_quotient_mk' (s := samePoint)).comp
    ((continuous_const.add continuous_id).prodMk continuous_const)

theorem translate_add (d e : LongCircle) (P : Block) :
    translate (d + e) P = translate e (translate d P) := by
  induction P using Quotient.inductionOn with
  | _ p =>
    change Quotient.mk samePoint (p.1 + (d + e),p.2) =
      Quotient.mk samePoint (p.1 + d + e,p.2)
    rw [add_assoc]

private theorem reflection_fixed (y : ShortCircle) :
    y = -y ↔ y = 0 ∨ y = ((1 / 2 : ℝ) : ShortCircle) := by
  have eq : y = -y ↔ (2 : ℕ) • y = 0 := by
    rw [two_nsmul, ← eq_neg_iff_add_eq_zero]
  rw [eq, AddCircle.nsmul_eq_zero_iff (by decide)]
  constructor
  · rintro ⟨n, hn, h⟩
    have cases : n = 0 ∨ n = 1 := by omega
    rcases cases with rfl | rfl
    · left
      simpa using h.symm
    · right
      simpa using h.symm
  · rintro (rfl | rfl)
    · exact ⟨0, by decide, by simp⟩
    · exact ⟨1, by decide, by simp⟩

/-- The full stabilizer for the second fibering. The nonidentity half turn
occurs only at height zero and at two values of the circle coordinate y. -/
theorem translate_fixed_iff (d x : LongCircle) (y : ShortCircle) (s : ℝ) :
    translate d (point x y s) = point x y s ↔
      d = 0 ∨ (d = halfTurn ∧ s = 0 ∧ (y = 0 ∨ y = ((1 / 2 : ℝ) : ShortCircle))) := by
  change point (x + d) y s = point x y s ↔ _
  rw [eq_comm, point_eq_iff]
  simp only [and_self, and_true, add_eq_left, add_right_inj, reflection_fixed]
  constructor
  · rintro (h | ⟨rfl,hy,hs⟩)
    · exact Or.inl h
    · exact Or.inr ⟨rfl, by linarith, hy⟩
  · rintro (rfl | ⟨rfl,rfl,hy⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨rfl,hy,by simp⟩

private theorem halfShort_ne_zero : ((1 / 2 : ℝ) : ShortCircle) ≠ 0 := by
  apply mt (AddCircle.coe_eq_zero_iff_of_mem_Ico
    (show (1 / 2 : ℝ) ∈ Ico 0 1 by constructor <;> norm_num)).mp
  norm_num

/-- The exceptional locus in the quotient consists of two disjoint x-orbits. -/
theorem two_exceptional_orbits :
    let A := range (fun x : LongCircle => point x 0 0)
    let B := range (fun x : LongCircle => point x ((1 / 2 : ℝ) : ShortCircle) 0)
    {p | translate halfTurn p = p} = A ∪ B ∧ Disjoint A B := by
  dsimp only
  constructor
  · ext p
    induction p using Quotient.inductionOn with
    | _ p =>
      obtain ⟨x,y,s⟩ := p
      change translate halfTurn (point x y s) = point x y s ↔ _
      constructor
      · intro h
        rcases (translate_fixed_iff _ _ _ _).mp h with hbad | ⟨_,rfl,hy⟩
        · exact (halfTurn_ne_zero hbad).elim
        · rcases hy with rfl | rfl
          · exact Or.inl ⟨x,rfl⟩
          · exact Or.inr ⟨x,rfl⟩
      · rintro (⟨u, eq⟩ | ⟨u, eq⟩)
        · change point u 0 0 = point x y s at eq
          rw [← eq]
          exact (translate_fixed_iff _ _ _ _).mpr (Or.inr ⟨rfl,rfl,Or.inl rfl⟩)
        · change point u ((1 / 2 : ℝ) : ShortCircle) 0 = point x y s at eq
          rw [← eq]
          exact (translate_fixed_iff _ _ _ _).mpr (Or.inr ⟨rfl,rfl,Or.inr rfl⟩)
  · apply Set.disjoint_left.mpr
    rintro p ⟨x,rfl⟩ ⟨u,eq⟩
    rcases (point_eq_iff _ _ _ _ _ _).mp eq.symm with ⟨_,h,_⟩ | ⟨_,h,_⟩
    · exact halfShort_ne_zero h
    · exact halfShort_ne_zero (by simpa using h)

/-- On the actual boundary quotient the two circles through a mark
intersect in exactly that one point. -/
theorem boundary_fibers_intersect {s : ℝ} (hs : 0 < s) (x : LongCircle) (y : ShortCircle) :
    range (fun v : ShortCircle => point x v s) ∩
      range (fun u : LongCircle => point u y s) = {point x y s} := by
  ext p
  constructor
  · rintro ⟨⟨v,rfl⟩,⟨u,h⟩⟩
    have eq := positive_face_injective hs (a₁ := (u,y)) (a₂ := (x,v)) h
    have : y = v := congrArg Prod.snd eq
    simp [this]
  · rintro rfl
    exact ⟨⟨y,rfl⟩,⟨x,rfl⟩⟩

#print axioms halfTurn_ne_zero
#print axioms twist_involutive
#print axioms twist_free
#print axioms point_eq_iff
#print axioms positive_face_injective
#print axioms translate_continuous
#print axioms orbit_continuous
#print axioms translate_add
#print axioms translate_fixed_iff
#print axioms two_exceptional_orbits
#print axioms boundary_fibers_intersect

end RicciFlow.Geometrization.KleinBottleFibers

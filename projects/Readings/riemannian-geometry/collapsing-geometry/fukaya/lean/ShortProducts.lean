/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Data.Set.Basic

/-! # Commuting inside a ball of motions

A motion is determined by its value on the initial frame. We keep track of
the number of steps from that frame. No global composition on motions is used.
-/

namespace RicciFlow.ShortProducts

/-- The local hypotheses, tested only within four steps of the initial frame. -/
structure Window (A Q : Type*) where
  o : Q
  act : A → Q → Q
  e : A
  rev : A → A
  c : A → A → A
  near : ℕ → Q → Prop
  here : near 0 o
  step : ∀ (a : A) {j q}, near j q → near (j + 1) (act a q)
  faithful : ∀ {a b}, act a o = act b o → a = b
  rev_rev : ∀ a, rev (rev a) = a
  unit : ∀ {j q}, near j q → j ≤ 4 → act e q = q
  undo : ∀ a {j q}, near j q → j ≤ 4 → act a (act (rev a) q) = q
  expand : ∀ x y {j q}, near j q → j ≤ 4 →
    act (c x y) q = act x (act y (act (rev x) (act (rev y) q)))
  extend : ∀ {a b w}, act a (act b o) = act w o → ∀ {j q}, near j q → j ≤ 4 →
    act a (act b q) = act w q
  tiny : ∀ a b x y, ∃ z, act (c a b) (act (c x y) o) = act z o

variable {A Q : Type*} (W : Window A Q)

/-- The product is represented inside the ball. -/
def ProdAt (x y z : A) : Prop := W.act x (W.act y W.o) = W.act z W.o

/-- The closure conditions only concern products represented inside the ball. -/
def Closed (B : A → Prop) : Prop :=
  (∀ {x}, B x → B (W.rev x)) ∧
  (∀ {x y z}, ProdAt W x y z → B x → B y → B z)

/-- Test by taking j more commutators on the left. -/
def Level : ℕ → A → Prop
  | 0, y => y = W.e
  | j + 1, y => ∀ x, Level j (W.c x y)

private theorem leftUndo (a : A) {j q} (hq : W.near j q) (hj : j ≤ 4) :
    W.act (W.rev a) (W.act a q) = q := by
  simpa only [W.rev_rev] using W.undo (W.rev a) hq hj

private theorem exchange (a b : A) {j q} (hq : W.near j q) (hj : j + 1 ≤ 4) :
    W.act (W.c a b) (W.act b q) = W.act a (W.act b (W.act (W.rev a) q)) := by
  rw [W.expand a b (W.step b hq) hj, leftUndo W b hq (Nat.le_of_succ_le hj)]

private theorem revProduct {y z w : A} (h : ProdAt W y z w) :
    W.act (W.rev w) W.o = W.act (W.rev z) (W.act (W.rev y) W.o) := by
  have hq := W.step (W.rev z) (W.step (W.rev y) W.here)
  have he : W.act w (W.act (W.rev z) (W.act (W.rev y) W.o)) = W.o := by
    rw [← W.extend h hq (by decide), W.undo z (W.step (W.rev y) W.here) (by decide),
      W.undo y W.here (by decide)]
  exact (congrArg (W.act (W.rev w)) he).symm.trans (leftUndo W w hq (by decide))

private theorem swap (x y : A) : W.rev (W.c x y) = W.c y x := by
  have he : W.act (W.c x y) (W.act (W.c y x) W.o) = W.o := by
    rw [W.expand x y (W.step (W.c y x) W.here) (by decide), W.expand y x W.here (by decide),
      leftUndo W y (W.step x (W.step (W.rev y) (W.step (W.rev x) W.here))) (by decide),
      leftUndo W x (W.step (W.rev y) (W.step (W.rev x) W.here)) (by decide),
      W.undo y (W.step (W.rev x) W.here) (by decide), W.undo x W.here (by decide)]
  apply W.faithful
  exact (congrArg (W.act (W.rev (W.c x y))) he).symm.trans
    (leftUndo W (W.c x y) (W.step (W.c y x) W.here) (by decide))

/-- Cancel on the right, using equality of the product on the next frame. -/
theorem cancel_right {x y z : A} (h : ProdAt W x y z) :
    ProdAt W z (W.rev y) x := by
  unfold ProdAt
  rw [← W.extend h (W.step (W.rev y) W.here) (by decide), W.undo y W.here (by decide)]

/-- Factor a commutator of a product through a small intermediate motion. -/
theorem short_product (x : A) {y z w : A} (h : ProdAt W y z w) :
    ∃ t, ProdAt W (W.c x y) (W.c y (W.c x z)) t ∧
      ProdAt W t (W.c x z) (W.c x w) := by
  obtain ⟨t, ht⟩ := W.tiny x y y (W.c x z)
  refine ⟨t, ht, ?_⟩
  unfold ProdAt
  rw [← W.extend ht (W.step (W.c x z) W.here) (by decide),
    exchange W y (W.c x z) W.here (by decide),
    exchange W x y (W.step (W.c x z) (W.step (W.rev y) W.here)) (by decide),
    W.expand x z (W.step (W.rev y) W.here) (by decide),
    leftUndo W x (W.step z (W.step (W.rev x) (W.step (W.rev z)
      (W.step (W.rev y) W.here)))) (by decide),
    W.expand x w W.here (by decide),
    ← W.extend h (W.step (W.rev x) (W.step (W.rev w) W.here)) (by decide), revProduct W h]

/-- Factor a commutator with an inverse. -/
theorem short_inverse (x y : A) :
    ProdAt W (W.c (W.rev y) (W.rev (W.c x y))) (W.rev (W.c x y)) (W.c x (W.rev y)) := by
  unfold ProdAt
  rw [exchange W (W.rev y) (W.rev (W.c x y)) W.here (by decide), W.rev_rev, swap W x y,
    W.expand y x (W.step y W.here) (by decide),
    leftUndo W y (W.step x (W.step (W.rev y) (W.step (W.rev x)
      (W.step y W.here)))) (by decide), W.expand x (W.rev y) W.here (by decide), W.rev_rev]

/-- The preliminary identities for the level induction. -/
private theorem revUnit : W.rev W.e = W.e := by
  apply W.faithful
  have he := W.undo W.e W.here (by decide)
  rw [W.unit (W.step (W.rev W.e) W.here) (by decide)] at he
  exact he.trans (W.unit W.here (by decide)).symm

private theorem commUnit (x : A) : W.c x W.e = W.e := by
  apply W.faithful
  rw [W.expand x W.e W.here (by decide), revUnit W,
    W.unit W.here (by decide), W.unit (W.step (W.rev x) W.here) (by decide),
    W.undo x W.here (by decide)]

private theorem commSame (x : A) : W.c x x = W.e := by
  apply W.faithful
  rw [W.expand x x W.here (by decide), W.undo x (W.step (W.rev x) W.here) (by decide),
    W.undo x W.here (by decide), W.unit W.here (by decide)]

private theorem increasing (j : ℕ) (y : A) (hy : Level W j y) : Level W (j + 1) y := by
  induction j generalizing y with
  | zero =>
    change y = W.e at hy
    subst y
    exact fun x => commUnit W x
  | succ j ih => exact fun x => ih _ (hy x)

private theorem testClosed (j : ℕ) (h : Closed W (Level W j)) (x : A) :
    Closed W (fun y => Level W j (W.c x y)) := by
  constructor
  · intro y hy
    have hi := h.1 hy
    exact h.2 (short_inverse W x y) (increasing W j _ hi (W.rev y)) hi
  · intro y z w hp hy hz
    obtain ⟨t, ht, hw⟩ := short_product W x hp
    exact h.2 hw (h.2 ht hy (increasing W j _ hz y)) hz

/-- Every level is closed under inverses and under products that stay in the ball. -/
theorem level_closed (j : ℕ) : Closed W (Level W j) := by
  induction j with
  | zero =>
    constructor
    · intro y hy
      change y = W.e at hy
      subst y
      exact revUnit W
    · intro y z w hp hy hz
      change y = W.e at hy
      change z = W.e at hz
      subst y
      subst z
      unfold ProdAt at hp
      rw [W.unit (W.step W.e W.here) (by decide)] at hp
      exact W.faithful hp.symm
  | succ j ih =>
    constructor
    · intro y hy x
      exact (testClosed W j ih x).1 (hy x)
    · intro y z w hp hy hz x
      exact (testClosed W j ih x).2 hp (hy x) (hz x)

/-- The one extra test is proper, contains the level and also contains b. -/
theorem last_test (j : ℕ) (b : A) (hb : ¬ Level W (j + 1) b) :
    Closed W (fun y => Level W j (W.c b y)) ∧
    (∀ y, Level W (j + 1) y → Level W j (W.c b y)) ∧
    Level W j (W.c b b) ∧ ∃ x, ¬ Level W j (W.c b x) := by
  refine ⟨testClosed W j (level_closed W j) b, fun y hy => hy b, ?_, ?_⟩
  · rw [commSame W]
    clear hb
    induction j with
    | zero => rfl
    | succ j ih => exact increasing W j _ ih
  · change ¬ ∀ x, Level W j (W.c x b) at hb
    obtain ⟨x, hx⟩ := not_forall.mp hb
    refine ⟨x, fun h => hx ?_⟩
    rw [← swap W b x]
    exact (level_closed W j).1 h

end RicciFlow.ShortProducts

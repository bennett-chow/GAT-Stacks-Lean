/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.RepresentationTheory.Basic
import Mathlib.GroupTheory.Nilpotent

/-! # Nilpotence from a finite strictly lowered linear filtration

A group representation that is identity on successive filtration quotients
has successively deeper defects on its lower central series. A central kernel
then implies nilpotence of the original group. No finite generation or
faithfulness assumption is needed.
-/

namespace Representation
variable {R G V : Type*} [CommRing R] [Group G] [AddCommGroup V] [Module R V]
  (ρ : Representation R G V) (F : ℕ → Submodule R V)
  (hF : ∀ g k x, x ∈ F k → ρ g x ∈ F k)

/-- The subgroup acting as identity modulo a specified shift of a preserved filtration. -/
def filtrationCongruence (d : ℕ) : Subgroup G where
  carrier := {g | ∀ k x, x ∈ F k → ρ g x - x ∈ F (k + d)}
  one_mem' := by
    intro k x _
    simp only [map_one, Module.End.one_apply, sub_self]
    exact (F (k + d)).zero_mem
  mul_mem' := by
    intro a b ha hb k x hx
    have h := (F (k + d)).add_mem (hF a _ _ (hb k x hx)) (ha k x hx)
    simpa only [map_sub, sub_add_sub_cancel, map_mul, Module.End.mul_apply] using h
  inv_mem' := by
    intro a ha k x hx
    have h := (F (k + d)).neg_mem (ha k (ρ a⁻¹ x) (hF a⁻¹ k x hx))
    simpa only [self_inv_apply, neg_sub] using h

@[simp] theorem mem_filtrationCongruence (d : ℕ) (g : G) :
    g ∈ ρ.filtrationCongruence F hF d ↔
      ∀ k x, x ∈ F k → ρ g x - x ∈ F (k + d) := Iff.rfl

open scoped commutatorElement in
/-- A commutator adds the two degrees of the filtration defects. -/
theorem commutator_mem_filtrationCongruence {i j : ℕ} {a b : G}
    (ha : a ∈ ρ.filtrationCongruence F hF i)
    (hb : b ∈ ρ.filtrationCongruence F hF j) :
    ⁅a, b⁆ ∈ ρ.filtrationCongruence F hF (i + j) := by
  intro k x hx
  let y := ρ a⁻¹ (ρ b⁻¹ x)
  have hy : y ∈ F k := hF a⁻¹ k _ (hF b⁻¹ k x hx)
  have h₁ := ha (k + j) (ρ b y - y) (hb k y hy)
  have h₂ := hb (k + i) (ρ a y - y) (ha k y hy)
  have hmem : ρ a (ρ b y - y) - (ρ b y - y) -
      (ρ b (ρ a y - y) - (ρ a y - y)) ∈ F (k + (i + j)) := by
    apply (F (k + (i + j))).sub_mem
    · simpa only [Nat.add_assoc, Nat.add_comm j i] using h₁
    · simpa only [Nat.add_assoc] using h₂
  have he : ρ a (ρ b y - y) - (ρ b y - y) -
      (ρ b (ρ a y - y) - (ρ a y - y)) = ρ ⁅a, b⁆ x - x := by
    simp only [map_sub, commutatorElement_def, map_mul, Module.End.mul_apply]
    dsimp only [y]
    simp only [self_inv_apply]
    abel
  exact he ▸ hmem

/-- Every successive group commutator increases the linear filtration shift. -/
theorem lowerCentralSeries_le_filtrationCongruence
    (h₁ : ∀ g, g ∈ ρ.filtrationCongruence F hF 1) (n : ℕ) :
    (⊤ : Subgroup G).lowerCentralSeries n ≤ ρ.filtrationCongruence F hF (n + 1) := by
  induction n with
  | zero => intro g _; exact h₁ g
  | succ n ih =>
    rw [Subgroup.lowerCentralSeries_succ]
    apply Subgroup.commutator_le.mpr
    intro a ha b _
    exact ρ.commutator_mem_filtrationCongruence F hF (ih ha) (h₁ b)

/-- A finite filtration lowered strictly by all representation defects forces
nilpotence whenever the kernel of the actual representation is central. -/
theorem isNilpotent_of_filtration (h₀ : F 0 = ⊤) (hanti : Antitone F)
    (h₁ : ∀ g k x, x ∈ F k → ρ g x - x ∈ F (k + 1))
    (hker : ρ.ker ≤ Subgroup.center G) {n : ℕ} (hn : F n = ⊥) :
    Group.IsNilpotent G := by
  have hpres : ∀ g k x, x ∈ F k → ρ g x ∈ F k := by
    intro g k x hx
    have h := (F k).add_mem (hanti (Nat.le_succ k) (h₁ g k x hx)) hx
    simpa only [sub_add_cancel] using h
  apply Subgroup.nilpotent_iff_lowerCentralSeries.mpr
  refine ⟨n + 1, Subgroup.lowerCentralSeries_succ_eq_bot ⊤ ?_⟩
  intro g hg
  apply hker
  apply MonoidHom.mem_ker.mpr
  ext x
  have hd := ρ.lowerCentralSeries_le_filtrationCongruence F hpres
    (fun g => h₁ g) n hg 0 x (h₀ ▸ Submodule.mem_top)
  have hz : ρ g x - x ∈ F n := hanti (by omega) hd
  rw [hn, Submodule.mem_bot] at hz
  exact sub_eq_zero.mp hz

end Representation

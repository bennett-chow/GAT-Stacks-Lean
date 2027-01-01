/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.MixedJets
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.PolynomialSize

/-! # Finite-order polynomial estimates along a family of points

An induction for the coordinate metric must distinguish the current order from the
preceding order. The evaluation map may take the Cartesian radius and direction as
its values or may be the identity in the Cartesian chart.
-/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace BryantBlueprint

variable {D E F G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
local notation "L∞" => comap (norm : Cart → ℝ) atTop

/-- Through each prescribed order the derivatives have polynomial bounds at these points. -/
def JetBoundAlong (p : Cart → E) (n : ℕ) (u : E → F) : Prop :=
  ∃ m : ℕ, ∀ᶠ x in L∞, ∀ j ≤ n, ‖iteratedFDeriv ℝ j u (p x)‖ ≤ ‖x‖ ^ m

namespace JetBoundAlong

variable {p : Cart → E} {n : ℕ} {u v : E → F}

/-- A finite collection of separate bounds can be made uniform in the order. -/
theorem of_orders (h : ∀ j ≤ n, PolynomialSize (fun x => iteratedFDeriv ℝ j u (p x))) :
    JetBoundAlong p n u := by
  let h₁ (i : Fin (n + 1)) := h i (by omega)
  choose K hK e he using h₁
  let m := ∑ i, e i
  refine ⟨m + 1, ?_⟩
  have hK' : ∀ᶠ x in L∞, ∀ i, K i ≤ ‖x‖ := Filter.eventually_all.mpr fun i =>
    tendsto_comap.eventually_ge_atTop (K i)
  filter_upwards [Filter.eventually_all.mpr he, hK', tendsto_comap.eventually_ge_atTop (1 : ℝ)]
    with x hx hKx hr
  intro j hj
  let i : Fin (n + 1) := ⟨j, by omega⟩
  have hi : e i ≤ m := Finset.single_le_sum (f := e) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  calc
    _ ≤ K i * ‖x‖ ^ e i := hx i
    _ ≤ ‖x‖ * ‖x‖ ^ m :=
      mul_le_mul (hKx i) (pow_le_pow_right₀ hr hi) (by positivity) (norm_nonneg _)
    _ = _ := by ring

theorem order (h : JetBoundAlong p n u) (j : ℕ) (hj : j ≤ n) :
    PolynomialSize (fun x => iteratedFDeriv ℝ j u (p x)) := by
  obtain ⟨m, hm⟩ := h
  exact ⟨1, zero_le_one, m, hm.mono fun x hx => by simpa using hx j hj⟩

theorem mono (h : JetBoundAlong p n u) {k : ℕ} (hk : k ≤ n) : JetBoundAlong p k u := by
  obtain ⟨m, hm⟩ := h
  exact ⟨m, hm.mono fun _ hx j hj => hx j (hj.trans hk)⟩

theorem congr (h : JetBoundAlong p n u) (he : ∀ᶠ x in L∞, u =ᶠ[𝓝 (p x)] v) :
    JetBoundAlong p n v := by
  obtain ⟨m, hm⟩ := h
  refine ⟨m, ?_⟩
  filter_upwards [hm, he] with x hx hxe
  exact fun j hj => (hxe.iteratedFDeriv ℝ j).eq_of_nhds ▸ hx j hj

theorem zero_iff : JetBoundAlong p 0 u ↔ PolynomialSize (u ∘ p) := by
  constructor
  · intro h
    exact (h.order 0 le_rfl).of_le (.of_forall fun x => by simp)
  · intro h
    apply of_orders
    intro j hj
    obtain rfl : j = 0 := by omega
    exact h.of_le (.of_forall fun x => by simp)

theorem fderiv {n : ℕ} (h : JetBoundAlong p (n + 1) u) :
    JetBoundAlong p n (fderiv ℝ u) := by
  obtain ⟨m, hm⟩ := h
  exact ⟨m, hm.mono fun x hx j hj => by
    rw [norm_iteratedFDeriv_fderiv]; exact hx _ (by omega)⟩

theorem succ_of_fderiv (h₀ : PolynomialSize (u ∘ p))
    (hd : JetBoundAlong p n (_root_.fderiv ℝ u)) : JetBoundAlong p (n + 1) u := by
  apply of_orders
  intro j hj
  cases j with
  | zero => exact (zero_iff.mpr h₀).order 0 le_rfl
  | succ j => exact (hd.order j (by omega)).of_le (.of_forall fun x =>
      (norm_iteratedFDeriv_fderiv (f := u) (x := p x) (n := j)).symm.le)

theorem add (hu : JetBoundAlong p n u) (hv : JetBoundAlong p n v)
    (hs : ∀ᶠ x in L∞, ContDiffAt ℝ ∞ u (p x) ∧ ContDiffAt ℝ ∞ v (p x)) :
    JetBoundAlong p n (u + v) := by
  apply of_orders
  intro j hj
  apply (hu.order j hj).of_sum (hv.order j hj)
  filter_upwards [hs] with x hx
  rw [iteratedFDeriv_add_apply (hx.1.of_le (by simp)) (hx.2.of_le (by simp))]
  exact norm_add_le ..

theorem comp {q : E → F} {v : F → G} (hq : JetBoundAlong p n q)
    (hv : JetBoundAlong (q ∘ p) n v) {U : Set E} {V : Set F} (hU : IsOpen U) (hV : IsOpen V)
    (h₁ : ContDiffOn ℝ ∞ q U) (h₂ : ContDiffOn ℝ ∞ v V) (hm : MapsTo q U V)
    (hp : ∀ᶠ x in L∞, p x ∈ U) : JetBoundAlong p n (v ∘ q) := by
  obtain ⟨a, ha⟩ := hq
  obtain ⟨b, hb⟩ := hv
  refine ⟨b + a * n + 1, ?_⟩
  filter_upwards [ha, hb, hp, tendsto_comap.eventually_ge_atTop (max 1 (n.factorial : ℝ))]
    with x hx hy hpx hr
  intro j hj
  have h₁x : 1 ≤ ‖x‖ := (le_max_left ..).trans hr
  have hD : 1 ≤ ‖x‖ ^ a := one_le_pow₀ h₁x
  rw [← iteratedFDerivWithin_of_isOpen j hU hpx]
  apply (norm_iteratedFDerivWithin_comp_le h₂ h₁ (by simp : (j : ℕ∞ω) ≤ ∞)
    hV.uniqueDiffOn hU.uniqueDiffOn hm hpx (C := ‖x‖ ^ b) (D := ‖x‖ ^ a) ?_ ?_).trans
  · have hj' : (j.factorial : ℝ) ≤ ‖x‖ :=
      (show (j.factorial : ℝ) ≤ n.factorial by exact_mod_cast Nat.factorial_le hj).trans
        ((le_max_right ..).trans hr)
    rw [pow_add, pow_add, pow_mul, pow_one]
    calc
      _ ≤ ‖x‖ * ‖x‖ ^ b * (‖x‖ ^ a) ^ n := by gcongr
      _ = _ := by ring
  · intro i hi
    rw [iteratedFDerivWithin_of_isOpen i hV (hm hpx)]
    exact hy i (hi.trans hj)
  · intro i hi hij
    rw [iteratedFDerivWithin_of_isOpen i hU hpx]
    exact (hx i (hij.trans hj)).trans (le_self_pow₀ hD (by omega))

end JetBoundAlong
end BryantBlueprint

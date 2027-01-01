/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.JetAlgebra

/-! # Finite coordinate jets under local composition -/

open Set Filter Topology
open scoped ContDiff
noncomputable section
namespace BryantBlueprint.JetBoundAlong
variable {D E F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {p : Cart → D} {n : ℕ}
local notation "L∞" => comap (norm : Cart → ℝ) atTop

/-- Pointwise composition estimate for local smooth maps, using bounds on their jets. -/
theorem norm_comp_at {u : D → E} {v : E → F} {p : D} (hs : ContDiffAt ℝ ∞ u p)
    (ht : ContDiffAt ℝ ∞ v (u p)) {j : ℕ} {a b : ℝ}
    (h₁ : ∀ i ≤ j, ‖iteratedFDeriv ℝ i v (u p)‖ ≤ a)
    (h₂ : ∀ i, 1 ≤ i → i ≤ j → ‖iteratedFDeriv ℝ i u p‖ ≤ b ^ i) :
    ‖iteratedFDeriv ℝ j (v ∘ u) p‖ ≤ (j.factorial : ℝ) * a * b ^ j := by
  obtain ⟨S, hS, hSu⟩ := hs.contDiffOn (m := (j : ℕ∞ω)) (by simp) (by simp)
  obtain ⟨T, hT, hTv⟩ := ht.contDiffOn (m := (j : ℕ∞ω)) (by simp) (by simp)
  let U := interior (S ∩ u ⁻¹' interior T)
  have hp : p ∈ U := mem_interior_iff_mem_nhds.mpr
    (inter_mem hS (hs.continuousAt (interior_mem_nhds.mpr hT)))
  have hu : U ⊆ S := interior_subset.trans inter_subset_left
  have hm : MapsTo u U (interior T) := fun x hx => (interior_subset hx).2
  rw [← iteratedFDerivWithin_of_isOpen j isOpen_interior hp]
  apply norm_iteratedFDerivWithin_comp_le (hTv.mono interior_subset) (hSu.mono hu) le_rfl
    isOpen_interior.uniqueDiffOn isOpen_interior.uniqueDiffOn hm hp
  · simpa only [iteratedFDerivWithin_of_isOpen _ isOpen_interior (hm hp)] using h₁
  · intro i hi hij
    rw [iteratedFDerivWithin_of_isOpen i (show IsOpen U from isOpen_interior) hp]
    exact h₂ i hi hij

theorem comp_local {u : D → E} {v : E → F} (hu : JetBoundAlong p n u)
    (hv : JetBoundAlong (u ∘ p) n v)
    (hs : ∀ᶠ x in L∞, ContDiffAt ℝ ∞ u (p x) ∧ ContDiffAt ℝ ∞ v (u (p x))) :
    JetBoundAlong p n (v ∘ u) := by
  obtain ⟨a, ha⟩ := hu
  obtain ⟨b, hb⟩ := hv
  refine ⟨b + a * n + 1, ?_⟩
  filter_upwards [ha, hb, hs, tendsto_comap.eventually_ge_atTop (max 1 (n.factorial : ℝ))]
    with x hx hy hpx hr
  intro j hj
  have h₁ : 1 ≤ ‖x‖ := (le_max_left ..).trans hr
  have hD : 1 ≤ ‖x‖ ^ a := one_le_pow₀ h₁
  have hj' : (j.factorial : ℝ) ≤ ‖x‖ :=
    (show (j.factorial : ℝ) ≤ n.factorial by exact_mod_cast Nat.factorial_le hj).trans
      ((le_max_right ..).trans hr)
  apply (norm_comp_at hpx.1 hpx.2 (j := j) (a := ‖x‖ ^ b) (b := ‖x‖ ^ a)
    (fun i hi => hy i (hi.trans hj))
    (fun i hi hi' => (hx i (hi'.trans hj)).trans (le_self_pow₀ hD (by omega)))).trans
  rw [pow_add ‖x‖, pow_add, pow_mul, pow_one]
  calc
    _ ≤ ‖x‖ * ‖x‖ ^ b * (‖x‖ ^ a) ^ n := by gcongr
    _ = _ := by ring

/-- Composition with a smooth outer function near the finite limit of the inner argument. -/
theorem comp_limit {u : D → E} {v : E → F} {a : E} {V : Set E} (hu : JetBoundAlong p n u)
    (hs : ∀ᶠ x in L∞, ContDiffAt ℝ ∞ u (p x)) (hl : Tendsto (u ∘ p) L∞ (𝓝 a))
    (hV : IsOpen V) (ha : a ∈ V) (hv : ContDiffOn ℝ ∞ v V) : JetBoundAlong p n (v ∘ u) := by
  apply hu.comp_local
  · apply of_orders
    intro j _
    have hL := (((hv.contDiffAt (hV.mem_nhds ha)).continuousAt_iteratedFDeriv
      (by simp : (j : ℕ∞ω) ≤ ∞)).norm.tendsto).comp hl
    let K := ‖iteratedFDeriv ℝ j v a‖ + 1
    apply (PolynomialSize.const K).of_le
    filter_upwards [hL.eventually (gt_mem_nhds (show ‖iteratedFDeriv ℝ j v a‖ < K by
      dsimp [K]; linarith))] with x hx
    exact hx.le.trans (le_abs_self K)
  · filter_upwards [hs, hl (hV.mem_nhds ha)] with x hx hy
    exact ⟨hx, hv.contDiffAt (hV.mem_nhds hy)⟩

end BryantBlueprint.JetBoundAlong

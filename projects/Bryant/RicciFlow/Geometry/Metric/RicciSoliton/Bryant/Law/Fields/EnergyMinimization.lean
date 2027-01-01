/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Order.IsLUB
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Quadratic minimization on a space of test fields

An energy-bounded-below variational problem has a minimizing sequence that is
Cauchy in the energy and satisfies every Euler–Lagrange test in the limit.
This version works before completion of the test space.
-/

noncomputable section
open Filter Set
open scoped Topology

namespace BryantBlueprint

/-- Direct minimization gives a weak solution in the completion of the energy
seminorm, represented by a sequence of test vectors. -/
theorem exists_energy_cauchy_weak_solution {P : Type*} [AddCommGroup P] [Module ℝ P]
    (b : P →ₗ[ℝ] P →ₗ[ℝ] ℝ) (l : P →ₗ[ℝ] ℝ) (hsym : ∀ v w, b v w = b w v)
    (hpos : ∀ v, 0 ≤ b v v)
    (hlo : BddBelow (range (fun v => b v v / 2 - l v))) :
    ∃ u : ℕ → P,
      (∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, b (u m - u n) (u m - u n) < ε) ∧
      ∀ v, Tendsto (fun n => b (u n) v) atTop (𝓝 (l v)) := by
  let F := fun v => b v v / 2 - l v
  let c := sInf (range F)
  have hc (v : P) : c ≤ F v := csInf_le hlo (mem_range_self v)
  obtain ⟨q, _, hq, hqmem⟩ := exists_seq_tendsto_sInf (range_nonempty F) hlo
  choose u hu using hqmem
  have hlim : Tendsto (fun n => F (u n)) atTop (𝓝 c) := by
    exact (show (fun n => F (u n)) = q from funext hu) ▸ hq
  refine ⟨u, ?_, ?_⟩
  · intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually_lt_const
      (show c < c + ε / 8 by linarith))
    refine ⟨N, fun m hm n hn => ?_⟩
    have hmid := hc ((1/2 : ℝ) • (u m + u n))
    have hfm := hN m hm
    have hfn := hN n hn
    dsimp only [F] at hmid hfm hfn
    simp only [map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul] at hmid
    simp only [map_sub, LinearMap.sub_apply]
    linarith only [hmid, hfm, hfn]
  · intro v
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    let t := ε / (b v v + 1)
    have hden : 0 < b v v + 1 := by linarith [hpos v]
    have ht : 0 < t := div_pos hε hden
    have hid : t * (b v v + 1) = ε := div_mul_cancel₀ _ hden.ne'
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually_lt_const
      (show c < c + t * ε / 2 by linarith [mul_pos ht hε]))
    refine ⟨N, fun n hn => ?_⟩
    have hplus := hc (u n + t • v)
    have hminus := hc (u n + (-t) • v)
    have hfn := hN n hn
    dsimp only [F] at hplus hminus hfn
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      smul_eq_mul, hsym v (u n)] at hplus hminus
    rw [Real.dist_eq, abs_lt]
    constructor <;> by_contra! hbad
    · nlinarith only [hplus, hfn, mul_le_mul_of_nonneg_left hbad ht.le,
        congrArg (fun s : ℝ => t * s) hid, sq_pos_of_pos ht]
    · nlinarith only [hminus, hfn, mul_le_mul_of_nonneg_left hbad ht.le,
        congrArg (fun s : ℝ => t * s) hid, sq_pos_of_pos ht]

end BryantBlueprint

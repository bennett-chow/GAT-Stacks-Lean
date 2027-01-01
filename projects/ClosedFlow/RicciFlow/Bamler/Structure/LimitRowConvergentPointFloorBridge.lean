/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowConvergentPointFloorProof
import RicciFlow.Bamler.Structure.CodimTwoTdrrmRowShiftLeavesProof

/-! # The bad-row radius floor at regular limits, from the convergent-point floor (Lane C)

Bamler II, arXiv v2, Theorem 9.31(c); Bamler III, arXiv:2009.03243v2, `Cl_rrm_RRstar_conv` (a)
(l.4764).

`codimTwoBadRowRegularLimitRadiusFloor : CodimTwoBadRowRegularLimitRadiusFloorStatementGen E n`
(`CodimTwoTdrrmRowShiftLeavesProof.lean`), from `limitRowConvergentPointFloor` with `a = -t₀`:
the relative times `τᵢ` agree with `t₀` from some index `K` on, so the shifted points
`x (k + K)` converge within `C` at the constant time `t₀`, their limit has time `t₀`, and the
floor `r_Rm ≥ ρ` at `Tᵢ - a = Tᵢ + t₀` follows on late rows.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Row points converging within `C` to a regular point at `t₀ < 0` have an `r_Rm` floor**
on late rows (bad rows), from `limitRowConvergentPointFloor`. -/
theorem codimTwoBadRowRegularLimitRadiusFloor {n : ℕ} :
    CodimTwoBadRowRegularLimitRadiusFloorStatementGen.{u} E n := by
  intro _ _ Y X htol φ R C hRC σ hσ t₀ ht₀ τ hτ x p hp hxp
  obtain ⟨K, hK⟩ := eventually_atTop.mp hτ
  have hZ := isLimitRowSlabLimit_of_isBadRowSlabLimit hRC
  have hshift : StrictMono (fun k : ℕ => k + K) := fun _ _ h => Nat.add_lt_add_right h K
  have hxp' : LimitRowAlongPointsConverge (Z := fun i => (X i).toLimitRow) C σ τ x p := hxp
  have h1 := hxp'.comp' hshift
  have hτK : (fun k => τ (k + K)) = fun _ => -(-t₀) :=
    funext fun k => by rw [hK _ (Nat.le_add_left _ _), neg_neg]
  rw [hτK] at h1
  have hpt : (p.time : ℝ) = -(-t₀) := by
    obtain ⟨xs, hxs, hc⟩ := h1
    have h := ((MetricFlow.Correspondence.pointConvergesWithin_iff _ _ _ _).1 hc).1
    exact tendsto_nhds_unique h (tendsto_const_nhds.congr fun k => (hxs k).1.symm)
  obtain ⟨ρ, hρ, hev⟩ := limitRowConvergentPointFloor.{u} (E := E) Y
    (fun i => (X i).toLimitRow) htol φ R C hZ (-t₀) (by linarith) (fun k => σ (k + K))
    (hσ.comp hshift) (fun k => x (k + K)) p hp hpt h1
  obtain ⟨k0, hk0⟩ := eventually_atTop.mp hev
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [eventually_ge_atTop (k0 + K)] with i hi
  obtain ⟨k, rfl⟩ : ∃ k, i = k + K := ⟨i - K, by omega⟩
  have h := (hk0 k (by omega)).1
  rw [sub_neg_eq_add] at h
  exact h

end RicciFlow.Bamler.Structure

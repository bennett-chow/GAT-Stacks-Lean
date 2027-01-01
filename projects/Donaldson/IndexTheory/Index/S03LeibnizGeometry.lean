import IndexTheory.Index.FixedGeometryWordProducts
import Mathlib.Tactic.Linter

/-!
# S03 products: fixed-geometry word bounds at level `k ≤ 3`

`FixedGeometryWordProducts.exists_fixed_word_bound` with `WordL2Bound 4` replaced by
`WordL2Bound k`, `k ≤ 3`: for a fixed smooth compactly supported matrix field `B` on `ℝᵈ`,

* `exists_fixed_word_bound_level`: one word of order `r ≤ k` of `x ↦ B x (u x)` is bounded by
  `K N` whenever all words of `u` of order `≤ k` are bounded by `N`;
* `exists_uniform_fixed_word_bound_level`: one constant for all words of order `≤ k`, in the
  form `WordL2Bound k u N → WordL2Bound k (fun x => B x (u x)) (K * N)`.

Transplanted from the pi-products scout probe `scoutpi-18b`.
-/

noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set IndexTheory.Index OrderedWordNorm FiniteWordEmbeddings FiniteMixedProducts
open scoped ContDiff

namespace IndexTheory.Index.S03LeibnizGeometry

variable {d : ℕ} {F G : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "e" => (fun i : Fin d => EuclideanSpace.single i (1 : ℝ))

private theorem eight_jet_bound_level {k : ℕ} (hk : 3 ≤ k) {u : E → F} (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) {N : ℝ} (hb : WordL2Bound k u N) (v w t : Fin d) (i : Fin 8) :
    ‖(ThirdMatrixProduct.orderedJets_memLp (μ := (volume : Measure E)) hu hc (e v) (e w) (e t)
      i).toLp _‖ ≤ N := by
  rw [Lp.norm_toLp]
  fin_cases i
  · exact hb 0 (by omega) ![]
  · exact hb 1 (by omega) ![v]
  · exact hb 1 (by omega) ![w]
  · exact hb 1 (by omega) ![t]
  · exact hb 2 (by omega) ![v,w]
  · exact hb 2 (by omega) ![v,t]
  · exact hb 2 (by omega) ![w,t]
  · exact hb 3 (by omega) ![v,w,t]

/-- One word of order `r ≤ k ≤ 3` of `x ↦ B x (u x)`, for a fixed smooth compact geometric
matrix `B`, is bounded by `K N` whenever all words of `u` of order `≤ k` are bounded by `N`. -/
theorem exists_fixed_word_bound_level
    (B : E → F →L[ℝ] G) (hB : ContDiff ℝ ∞ B) (hBc : HasCompactSupport B)
    (k : ℕ) (hk : k ≤ 3) (r : ℕ) (hr : r ≤ k) (α : Fin r → Fin d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (u : E → F), ContDiff ℝ ∞ u → HasCompactSupport u →
      ∀ N : ℝ, WordL2Bound k u N → l2Size (orderedPartial r α (fun x => B x (u x))) ≤ K*N := by
  have hr3 : r ≤ 3 := hr.trans hk
  interval_cases r
  · obtain ⟨K,hK,hbound⟩ := ZeroOrderH1.exists_matrix_firstJet_bound B hB hBc 0
    refine ⟨K,hK,fun u hu hc N hb => ?_⟩
    have h := apply_sup_L2_bound hB.continuous.aestronglyMeasurable
      (memLp_orderedPartial 0 ![] hu hc) hK (fun x => (hbound x).1)
    exact h.2.trans (mul_le_mul_of_nonneg_left (hb 0 (by omega) ![]) hK)
  · obtain ⟨K,hK,hbound⟩ := ZeroOrderH1.exists_matrix_firstJet_bound B hB hBc (e (α 0))
    refine ⟨2*K,mul_nonneg (by norm_num) hK,fun u hu hc N hb => ?_⟩
    have hp := memLp_orderedPartial 1 α (hB.clm_apply hu) (hc.mono (by
      intro x hx
      change B x (u x) ≠ 0 at hx
      change u x ≠ 0
      intro hz
      exact hx (by rw [hz,map_zero])))
    have hh := ZeroOrderH1.derivative_matrix_product_toLp_le (μ := (volume : Measure E)) hB
      (e (α 0)) hK hbound hu
      (memLp_orderedPartial 0 ![] hu hc) (memLp_orderedPartial 1 ![α 0] hu hc) hp
    simp only [Lp.norm_toLp] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_left
      (add_le_add (hb 0 (by omega) ![]) (hb 1 (by omega) ![α 0])) hK).trans_eq (by ring))
  · obtain ⟨K,hK,hbound⟩ := SecondMatrixProduct.exists_secondJet_bound B hB hBc (e (α 0))
      (e (α 1))
    refine ⟨4*K,mul_nonneg (by norm_num) hK,fun u hu hc N hb => ?_⟩
    have hprod : HasCompactSupport (fun x => B x (u x)) := hc.mono (by
      intro x hx
      change B x (u x) ≠ 0 at hx
      change u x ≠ 0
      intro hz
      exact hx (by rw [hz,map_zero]))
    have hp := memLp_orderedPartial 2 α (hB.clm_apply hu) hprod
    have hh := SecondMatrixProduct.second_product_toLp_le (μ := (volume : Measure E)) hB
      (e (α 0)) (e (α 1)) hK hbound hu
      (memLp_orderedPartial 0 ![] hu hc) (memLp_orderedPartial 1 ![α 0] hu hc)
      (memLp_orderedPartial 1 ![α 1] hu hc) (memLp_orderedPartial 2 ![α 0,α 1] hu hc) hp
    simp only [Lp.norm_toLp] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (add_le_add (hb 0 (by omega) ![]) (hb 1 (by omega) ![α 0]))
        (hb 1 (by omega) ![α 1])) (hb 2 (by omega) ![α 0,α 1])) hK).trans_eq (by ring))
  · obtain ⟨K,hK,hbound⟩ := ThirdMatrixProduct.exists_uniform_third_product_bound
      (μ := (volume : Measure E)) B hB hBc (e (α 0)) (e (α 1)) (e (α 2))
    refine ⟨8*K,mul_nonneg (by norm_num) hK,fun u hu hc N hb => ?_⟩
    have hh := hbound u hu (ThirdMatrixProduct.orderedJets_memLp (μ := (volume : Measure E))
      hu hc _ _ _)
    rw [Lp.norm_toLp] at hh
    refine hh.trans ((mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => eight_jet_bound_level hr hu hc hb (α 0) (α 1) (α 2) i)
        hK).trans_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

/-- Uniform level-`k` version: one constant for all words of order `≤ k`. -/
theorem exists_uniform_fixed_word_bound_level
    (B : E → F →L[ℝ] G) (hB : ContDiff ℝ ∞ B) (hBc : HasCompactSupport B)
    (k : ℕ) (hk : k ≤ 3) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (u : E → F), ContDiff ℝ ∞ u → HasCompactSupport u →
      ∀ N : ℝ, 0 ≤ N → WordL2Bound k u N → WordL2Bound k (fun x => B x (u x)) (K*N) := by
  classical
  let W := Σ r : Fin (k + 1), Fin r.val → Fin d
  have hword (w : W) := exists_fixed_word_bound_level B hB hBc k hk w.1.val (by omega) w.2
  choose K hK hb using hword
  refine ⟨∑ w : W, K w, Finset.sum_nonneg fun w _ => hK w, ?_⟩
  intro u hu hc N hN hinput r hr α
  let w : W := ⟨⟨r,by omega⟩,α⟩
  exact (hb w u hu hc N hinput).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun z _ => hK z) (Finset.mem_univ w)) hN)

end IndexTheory.Index.S03LeibnizGeometry
#lint- only unusedArguments simpNF checkType synTaut

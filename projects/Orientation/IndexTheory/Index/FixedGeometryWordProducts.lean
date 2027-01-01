import IndexTheory.Index.FiniteMixedProducts
import IndexTheory.Index.FourthMatrixProduct
import Mathlib.Tactic.Linter
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.FixedGeometryWordProducts
open MeasureTheory Set OrderedWordNorm FiniteWordEmbeddings FiniteMixedProducts
open scoped ContDiff
variable {d : ℕ} {F G : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "e" => (fun i : Fin d => EuclideanSpace.single i (1 : ℝ))

private theorem eight_jet_bound {u : E → F} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    {N : ℝ} (hb : WordL2Bound 4 u N) (v w t : Fin d) (i : Fin 8) :
    ‖(ThirdMatrixProduct.orderedJets_memLp (μ := (volume : Measure E)) hu hc (e v) (e w) (e t) i).toLp _‖ ≤ N := by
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

private theorem sixteen_jet_bound {u : E → F} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    {N : ℝ} (hb : WordL2Bound 4 u N) (v w t z : Fin d) (i : Fin 16) :
    ‖(FourthMatrixProduct.orderedJets_memLp (μ := (volume : Measure E)) hu hc (e v) (e w) (e t) (e z) i).toLp _‖ ≤ N := by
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
  · exact hb 1 (by omega) ![z]
  · exact hb 2 (by omega) ![v,z]
  · exact hb 2 (by omega) ![w,z]
  · exact hb 2 (by omega) ![t,z]
  · exact hb 3 (by omega) ![v,w,z]
  · exact hb 3 (by omega) ![v,t,z]
  · exact hb 3 (by omega) ![w,t,z]
  · exact hb 4 (by omega) ![v,w,t,z]

/-- A fixed smooth compact geometric matrix produces a constant before every
variable input and its bound. All fourth-order Leibniz terms are retained. -/
theorem exists_fixed_word_bound
    (B : E → F →L[ℝ] G) (hB : ContDiff ℝ ∞ B) (hBc : HasCompactSupport B)
    (r : ℕ) (hr : r ≤ 4) (α : Fin r → Fin d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (u : E → F), ContDiff ℝ ∞ u → HasCompactSupport u →
      ∀ N : ℝ, WordL2Bound 4 u N → l2Size (orderedPartial r α (fun x => B x (u x))) ≤ K*N := by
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
    have hh := ZeroOrderH1.derivative_matrix_product_toLp_le (μ := (volume : Measure E)) hB (e (α 0)) hK hbound hu
      (memLp_orderedPartial 0 ![] hu hc) (memLp_orderedPartial 1 ![α 0] hu hc) hp
    simp only [Lp.norm_toLp] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_left
      (add_le_add (hb 0 (by omega) ![]) (hb 1 (by omega) ![α 0])) hK).trans_eq (by ring))
  · obtain ⟨K,hK,hbound⟩ := SecondMatrixProduct.exists_secondJet_bound B hB hBc (e (α 0)) (e (α 1))
    refine ⟨4*K,mul_nonneg (by norm_num) hK,fun u hu hc N hb => ?_⟩
    have hprod : HasCompactSupport (fun x => B x (u x)) := hc.mono (by
      intro x hx
      change B x (u x) ≠ 0 at hx
      change u x ≠ 0
      intro hz
      exact hx (by rw [hz,map_zero]))
    have hp := memLp_orderedPartial 2 α (hB.clm_apply hu) hprod
    have hh := SecondMatrixProduct.second_product_toLp_le (μ := (volume : Measure E)) hB (e (α 0)) (e (α 1)) hK hbound hu
      (memLp_orderedPartial 0 ![] hu hc) (memLp_orderedPartial 1 ![α 0] hu hc)
      (memLp_orderedPartial 1 ![α 1] hu hc) (memLp_orderedPartial 2 ![α 0,α 1] hu hc) hp
    simp only [Lp.norm_toLp] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (add_le_add (hb 0 (by omega) ![]) (hb 1 (by omega) ![α 0]))
        (hb 1 (by omega) ![α 1])) (hb 2 (by omega) ![α 0,α 1])) hK).trans_eq (by ring))
  · obtain ⟨K,hK,hbound⟩ := ThirdMatrixProduct.exists_uniform_third_product_bound
      (μ := (volume : Measure E)) B hB hBc (e (α 0)) (e (α 1)) (e (α 2))
    refine ⟨8*K,mul_nonneg (by norm_num) hK,fun u hu hc N hb => ?_⟩
    have hh := hbound u hu (ThirdMatrixProduct.orderedJets_memLp (μ := (volume : Measure E)) hu hc _ _ _)
    rw [Lp.norm_toLp] at hh
    refine hh.trans ((mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => eight_jet_bound hu hc hb (α 0) (α 1) (α 2) i) hK).trans_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  · obtain ⟨K,hK,hbound⟩ := FourthMatrixProduct.exists_uniform_fourth_product_bound
      (μ := (volume : Measure E)) B hB hBc (e (α 0)) (e (α 1)) (e (α 2)) (e (α 3))
    refine ⟨16*K,mul_nonneg (by norm_num) hK,fun u hu hc N hb => ?_⟩
    have hh := hbound u hu (FourthMatrixProduct.orderedJets_memLp (μ := (volume : Measure E)) hu hc _ _ _ _)
    rw [Lp.norm_toLp] at hh
    refine hh.trans ((mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => sixteen_jet_bound hu hc hb (α 0) (α 1) (α 2) (α 3) i) hK).trans_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

/-- One fixed-geometry constant controls all words through four, before both
the input and its individual L2 jet bound. -/
theorem exists_uniform_fixed_word_bound
    (B : E → F →L[ℝ] G) (hB : ContDiff ℝ ∞ B) (hBc : HasCompactSupport B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (u : E → F), ContDiff ℝ ∞ u → HasCompactSupport u →
      ∀ N : ℝ, 0 ≤ N → WordL2Bound 4 u N → WordL2Bound 4 (fun x => B x (u x)) (K*N) := by
  classical
  let W := Σ r : Fin 5, Fin r.val → Fin d
  have hword (w : W) := exists_fixed_word_bound B hB hBc w.1.val (by omega) w.2
  choose K hK hb using hword
  refine ⟨∑ w : W, K w, Finset.sum_nonneg fun w _ => hK w, ?_⟩
  intro u hu hc N hN hinput r hr α
  let w : W := ⟨⟨r,by omega⟩,α⟩
  exact (hb w u hu hc N hinput).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun z _ => hK z) (Finset.mem_univ w)) hN)

/-- A fixed smooth compact geometric bilinear field preserves the genuine
joint estimate. Its constant precedes both variable coefficient and spinor. -/
theorem exists_uniform_geometric_joint_bound
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    (hd : d = 4) (B : E → W →L[ℝ] (F →L[ℝ] G))
    (hB : ContDiff ℝ ∞ B) (hBc : HasCompactSupport B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : E → W) (u : E → F),
      ContDiff ℝ ∞ v → ContDiff ℝ ∞ u → HasCompactSupport v → HasCompactSupport u →
      ∀ j : ℕ, j ≤ 3 → ∀ M N : ℝ, 0 ≤ M → 0 ≤ N →
        WordL2Bound 4 v M → WordL2Bound j u N →
      ∀ r, r ≤ j → ∀ α : Fin r → Fin d,
        MemLp (orderedPartial r α (fun x => B x (v x) (u x))) 2 volume ∧
        l2Size (orderedPartial r α (fun x => B x (v x) (u x))) ≤ C*M*N := by
  obtain ⟨K,hK,hfixed⟩ := exists_uniform_fixed_word_bound B hB hBc
  obtain ⟨L,hL,hjoint⟩ := exists_uniform_ordered_product_bound (F := F) (G := G)
    hd (tsupport B) hBc
  refine ⟨L*K,mul_nonneg hL hK,?_⟩
  intro v u hv hu hvc huc j hj M N hM hN hvm hun r hr α
  have hs : tsupport (fun x => B x (v x)) ⊆ tsupport B := closure_mono (by
    intro x hx
    change B x (v x) ≠ 0 at hx
    change B x ≠ 0
    intro hz
    exact hx (by rw [hz]; rfl))
  have hh := hjoint (fun x => B x (v x)) u (hB.clm_apply hv) hu hs huc
    j hj (K*M) N (mul_nonneg hK hM) hN (hfixed v hv hvc M hM hvm) hun r hr α
  exact ⟨hh.1,hh.2.trans_eq (by ring)⟩
end IndexTheory.Index.FixedGeometryWordProducts

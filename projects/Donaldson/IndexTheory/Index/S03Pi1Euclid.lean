import IndexTheory.Index.S03SobolevInterp
import IndexTheory.Index.S03LeibnizWords
import Mathlib.Tactic.Linter

/-!
# S03 products: the Euclidean core of Π1

`exists_pi1_word_bound`: one constant `C` before all inputs, such that for a smooth compactly
supported matrix field `A` with `H1` words bounded by `M` and a smooth compactly supported `u`
with `sup ‖u‖ ≤ S` and `H2` words bounded by `N`, on `ℝᵈ` with `d = 4`, every ordered word of
order `≤ 1` of `x ↦ A x (u x)` is bounded in `L²` by `C M (S + √(S N))`.

The proof uses the Leibniz interface `S03LeibnizWords.product_words_le_of_mixed`, the `L² × sup`
pairing `S03LeibnizWords.apply_L2_sup_bound`, Codex's `H1 ⊂ L⁴` word embedding
`FiniteWordEmbeddings.exists_uniform_word_L4` and the vector interpolation
`S03SobolevInterp.exists_eLpNorm_four_word_le`.

Transplanted from the pi-products scout probe `scoutpi-7`.
-/

noncomputable section
open MeasureTheory IndexTheory.Index OrderedWordNorm FiniteMixedProducts FiniteWordEmbeddings
open scoped ContDiff ENNReal

namespace IndexTheory.Index.S03Pi1Euclid

variable {d : ℕ} {F G : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
local notation "E" => EuclideanSpace ℝ (Fin d)

private local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- **Π1, Euclidean core.** One constant before all inputs: for `A` with `H1` words bounded by
`M` and `u` with `sup ≤ S` and `H2` words bounded by `N`, every word of order `≤ 1` of
`x ↦ A x (u x)` is bounded in `L²` by `C M (S + √(S N))`. -/
theorem exists_pi1_word_bound [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] (hd : d = 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : E → F →L[ℝ] G) (u : E → F),
      ContDiff ℝ ∞ A → ContDiff ℝ ∞ u → HasCompactSupport A → HasCompactSupport u →
      ∀ (M S N : ℝ), 0 ≤ M → 0 ≤ S → 0 ≤ N →
      WordL2Bound 1 A M → (∀ x, ‖u x‖ ≤ S) → WordL2Bound 2 u N →
      ∀ r, r ≤ 1 → ∀ α : Fin r → Fin d,
        MemLp (orderedPartial r α (fun x => A x (u x))) 2 volume ∧
        l2Size (orderedPartial r α (fun x => A x (u x))) ≤ C * (M * (S + √(S * N))) := by
  obtain ⟨P, hP, hFourA⟩ := exists_uniform_word_L4 (F := F →L[ℝ] G) hd
  obtain ⟨Q, hQ, hGN⟩ := S03SobolevInterp.exists_eLpNorm_four_word_le (d := d) F
  let K : ℝ := 1 + P * Q
  have hK : 0 ≤ K := by positivity
  refine ⟨8 * K, by positivity, ?_⟩
  intro A u hA hu hAc huc M S N hM hS hN h1A huS h2u
  set T := K * (M * (S + √(S * N))) with hTdef
  have hsq := Real.sqrt_nonneg (S * N)
  have hmix : ∀ r s, r + s ≤ 1 → ∀ (α : Fin r → Fin d) (β : Fin s → Fin d),
      MemLp (fun x => orderedPartial r α A x (orderedPartial s β u x)) 2 volume ∧
      l2Size (fun x => orderedPartial r α A x (orderedPartial s β u x)) ≤ T := by
    intro r s hrs α β
    by_cases hs : s = 0
    · subst hs
      have hi := S03LeibnizWords.apply_L2_sup_bound (memLp_orderedPartial r α hA hAc)
        hu.continuous.aestronglyMeasurable hS huS
      refine ⟨hi.1, hi.2.trans ?_⟩
      have hw := h1A r (by omega) α
      calc l2Size (orderedPartial r α A) * S ≤ M * S := mul_le_mul_of_nonneg_right hw hS
        _ ≤ T := by
          rw [hTdef]
          nlinarith [mul_nonneg hM hsq, mul_nonneg (mul_nonneg hP hQ) (mul_nonneg hM hS),
            mul_nonneg (mul_nonneg hP hQ) (mul_nonneg hM hsq)]
    · have hr : r = 0 := by omega
      have hs1 : s = 1 := by omega
      subst hr hs1
      -- `‖A‖_{L⁴} ≤ P M`
      obtain ⟨hA4, hA4b⟩ := hFourA A hA hAc 1 M h1A 0 (by omega) α
      -- `‖∂u‖_{L⁴} ≤ Q √(S N)` by interpolation
      have hβ : β = ![β 0] := by
        funext i
        fin_cases i
        rfl
      have hu1 : MemLp (orderedPartial 1 β u) 4 volume :=
        (contDiff_orderedPartial 1 β hu).continuous.memLp_of_hasCompactSupport
          (hasCompactSupport_orderedPartial 1 β huc)
      have hgn := hGN u hu huc S huS (β 0)
      rw [← hβ] at hgn
      have hN2 : (eLpNorm (orderedPartial 2 ![β 0, β 0] u) 2 volume).toReal ≤ N :=
        h2u 2 le_rfl ![β 0, β 0]
      have hu1b : ‖hu1.toLp _‖ ≤ Q * √(S * N) := by
        rw [Lp.norm_toLp]
        refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hgn).trans ?_
        rw [ENNReal.toReal_ofReal (by positivity)]
        exact mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hN2 hS)) hQ
      have hi := apply_L4_bound hA4 hu1
      refine ⟨hi.1, hi.2.trans ?_⟩
      calc ‖hA4.toLp _‖ * ‖hu1.toLp _‖ ≤ (P * M) * (Q * √(S * N)) :=
            mul_le_mul hA4b hu1b (norm_nonneg _) (by positivity)
        _ ≤ T := by
          rw [hTdef]
          nlinarith [mul_nonneg hM hsq, mul_nonneg hM hS,
            mul_nonneg (mul_nonneg hP hQ) (mul_nonneg hM hS),
            mul_nonneg (mul_nonneg hP hQ) (mul_nonneg hM hsq)]
  have h := S03LeibnizWords.product_words_le_of_mixed hA hu 1 (by norm_num) T hmix
  intro r hr α
  refine ⟨(h r hr α).1, (h r hr α).2.trans_eq ?_⟩
  rw [hTdef]
  ring

end IndexTheory.Index.S03Pi1Euclid
#lint- only unusedArguments simpNF checkType synTaut

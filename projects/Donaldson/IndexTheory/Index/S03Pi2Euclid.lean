import IndexTheory.Index.S03LeibnizWords
import Mathlib.Tactic.Linter

/-!
# S03 products: the Euclidean core of Π2

`exists_pi2_word_bound`: one constant before all inputs, such that for a smooth coefficient `A`
supported in a fixed compact set `K ⊆ ℝᵈ` (`d = 4`) whose words of order `≤ 3` are bounded by `M`,
and a smooth compactly supported `u` whose words of order `≤ 2` are bounded by `N`, every ordered
word of order `≤ 2` of `x ↦ A x (u x)` is in `L²` with `L²` size at most `C M N`.

Morrey (`H3 → C⁰`, `FiniteWordEmbeddings.exists_uniform_word_sup`) handles the undifferentiated
coefficient, `H1 ⊂ L⁴` (`FiniteWordEmbeddings.exists_uniform_word_L4`) the rest; the Leibniz
interface is `S03LeibnizWords.product_words_le_of_mixed`. This is
`FiniteMixedProducts.exists_uniform_mixed_word_bound` at levels `(3, 2)`.

Transplanted from the pi-products scout probe `scoutpi-8`.
-/

noncomputable section
open MeasureTheory IndexTheory.Index OrderedWordNorm FiniteMixedProducts FiniteWordEmbeddings
open scoped ContDiff ENNReal

namespace IndexTheory.Index.S03Pi2Euclid

variable {d : ℕ} {F G : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
local notation "E" => EuclideanSpace ℝ (Fin d)

private local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- **Π2, Euclidean core.** One constant before all inputs: for a smooth coefficient `A`
supported in the compact set `K` with `WordL2Bound 3 A M` and a smooth compactly supported `u`
with `WordL2Bound 2 u N`, every ordered word of order `≤ 2` of `x ↦ A x (u x)` is in `L²` with
`L²` size at most `C M N`. -/
theorem exists_pi2_word_bound [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] (hd : d = 4)
    (K : Set E) (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : E → F →L[ℝ] G) (u : E → F),
      ContDiff ℝ ∞ A → ContDiff ℝ ∞ u → tsupport A ⊆ K → HasCompactSupport u →
      ∀ (M N : ℝ), 0 ≤ M → 0 ≤ N → WordL2Bound 3 A M → WordL2Bound 2 u N →
      ∀ r, r ≤ 2 → ∀ α : Fin r → Fin d,
        MemLp (orderedPartial r α (fun x => A x (u x))) 2 volume ∧
        l2Size (orderedPartial r α (fun x => A x (u x))) ≤ C * M * N := by
  obtain ⟨S, hS, hSup⟩ := exists_uniform_word_sup (F := F →L[ℝ] G) hd K hK
  obtain ⟨P, hP, hFourA⟩ := exists_uniform_word_L4 (F := F →L[ℝ] G) hd
  obtain ⟨Q, hQ, hFourU⟩ := exists_uniform_word_L4 (F := F) hd
  refine ⟨8 * (S + P * Q), by positivity, ?_⟩
  intro A u hA hu hAK huc M N hM hN hAb hUb
  have hAc : HasCompactSupport A := hK.of_isClosed_subset (isClosed_tsupport _) hAK
  have hmix : ∀ r s, r + s ≤ 2 → ∀ (α : Fin r → Fin d) (β : Fin s → Fin d),
      MemLp (fun x => orderedPartial r α A x (orderedPartial s β u x)) 2 volume ∧
      l2Size (fun x => orderedPartial r α A x (orderedPartial s β u x)) ≤
        (S + P * Q) * M * N := by
    intro r s hrs α β
    by_cases hr : r = 0
    · subst hr
      have hs := hSup A hA hAK 3 M hAb 0 (by omega) α
      have hi := apply_sup_L2_bound
        ((contDiff_orderedPartial 0 α hA).continuous.aestronglyMeasurable)
        (memLp_orderedPartial s β hu huc) (mul_nonneg hS hM) hs
      refine ⟨hi.1, hi.2.trans ?_⟩
      calc S * M * l2Size (orderedPartial s β u) ≤ S * M * N :=
            mul_le_mul_of_nonneg_left (hUb s (by omega) β) (mul_nonneg hS hM)
        _ ≤ (S + P * Q) * M * N := by
            gcongr; exact le_add_of_nonneg_right (mul_nonneg hP hQ)
    · obtain ⟨hA4, hA4b⟩ := hFourA A hA hAc 3 M hAb r (by omega) α
      obtain ⟨hu4, hu4b⟩ := hFourU u hu huc 2 N hUb s (by omega) β
      have hi := apply_L4_bound hA4 hu4
      refine ⟨hi.1, hi.2.trans ?_⟩
      calc ‖hA4.toLp _‖ * ‖hu4.toLp _‖ ≤ (P * M) * (Q * N) :=
            mul_le_mul hA4b hu4b (norm_nonneg _) (mul_nonneg hP hM)
        _ = (P * Q) * M * N := by ring
        _ ≤ (S + P * Q) * M * N := by gcongr; exact le_add_of_nonneg_left hS
  have h := S03LeibnizWords.product_words_le_of_mixed hA hu 2 (by norm_num) _ hmix
  intro r hr α
  exact ⟨(h r hr α).1, (h r hr α).2.trans_eq (by ring)⟩

end IndexTheory.Index.S03Pi2Euclid
#lint- only unusedArguments simpNF checkType synTaut

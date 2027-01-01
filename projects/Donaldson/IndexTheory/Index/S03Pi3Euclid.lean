import IndexTheory.Index.S03LeibnizWords
import Mathlib.Tactic.Linter

/-!
# S03 products: the Euclidean core of Π3 (tame `H3` product)

`exists_tame_bilinear_word_bound`: one constant before all inputs, such that for a constant
bilinear map `B` and smooth compactly supported `v`, `u` on `ℝᵈ` with `d = 4`, every ordered word
of order `≤ 3` of `x ↦ B (v x) (u x)` is bounded in `L²` by
`C ((sup v + N₂ v) N₃ u + N₃ v (sup u + N₂ u))`.

The proof uses the Leibniz interface `S03LeibnizWords.product_words_le_of_mixed`, Codex's `L⁴`
word embedding `FiniteWordEmbeddings.exists_uniform_word_L4`, and the two Hölder pairings
`S03LeibnizWords.apply_L2_sup_bound` and `FiniteMixedProducts.apply_sup_L2_bound`. No
interpolation is needed.

Transplanted from the pi-products scout probe `scoutpi-6e`; its shared part,
`apply_L2_sup_bound`, now lives in `S03LeibnizWords`.
-/

noncomputable section
open MeasureTheory IndexTheory.Index OrderedWordNorm FiniteMixedProducts FiniteWordEmbeddings
open scoped ContDiff ENNReal

namespace IndexTheory.Index.S03Pi3Euclid

variable {d : ℕ} {W F G : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
local notation "E" => EuclideanSpace ℝ (Fin d)

private local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- **Π3, Euclidean core (tame).** One constant before all inputs: for a constant bilinear `B`
and smooth compactly supported `v`, `u` on `ℝ⁴`, every ordered word of order `≤ 3` of
`x ↦ B (v x) (u x)` is bounded in `L²` by
`C ((sup v + N₂ v) N₃ u + N₃ v (sup u + N₂ u))`. -/
theorem exists_tame_bilinear_word_bound [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    (B : W →L[ℝ] F →L[ℝ] G) (hd : d = 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : E → W) (u : E → F),
      ContDiff ℝ ∞ v → ContDiff ℝ ∞ u → HasCompactSupport v → HasCompactSupport u →
      ∀ (Sv Su N2v N3v N2u N3u : ℝ), 0 ≤ Sv → 0 ≤ Su → 0 ≤ N2v → 0 ≤ N3v → 0 ≤ N2u →
      0 ≤ N3u → (∀ x, ‖v x‖ ≤ Sv) → (∀ x, ‖u x‖ ≤ Su) →
      WordL2Bound 2 v N2v → WordL2Bound 3 v N3v → WordL2Bound 2 u N2u → WordL2Bound 3 u N3u →
      ∀ r, r ≤ 3 → ∀ α : Fin r → Fin d,
        MemLp (orderedPartial r α (fun x => B (v x) (u x))) 2 volume ∧
        l2Size (orderedPartial r α (fun x => B (v x) (u x))) ≤
          C * ((Sv + N2v) * N3u + N3v * (Su + N2u)) := by
  obtain ⟨P, hP, hFourA⟩ := exists_uniform_word_L4 (F := F →L[ℝ] G) hd
  obtain ⟨Q, hQ, hFourU⟩ := exists_uniform_word_L4 (F := F) hd
  let K : ℝ := ‖B‖ * (1 + P * Q)
  have hK : 0 ≤ K := mul_nonneg (ContinuousLinearMap.opNorm_nonneg B) (by positivity)
  refine ⟨8 * K, by positivity, ?_⟩
  intro v u hv hu hvc huc Sv Su N2v N3v N2u N3u hSv hSu hN2v hN3v hN2u hN3u hvS huS
    h2v h3v h2u h3u
  let A : E → F →L[ℝ] G := fun x => B (v x)
  have hA : ContDiff ℝ ∞ A := B.contDiff.comp hv
  have hAc : HasCompactSupport A := hvc.comp_left B.map_zero
  have h2A : WordL2Bound 2 A (‖B‖ * N2v) := wordL2Bound_clm B hv hvc h2v
  have h3A : WordL2Bound 3 A (‖B‖ * N3v) := wordL2Bound_clm B hv hvc h3v
  have hAS : ∀ x, ‖A x‖ ≤ ‖B‖ * Sv := fun x =>
    (B.le_opNorm (v x)).trans (mul_le_mul_of_nonneg_left (hvS x) (norm_nonneg _))
  set T := K * ((Sv + N2v) * N3u + N3v * (Su + N2u)) with hTdef
  have hBn := ContinuousLinearMap.opNorm_nonneg B
  have hmix : ∀ r s, r + s ≤ 3 → ∀ (α : Fin r → Fin d) (β : Fin s → Fin d),
      MemLp (fun x => orderedPartial r α A x (orderedPartial s β u x)) 2 volume ∧
      l2Size (fun x => orderedPartial r α A x (orderedPartial s β u x)) ≤ T := by
    intro r s hrs α β
    by_cases hs : s = 0
    · subst hs
      -- `∂^r A` in `L²` against `sup u`
      have hi := S03LeibnizWords.apply_L2_sup_bound (memLp_orderedPartial r α hA hAc)
        hu.continuous.aestronglyMeasurable hSu huS
      refine ⟨hi.1, hi.2.trans ?_⟩
      have hw := h3A r (by omega) α
      calc l2Size (orderedPartial r α A) * Su ≤ (‖B‖ * N3v) * Su :=
            mul_le_mul_of_nonneg_right hw hSu
        _ ≤ T := by rw [hTdef]; nlinarith [mul_nonneg hN3v hSu, mul_nonneg hN3v hN2u,
            mul_nonneg (mul_nonneg hBn hP) hQ, mul_nonneg (add_nonneg hSv hN2v) hN3u,
            mul_nonneg hBn (mul_nonneg (add_nonneg hSv hN2v) hN3u),
            mul_nonneg hBn (mul_nonneg hN3v hN2u),
            mul_nonneg (mul_nonneg hBn (mul_nonneg hP hQ)) (mul_nonneg (add_nonneg hSv hN2v) hN3u),
            mul_nonneg (mul_nonneg hBn (mul_nonneg hP hQ)) (mul_nonneg hN3v (add_nonneg hSu hN2u))]
    by_cases hr : r = 0
    · subst hr
      -- `sup A` against `∂^s u` in `L²`
      have hi := apply_sup_L2_bound hA.continuous.aestronglyMeasurable
        (memLp_orderedPartial s β hu huc) (mul_nonneg hBn hSv) hAS
      refine ⟨hi.1, hi.2.trans ?_⟩
      have hw := h3u s (by omega) β
      calc ‖B‖ * Sv * l2Size (orderedPartial s β u) ≤ ‖B‖ * Sv * N3u :=
            mul_le_mul_of_nonneg_left hw (mul_nonneg hBn hSv)
        _ ≤ T := by rw [hTdef]; nlinarith [mul_nonneg hSv hN3u, mul_nonneg hN2v hN3u,
            mul_nonneg (mul_nonneg hBn hP) hQ, mul_nonneg (add_nonneg hSv hN2v) hN3u,
            mul_nonneg hBn (mul_nonneg hN2v hN3u),
            mul_nonneg hBn (mul_nonneg hN3v (add_nonneg hSu hN2u)),
            mul_nonneg (mul_nonneg hBn (mul_nonneg hP hQ)) (mul_nonneg (add_nonneg hSv hN2v) hN3u),
            mul_nonneg (mul_nonneg hBn (mul_nonneg hP hQ)) (mul_nonneg hN3v (add_nonneg hSu hN2u))]
    -- both factors differentiated: `L⁴ × L⁴`
    have hr2 : r ≤ 2 := by omega
    have hs2 : s ≤ 2 := by omega
    by_cases hs1 : s = 1
    · -- `‖∂^r A‖_{L⁴} ≤ P ‖B‖ N₃ v` (`r + 1 ≤ 3`), `‖∂u‖_{L⁴} ≤ Q N₂ u`
      obtain ⟨hA4, hA4b⟩ := hFourA A hA hAc 3 (‖B‖ * N3v) h3A r (by omega) α
      obtain ⟨hu4, hu4b⟩ := hFourU u hu huc 2 N2u h2u s (by omega) β
      have hi := apply_L4_bound hA4 hu4
      refine ⟨hi.1, hi.2.trans ?_⟩
      calc ‖hA4.toLp _‖ * ‖hu4.toLp _‖ ≤ (P * (‖B‖ * N3v)) * (Q * N2u) :=
            mul_le_mul hA4b hu4b (norm_nonneg _) (by positivity)
        _ ≤ T := by rw [hTdef]; nlinarith [mul_nonneg hN3v hN2u, mul_nonneg hN3v hSu,
            mul_nonneg (mul_nonneg hBn hP) hQ, mul_nonneg (add_nonneg hSv hN2v) hN3u,
            mul_nonneg hBn (mul_nonneg (add_nonneg hSv hN2v) hN3u),
            mul_nonneg hBn (mul_nonneg hN3v (add_nonneg hSu hN2u)),
            mul_nonneg (mul_nonneg hBn (mul_nonneg hP hQ)) (mul_nonneg (add_nonneg hSv hN2v) hN3u),
            mul_nonneg (mul_nonneg hBn (mul_nonneg hP hQ)) (mul_nonneg hN3v hSu)]
    · -- `s = 2`, `r = 1`: `‖∂A‖_{L⁴} ≤ P ‖B‖ N₂ v`, `‖∂²u‖_{L⁴} ≤ Q N₃ u`
      obtain ⟨hA4, hA4b⟩ := hFourA A hA hAc 2 (‖B‖ * N2v) h2A r (by omega) α
      obtain ⟨hu4, hu4b⟩ := hFourU u hu huc 3 N3u h3u s (by omega) β
      have hi := apply_L4_bound hA4 hu4
      refine ⟨hi.1, hi.2.trans ?_⟩
      calc ‖hA4.toLp _‖ * ‖hu4.toLp _‖ ≤ (P * (‖B‖ * N2v)) * (Q * N3u) :=
            mul_le_mul hA4b hu4b (norm_nonneg _) (by positivity)
        _ ≤ T := by rw [hTdef]; nlinarith [mul_nonneg hN2v hN3u, mul_nonneg hSv hN3u,
            mul_nonneg (mul_nonneg hBn hP) hQ, mul_nonneg (add_nonneg hSv hN2v) hN3u,
            mul_nonneg hBn (mul_nonneg (add_nonneg hSv hN2v) hN3u),
            mul_nonneg hBn (mul_nonneg hN3v (add_nonneg hSu hN2u)),
            mul_nonneg (mul_nonneg hBn (mul_nonneg hP hQ)) (mul_nonneg hSv hN3u),
            mul_nonneg (mul_nonneg hBn (mul_nonneg hP hQ)) (mul_nonneg hN3v (add_nonneg hSu hN2u))]
  have h := S03LeibnizWords.product_words_le_of_mixed hA hu 3 le_rfl T hmix
  intro r hr α
  refine ⟨(h r hr α).1, (h r hr α).2.trans_eq ?_⟩
  rw [hTdef]
  ring

end IndexTheory.Index.S03Pi3Euclid
#lint- only unusedArguments simpNF checkType synTaut

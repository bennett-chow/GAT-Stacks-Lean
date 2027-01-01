import IndexTheory.Index.FiniteMixedProducts
import Mathlib.Tactic.Linter

/-!
# S03 products: the Leibniz word interface

Shared Euclidean tools for the product estimates Π1–Π3 (`S03Products.TameProductInput`), in
Codex's ordered-word language (`OrderedWordNorm.orderedPartial`, `l2Size`):

* `product_words_le_of_mixed`: every ordered word of order `r ≤ j ≤ 3` of `x ↦ A x (u x)` is
  bounded in `L²` by `8 T` once every mixed term `∂^α A (∂^β u)` with `|α| + |β| ≤ j` is bounded
  by `T`. This is the body of `FiniteMixedProducts.exists_uniform_ordered_product_bound` with the
  mixed-term bound abstracted, so that Π1 (`j = 1`), Π2 (`j = 2`) and Π3 (`j = 3`) supply their
  own Hölder, Sobolev and interpolation bounds for the mixed terms.
* `apply_L2_sup_bound`: the `L² × sup` Hölder pairing with the bounded factor on the right (the
  mirror of `FiniteMixedProducts.apply_sup_L2_bound`).

Transplanted from the pi-products scout probes `scoutpi-5` and `scoutpi-6e`.
-/

noncomputable section
open MeasureTheory IndexTheory.Index OrderedWordNorm FiniteMixedProducts
open scoped ContDiff

namespace IndexTheory.Index.S03LeibnizWords

variable {d : ℕ} {F G : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
local notation "E" => EuclideanSpace ℝ (Fin d)

omit [NormedSpace ℝ G] in
private theorem add_bound {f g : E → G} {P Q : ℝ}
    (hf : MemLp f 2 volume ∧ l2Size f ≤ P)
    (hg : MemLp g 2 volume ∧ l2Size g ≤ Q) :
    MemLp (fun x => f x + g x) 2 volume ∧ l2Size (fun x => f x + g x) ≤ P + Q := by
  refine ⟨hf.1.add hg.1, ?_⟩
  have hh := norm_add_le (hf.1.toLp f) (hg.1.toLp g)
  rw [← MemLp.toLp_add, Lp.norm_toLp, Lp.norm_toLp, Lp.norm_toLp] at hh
  exact hh.trans (add_le_add hf.2 hg.2)

/-- **Leibniz with an abstract mixed-term bound.** -/
theorem product_words_le_of_mixed {A : E → F →L[ℝ] G} {u : E → F}
    (hA : ContDiff ℝ ∞ A) (hu : ContDiff ℝ ∞ u) (j : ℕ) (hj : j ≤ 3) (T : ℝ)
    (hmix : ∀ r s, r + s ≤ j → ∀ (α : Fin r → Fin d) (β : Fin s → Fin d),
      MemLp (fun x => orderedPartial r α A x (orderedPartial s β u x)) 2 volume ∧
      l2Size (fun x => orderedPartial r α A x (orderedPartial s β u x)) ≤ T) :
    ∀ r, r ≤ j → ∀ α : Fin r → Fin d,
      MemLp (orderedPartial r α (fun x => A x (u x))) 2 volume ∧
      l2Size (orderedPartial r α (fun x => A x (u x))) ≤ 8 * T := by
  intro r hr α
  have hT : 0 ≤ T :=
    (ENNReal.toReal_nonneg).trans (hmix 0 0 (by omega) (fun i => Fin.elim0 i)
      (fun i => Fin.elim0 i)).2
  have hr3 : r ≤ 3 := hr.trans hj
  interval_cases r
  · have h := hmix 0 0 (by omega) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    refine ⟨h.1, h.2.trans ?_⟩
    linarith
  · have h0 := hmix 0 1 (by omega) (fun i => Fin.elim0 i) ![α 0]
    have h1 := hmix 1 0 (by omega) ![α 0] (fun i => Fin.elim0 i)
    have he : orderedPartial 1 α (fun x => A x (u x)) =
        fun x => A x (orderedPartial 1 ![α 0] u x) + orderedPartial 1 ![α 0] A x (u x) := by
      funext x
      change fderiv ℝ (fun y => A y (u y)) x _ = _
      rw [fderiv_clm_apply (hA.differentiable (by simp) x) (hu.differentiable (by simp) x)]
      rfl
    rw [he]
    have h := add_bound h0 h1
    refine ⟨h.1, h.2.trans ?_⟩
    linarith
  · have h0 := hmix 0 2 (by omega) (fun i => Fin.elim0 i) ![α 0, α 1]
    have h1 := hmix 1 1 (by omega) ![α 1] ![α 0]
    have h2 := hmix 1 1 (by omega) ![α 0] ![α 1]
    have h3 := hmix 2 0 (by omega) ![α 0, α 1] (fun i => Fin.elim0 i)
    have he : orderedPartial 2 α (fun x => A x (u x)) =
        fun x => A x (orderedPartial 2 ![α 0,α 1] u x) +
          orderedPartial 1 ![α 1] A x (orderedPartial 1 ![α 0] u x) +
          orderedPartial 1 ![α 0] A x (orderedPartial 1 ![α 1] u x) +
          orderedPartial 2 ![α 0,α 1] A x (u x) := by
      funext x
      exact SecondMatrixProduct.second_product_rule hA hu _ _ x
    rw [he]
    have h := add_bound (add_bound (add_bound h0 h1) h2) h3
    refine ⟨h.1, h.2.trans ?_⟩
    linarith
  · have h0 := hmix 0 3 (by omega) (fun i => Fin.elim0 i) ![α 0,α 1,α 2]
    have h1 := hmix 1 2 (by omega) ![α 2] ![α 0,α 1]
    have h2 := hmix 1 2 (by omega) ![α 1] ![α 0,α 2]
    have h3 := hmix 2 1 (by omega) ![α 1,α 2] ![α 0]
    have h4 := hmix 1 2 (by omega) ![α 0] ![α 1,α 2]
    have h5 := hmix 2 1 (by omega) ![α 0,α 2] ![α 1]
    have h6 := hmix 2 1 (by omega) ![α 0,α 1] ![α 2]
    have h7 := hmix 3 0 (by omega) ![α 0,α 1,α 2] (fun i => Fin.elim0 i)
    have he : orderedPartial 3 α (fun x => A x (u x)) =
        fun x => A x (orderedPartial 3 ![α 0,α 1,α 2] u x) +
          orderedPartial 1 ![α 2] A x (orderedPartial 2 ![α 0,α 1] u x) +
          orderedPartial 1 ![α 1] A x (orderedPartial 2 ![α 0,α 2] u x) +
          orderedPartial 2 ![α 1,α 2] A x (orderedPartial 1 ![α 0] u x) +
          orderedPartial 1 ![α 0] A x (orderedPartial 2 ![α 1,α 2] u x) +
          orderedPartial 2 ![α 0,α 2] A x (orderedPartial 1 ![α 1] u x) +
          orderedPartial 2 ![α 0,α 1] A x (orderedPartial 1 ![α 2] u x) +
          orderedPartial 3 ![α 0,α 1,α 2] A x (u x) := by
      funext x
      exact ThirdMatrixProduct.third_product_rule hA hu _ _ _ x
    rw [he]
    have h := add_bound (add_bound (add_bound (add_bound (add_bound (add_bound (add_bound
      h0 h1) h2) h3) h4) h5) h6) h7
    refine ⟨h.1, h.2.trans_eq ?_⟩
    ring

/-- `L² × sup` Hölder pairing with the bounded factor on the right. -/
theorem apply_L2_sup_bound {A : E → F →L[ℝ] G} {u : E → F}
    (hA : MemLp A 2 volume) (hu : AEStronglyMeasurable u volume)
    {S : ℝ} (hS : 0 ≤ S) (hbound : ∀ x, ‖u x‖ ≤ S) :
    MemLp (fun x => A x (u x)) 2 volume ∧
      l2Size (fun x => A x (u x)) ≤ l2Size A * S := by
  have hmeas : AEStronglyMeasurable (fun x => A x (u x)) volume :=
    (ContinuousLinearMap.id ℝ (F →L[ℝ] G)).continuous₂.comp_aestronglyMeasurable
      (hA.aestronglyMeasurable.prodMk hu)
  have hle : ∀ x, ‖A x (u x)‖ ≤ S * ‖A x‖ := fun x =>
    ((A x).le_opNorm (u x)).trans (by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hbound x) (norm_nonneg _))
  have hp : MemLp (fun x => A x (u x)) 2 volume :=
    hA.of_le_mul hmeas (Filter.Eventually.of_forall hle)
  refine ⟨hp, ?_⟩
  have he := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmeas (Filter.Eventually.of_forall hle) 2
  have hn := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hA.eLpNorm_ne_top) he
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hS] at hn
  linarith

end IndexTheory.Index.S03LeibnizWords
#lint- only unusedArguments simpNF checkType synTaut

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Continuity of jets under fixed smooth composition

The finite Faa di Bruno formula preserves continuous parameter dependence of
genuine derivatives. Parameters range over an arbitrary topological space;
no differentiable parameter structure or sequential convergence surrogate is used.
-/

open Set
open scoped ContDiff

variable {E F G P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace P]

namespace FormalMultilinearSeries

/-- A Taylor composition coefficient uses only input coefficients up to its order. -/
theorem continuous_taylorComp_of_le
    (p : P → FormalMultilinearSeries ℝ E F)
    (q : P → FormalMultilinearSeries ℝ F G) (n : ℕ)
    (hp : ∀ j ≤ n, Continuous (fun x => p x j))
    (hq : ∀ j ≤ n, Continuous (fun x => q x j)) :
    Continuous (fun x => (q x).taylorComp (p x) n) := by
  apply continuous_finsetSum
  intro c _
  let B := c.compAlongOrderedFinpartitionL ℝ E F G
  change Continuous ((fun z => B z.1 z.2) ∘
    (fun x => (q x c.length, fun i => p x (c.partSize i))))
  exact B.continuous_uncurry_of_multilinear.comp
    ((hq c.length c.length_le).prodMk
      (continuous_pi fun i => hp (c.partSize i) (c.partSize_le i)))

/-- Each coefficient of Taylor composition depends continuously on continuous
families of the two formal multilinear series. -/
theorem continuous_taylorComp (p : P → FormalMultilinearSeries ℝ E F)
    (q : P → FormalMultilinearSeries ℝ F G)
    (hp : ∀ j, Continuous (fun x => p x j))
    (hq : ∀ j, Continuous (fun x => q x j)) (n : ℕ) :
    Continuous (fun x => (q x).taylorComp (p x) n) := by
  exact continuous_taylorComp_of_le p q n (fun j _ => hp j) (fun j _ => hq j)

end FormalMultilinearSeries

/-- Joint continuity of all derivatives of a smooth family on an open set is
preserved by precomposition with a fixed smooth map of open sets. -/
theorem continuous_iteratedFDerivWithin_comp_right {s : Set E} {t : Set F}
    (hs : IsOpen s) (ht : IsOpen t) {φ : E → F}
    (hφ : ContDiffOn ℝ ∞ φ s) (hφt : MapsTo φ s t)
    {f : P → F → G} (hf : ∀ p, ContDiffOn ℝ ∞ (f p) t)
    (hjet : ∀ j, Continuous (fun q : P × t =>
      iteratedFDerivWithin ℝ j (f q.1) t q.2)) (n : ℕ) :
    Continuous (fun q : P × s =>
      iteratedFDerivWithin ℝ n (f q.1 ∘ φ) s q.2) := by
  let φ' : C(s, t) := ⟨fun x => ⟨φ x, hφt x.property⟩,
    (continuousOn_iff_continuous_domRestrict.mp hφ.continuousOn).subtype_mk _⟩
  have hc : Continuous (fun q : P × s => (q.1, φ' q.2)) :=
    continuous_fst.prodMk (φ'.continuous.comp continuous_snd)
  have hout (j : ℕ) : Continuous (fun q : P × s =>
      ftaylorSeriesWithin ℝ (f q.1) t (φ q.2) j) :=
    (hjet j).comp hc
  have hin (j : ℕ) : Continuous (fun q : P × s =>
      ftaylorSeriesWithin ℝ φ s q.2 j) :=
    (continuousOn_iff_continuous_domRestrict.mp
      (hφ.continuousOn_iteratedFDerivWithin (by simp) hs.uniqueDiffOn)).comp continuous_snd
  refine (FormalMultilinearSeries.continuous_taylorComp
    (fun q : P × s => ftaylorSeriesWithin ℝ φ s q.2)
    (fun q : P × s => ftaylorSeriesWithin ℝ (f q.1) t (φ q.2)) hin hout n).congr ?_
  intro q
  exact (iteratedFDerivWithin_comp ((hf q.1) _ (hφt q.2.property))
    (hφ _ q.2.property) ht.uniqueDiffOn hs.uniqueDiffOn q.2.property hφt (by simp)).symm

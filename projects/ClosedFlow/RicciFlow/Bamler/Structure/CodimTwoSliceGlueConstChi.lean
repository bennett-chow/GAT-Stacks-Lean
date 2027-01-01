/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoSliceWindowChildrenProof

/-! # The constant-`χ` defect of the unprimed function-limit transfer clauses

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, lines 5800–5838; Bamler II, Theorem 9.31.

The statements `CodimTwoSliceGlueIdentifyStatementGen`,
`CodimTwoSliceGlueIdentifyWindowStatementGen` and `CodimTwoSliceWindowLimitEmbedStatementGen`
end with a transfer `L.FunctionLimit Q χ q → L'.FunctionLimit Q (ψ ∘ χ) q` for **every**
`χ : ℕ → ℕ`. This file formalizes why that clause is not a limit statement:

* `SliceConvergence.functionLimit_const_iff`: along a constant index sequence `χ ≡ k`, a
  function limit is exactly the identity `Q_{φ k} ∘ L.chart k = q` on all of `N` (with `q`
  smooth);
* `SliceConvergence.range_subset_of_transfer`: the transfer clause, used at constant `χ` with
  an indicator-type `Q`, forces `L'.chart (ψ k) N ⊆ L.chart k N` for **every** index `k`;
* `codimTwoSliceGlueIdentifyWindow_range_subset`: hence the unprimed window statement forces
  `L'.chart (ψ k) x ∈ range (D.map (ψ k))` for every `k` and **every** `x : N`, including
  points off `L'.domain (ψ k)`, where no field of `SliceConvergence` constrains `L'.chart`.

**Why the unprimed clause is false (paper level).** Changing `L'.chart k` at one point
`x_k ∉ L'.domain k` with `x_k` escaping every compact set (in a non-compact `N`) to a point
outside `range (D.map k)` (the rows are larger than any `ℛ*`-image) yields another slice
convergence `L''` (all fields of `SliceConvergence` only read `chart k` near compacta, which
eventually avoid `x_k`), and for it the conclusion above fails at every index. Building an
explicit bad-row sequence, its limit and glued maps to instantiate this in Lean is out of reach
here; this file formalizes the degeneration, which is what the primed siblings
(`CodimTwoSliceGlueIdentifyStrictProof.lean`, `StrictMono χ`) remove.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Calculus.Compactness
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Const

variable {Y : ℝ} {X : ℕ → LimitRow.{u} E Y} {t : ℝ} {d : ℕ} {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
  {g : SmoothRiemannianMetric (𝓡 d) N}

/-- **A function limit along a constant index sequence is an exact identity.** -/
theorem SliceConvergence.functionLimit_const_iff {φ : ℕ → ℕ} (L : SliceConvergence X φ t g)
    (Q : ∀ i, (X i).M → ℝ) (k : ℕ) (q : N → ℝ) :
    L.FunctionLimit Q (fun _ => k) q ↔
      ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ q ∧ ∀ x, Q (φ k) (L.chart k x) = q x := by
  refine ⟨fun h => ⟨h.1, L.functionLimit_const_eq h⟩, fun h => ⟨h.1, fun c _ => ?_⟩⟩
  intro K _ _ p ε hε
  refine ⟨0, fun _ _ r _ z _ => ?_⟩
  simp only [mapDerivNorm, h.2, sub_self, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
  exact hε.le

/-- **The unprimed transfer clause forces a range inclusion at every index.** If function
limits along `L` transfer to `L'` along `ψ ∘ χ` for every `χ` (constant ones included), then
`L'.chart (ψ k)` takes values in the range of `L.chart k` everywhere on `N`, for every `k`. -/
theorem SliceConvergence.range_subset_of_transfer {φ ψ : ℕ → ℕ}
    (L : SliceConvergence X (fun i => φ (ψ i)) t g) (L' : SliceConvergence X φ t g)
    (hT : ∀ (Q : ∀ i, (X i).M → ℝ) (χ : ℕ → ℕ) (q : N → ℝ),
      L.FunctionLimit Q χ q → L'.FunctionLimit Q (fun i => ψ (χ i)) q) (k : ℕ) (x : N) :
    ∃ x', L.chart k x' = L'.chart (ψ k) x := by
  classical
  let Q : ∀ i, (X i).M → ℝ := fun i z => if ∃ x', HEq (L.chart k x') z then 0 else 1
  have hL : L.FunctionLimit Q (fun _ => k) (fun _ => 0) :=
    (L.functionLimit_const_iff Q k _).2 ⟨contMDiff_const, fun x' => ite_eq_left ⟨x', HEq.rfl⟩⟩
  have h0 : Q (φ (ψ k)) (L'.chart (ψ k) x) = 0 :=
    L'.functionLimit_const_eq (k := ψ k) (hT Q _ _ hL) x
  by_contra hne
  have h1 : Q (φ (ψ k)) (L'.chart (ψ k) x) = 1 := by
    refine ite_eq_right ?_
    rintro ⟨x', hx'⟩
    exact hne ⟨x', eq_of_heq hx'⟩
  rw [h0] at h1
  exact zero_ne_one h1

end Const

/-- **The unprimed window statement forces `L'.chart` into the glued maps everywhere.** Under
`CodimTwoSliceGlueIdentifyWindowStatementGen`, every slice convergence `L'` at a window time
`-a` admits `ψ` with `L'.chart (ψ k) x ∈ range (D.map (ψ k))` for all `k` and all `x : N`,
including points off `L'.domain (ψ k)`. This is the exact-identity defect at constant `χ`. -/
theorem codimTwoSliceGlueIdentifyWindow_range_subset {n : ℕ}
    (hW : CodimTwoSliceGlueIdentifyWindowStatementGen.{u} E n) [NeZero (Module.finrank ℝ E)]
    (hE : Module.finrank ℝ E = n) (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ) (δ : ℕ → ℝ)
    (htol : Tendsto (fun i => (X i).tolerance) atTop (𝓝 0)) (hδ : Tendsto δ atTop (𝓝 0))
    (hsplit : ∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i))
    (hst : ∀ᶠ i in atTop, IsAlmostStatic (X i).S (X i).K (X i).T (δ i) 1 (X i).p)
    (hss : ∀ᶠ i in atTop, IsAlmostSelfsimilar (X i).S (X i).K (X i).T (δ i) 1 (X i).p)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
        (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ)))
    (hRC : IsBadRowSlabLimit X φ R C) (w : ℝ) (M : ℕ)
    (hlt : ∀ k, (X (φ (k + M))).toLimitRow.shiftStart < w)
    (hS : Setting (limitRowWindow (fun i => (X i).toLimitRow) φ R M w)
      (limitRowWindowCorrespondence (fun i => (X i).toLimitRow) φ R C M w)
      (∅ ∩ Ioo w 0) (bamlerHn (Module.finrank ℝ E)))
    (hI : ∀ o, (limitRowWindow (fun i => (X i).toLimitRow) φ R M w o).times.OrdConnected)
    (hIn : ∀ o, (limitRowWindow (fun i => (X i).toLimitRow) φ R M w o).times.Nontrivial)
    (hcompat : RegularPartsCompatible (limitRowWindow (fun i => (X i).toLimitRow) φ R M w))
    (κ : ℕ → ℕ) (hκ : StrictMono κ) (a : ℝ) (ha : a ∈ Ioo (1 : ℝ) 2)
    (N : Type u) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] [T2Space N] [SigmaCompactSpace N]
    (g : SmoothRiemannianMetric (𝓡 n) N)
    (L' : SliceConvergence (fun i => (X i).toLimitRow) (fun i => φ (κ i)) (-a) g)
    (D : LimitRowSpacetimeMapsAlong' (fun i => (X i).toLimitRow) φ R C M w hI hIn hcompat κ)
    (hwa : w < -a) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ k (x : N), ∃ z, D.map (ψ k) z = L'.chart (ψ k) x := by
  obtain ⟨ψ, hψ, D', ι, L, hD', hchart, -, -, hT⟩ :=
    hW hE Y X y δ htol hδ hsplit hst hss φ R C hRC w M hlt hS hI hIn hcompat κ hκ a ha N g L'
      D hwa
  have hmem : -a ∈ Ioo w 0 := ⟨hwa, by linarith [ha.1]⟩
  have hD := hD' hmem
  subst hD
  refine ⟨ψ, hψ, fun k x => ?_⟩
  obtain ⟨x', hx'⟩ := SliceConvergence.range_subset_of_transfer (φ := fun j => φ (κ j)) L L' hT
    k x
  exact ⟨ι x', (hchart k x').symm.trans hx'⟩

end RicciFlow.Bamler.Structure

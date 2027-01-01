/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowSpacetimeMassLocal

/-! # Mass capture for the glued maps (`LimitRowSpacetimeMassCaptureStatement`)

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31(a)).

`limitRowSpacetimeMassCapture : LimitRowSpacetimeMassCaptureStatement E`, with no children.

Proof. Cover the compact `K ⊆ ℛ*_t` by finitely many open sets `O` of
`LimitRowSpacetimeMaps.exists_local_capture`, and induct on the number of sets: for a compact
`C` covered by `O ∪ O₁ ∪ ⋯ ∪ O_n`, the compact `C ∖ O` is covered by `O₁, …, O_n`, and
`C ∩ O` is approximated from inside by a compact `F` (`ν^∞_t` is a finite Borel measure on a
metric space, hence weakly regular). Eventually `C ⊆ U_k`, where `ψ_k` is injective, so
`ψ_k(C ∖ O)` and `ψ_k(F)` are disjoint, and
`ν^∞_t(C) ≤ ν^∞_t(F) + ν^∞_t(C ∖ O) + δ/3 ≤ ν^k(ψ_k(F) ∪ ψ_k(C ∖ O)) + δ ≤ ν^k(ψ_k(C)) + δ`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : MeasurableSpace X.M := borel _
private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : BorelSpace X.M := ⟨rfl⟩

/-- **Mass capture (Theorem 9.31(a), integrated)**, with no children. -/
theorem limitRowSpacetimeMassCapture : LimitRowSpacetimeMassCaptureStatement.{u} E := by
  intro _ Y Z φ R C M a hI hIn hcompat D t K hK hKs ε hε
  classical
  set μ : Measure (R.flow.Slice t) := (R.conjugate.probability t : Measure (R.flow.Slice t))
    with hμ
  set ψ : ∀ k, R.flow.Slice t → (Z (φ k)).M := fun k y => D.map k ⟨t, y⟩ with hψ
  set ν : ∀ k, Measure (Z (φ k)).M := fun k =>
    conjugateKernelMeasure (Z (φ k)).S.base.metric (Z (φ k)).K (Z (φ k)).T (Z (φ k)).p
      ((Z (φ k)).T + t) with hν
  choose O hO hyO hcap using fun y (hy : y ∈ K) => D.exists_local_capture t K hKs y hy
  have hcont := R.flow.continuous_sliceInclusion t (isLeftAccumulationTime_of_pair R t)
  -- eventual disjointness of images of disjoint subsets of a compact subset of `K`
  have hdisj : ∀ C' : Set (R.flow.Slice t), IsCompact C' → C' ⊆ K → ∀ᶠ k in atTop,
      ∀ A ⊆ C', ∀ F ⊆ C', Disjoint A F → Disjoint (ψ k '' A) (ψ k '' F) := by
    intro C' hC' hC'K
    have hsub : (fun y : R.flow.Slice t => (⟨t, y⟩ : R.flow.SpaceTime)) '' C' ⊆
        limitRowStar Z φ R C M a hI hIn hcompat := by
      rintro _ ⟨y, hy, rfl⟩
      exact hKs y (hC'K hy)
    filter_upwards [D.exhausts _ (hC'.image hcont) hsub] with k hk A hA F hF hAF
    rw [Set.disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ ⟨y', hy', h⟩
    have h1 := D.injOn k _ (hk ⟨y', hF hy', rfl⟩) _ (hk ⟨y, hA hy, rfl⟩) rfl h
    simp only [SpaceTime.mk.injEq, heq_eq_eq, true_and] at h1
    exact Set.disjoint_left.mp hAF hy (h1 ▸ hy')
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun p : K => O p.1 p.2) (fun p => hO _ _)
    (fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, hyO y hy⟩)
  have key : ∀ s : Finset K, ∀ C' : Set (R.flow.Slice t), IsCompact C' → C' ⊆ K →
      C' ⊆ ⋃ p ∈ s, O p.1 p.2 → ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop,
        μ C' ≤ ν k (ψ k '' C') + ENNReal.ofReal δ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro C' _ _ hC' δ _
      have : C' = ∅ := subset_empty_iff.mp (by simpa using hC')
      subst this
      exact Eventually.of_forall fun k => by simp
    | insert p s hp ih =>
      intro C' hC' hC'K hC'O δ hδ
      set Op := O p.1 p.2 with hOp
      have hOpo : IsOpen Op := hO _ _
      have hA : IsCompact (C' \ Op) := hC'.diff hOpo
      have hAs : C' \ Op ⊆ ⋃ q ∈ s, O q.1 q.2 := by
        intro y hy
        have := hC'O hy.1
        simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left, mem_union] at this
        rcases this with h | h
        · exact absurd h hy.2
        · exact h
      have hδ3 : 0 < δ / 3 := by positivity
      obtain ⟨F, hFsub, hFcl, hlt⟩ :=
        (hC'.isClosed.measurableSet.inter hOpo.measurableSet).exists_isClosed_lt_add
          (μ := μ) (measure_ne_top _ _) (ENNReal.ofReal_pos.2 hδ3).ne'
      have hFc : IsCompact F := hC'.of_isClosed_subset hFcl (hFsub.trans inter_subset_left)
      filter_upwards [ih (C' \ Op) hA (sdiff_subset.trans hC'K) hAs (δ / 3) hδ3,
        hcap p.1 p.2 F hFc (fun y hy => ⟨hC'K (hFsub hy).1, (hFsub hy).2⟩) (δ / 3) hδ3,
        hdisj C' hC' hC'K] with k hkA hkF hkd
      obtain ⟨hmF, hkF⟩ := hkF
      have hdj : Disjoint (ψ k '' (C' \ Op)) (ψ k '' F) :=
        hkd _ sdiff_subset _ (hFsub.trans inter_subset_left)
          (Set.disjoint_left.mpr fun y hy hyF => hy.2 (hFsub hyF).2)
      have hsplit : μ C' = μ (C' ∩ Op) + μ (C' \ Op) :=
        (measure_inter_add_sdiff C' hOpo.measurableSet).symm
      have hunion : ν k (ψ k '' (C' \ Op)) + ν k (ψ k '' F) ≤ ν k (ψ k '' C') := by
        rw [← measure_union hdj hmF]
        exact measure_mono (union_subset (image_mono sdiff_subset)
          (image_mono (hFsub.trans inter_subset_left)))
      have h3 : ENNReal.ofReal (δ / 3) + ENNReal.ofReal (δ / 3) + ENNReal.ofReal (δ / 3) =
          ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_add hδ3.le hδ3.le, ← ENNReal.ofReal_add (by positivity) hδ3.le]
        congr 1
        ring
      calc μ C' = μ (C' ∩ Op) + μ (C' \ Op) := hsplit
        _ ≤ (μ F + ENNReal.ofReal (δ / 3)) + (ν k (ψ k '' (C' \ Op)) + ENNReal.ofReal (δ / 3)) :=
          add_le_add hlt.le hkA
        _ ≤ ((ν k (ψ k '' F) + ENNReal.ofReal (δ / 3)) + ENNReal.ofReal (δ / 3)) +
            (ν k (ψ k '' (C' \ Op)) + ENNReal.ofReal (δ / 3)) := by
          gcongr
        _ = (ν k (ψ k '' (C' \ Op)) + ν k (ψ k '' F)) +
            (ENNReal.ofReal (δ / 3) + ENNReal.ofReal (δ / 3) + ENNReal.ofReal (δ / 3)) := by
          ring
        _ ≤ ν k (ψ k '' C') + ENNReal.ofReal δ := by
          rw [h3]
          exact add_le_add hunion le_rfl
  exact key s K hK Subset.rfl hs ε hε

end RicciFlow.Bamler.Structure

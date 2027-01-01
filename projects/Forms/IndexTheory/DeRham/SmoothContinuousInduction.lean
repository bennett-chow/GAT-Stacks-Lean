import IndexTheory.DeRham.SmoothContinuousDiffeomorph
import IndexTheory.DeRham.SmoothContinuousDisjointUnion
import IndexTheory.DeRham.DeRhamTheoremSkeleton

/-! # Induction for the smooth-to-continuous homology comparison

`IsSmoothToSingularIso I N` says that the canonical comparison
`smoothToSingularHomologyMap k : H_k^smooth(N) → H_k(N; ℝ)` is bijective in every degree.

Given the Mayer–Vietoris step `SmoothToSingularMayerVietorisStep` (if the comparison is bijective
on `U`, `V` and `U ⊓ V`, then on `U ⊔ V`) as a hypothesis, we prove:
* every open subset of a finite-dimensional real normed space has bijective comparison (Bredon
  induction; convex base case and countable disjoint unions are proved);
* every open subset of a chart domain has bijective comparison;
* a compact manifold has bijective comparison.
-/

noncomputable section

open Set Function TopologicalSpace
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

universe u

section Defs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]

/-- The canonical smooth-to-continuous homology comparison is bijective in every degree. -/
def IsSmoothToSingularIso (I : ModelWithCorners ℝ E H) (N : Type u) [TopologicalSpace N]
    [ChartedSpace H N] : Prop :=
  ∀ k, Function.Bijective (smoothToSingularHomologyMap (I := I) (M := N) k)

/-- The Mayer–Vietoris step for the comparison on open subsets of `N`: if the comparison is
bijective on `U`, `V` and `U ⊓ V`, then it is bijective on `U ⊔ V`. -/
def SmoothToSingularMayerVietorisStep (I : ModelWithCorners ℝ E H) (N : Type u)
    [TopologicalSpace N] [ChartedSpace H N] : Prop :=
  ∀ U V : Opens N, IsSmoothToSingularIso I U → IsSmoothToSingularIso I V →
    IsSmoothToSingularIso I (U ⊓ V : Opens N) → IsSmoothToSingularIso I (U ⊔ V : Opens N)

end Defs

section Basic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type u} [TopologicalSpace N] [ChartedSpace H N]

/-- The empty manifold has bijective comparison. -/
theorem isSmoothToSingularIso_of_isEmpty [IsEmpty N] : IsSmoothToSingularIso I N :=
  fun k => smoothToSingularHomologyMap_bijective_of_totallyDisconnected k

/-- Transport along an equality of open subsets. -/
theorem IsSmoothToSingularIso.of_opens_eq {U V : Opens N} (h : U = V)
    (hU : IsSmoothToSingularIso I U) : IsSmoothToSingularIso I V := by
  subst h
  exact hU

/-- Invariance under diffeomorphisms. -/
theorem isSmoothToSingularIso_iff_of_diffeomorph
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {P : Type u} [TopologicalSpace P] [ChartedSpace G P] (Φ : N ≃ₘ⟮I, J⟯ P) :
    IsSmoothToSingularIso I N ↔ IsSmoothToSingularIso J P :=
  forall_congr' fun k => smoothToSingularHomologyMap_bijective_iff_of_diffeomorph Φ k

/-- Countable (`ℕ`-indexed) disjoint unions of open sets with bijective comparison have
bijective comparison. -/
theorem isSmoothToSingularIso_iSup_nat (U : ℕ → Opens N) (hU : Pairwise (Disjoint on U))
    (h : ∀ i, IsSmoothToSingularIso I (U i)) :
    IsSmoothToSingularIso I (⨆ i, U i : Opens N) := by
  let U' : ULift.{u} ℕ → Opens N := fun i => U i.down
  have hU' : Pairwise (Disjoint on U') := fun i j hij =>
    hU fun e => hij (ULift.ext e)
  have heq : (⨆ i, U' i : Opens N) = ⨆ i, U i := Equiv.ulift.iSup_comp (g := U)
  exact IsSmoothToSingularIso.of_opens_eq heq fun k =>
    smoothToSingularHomologyMap_bijective_iSup_of_pairwiseDisjoint U' hU' k fun i => h i.down k

end Basic

/-! ### Open subsets of a finite-dimensional normed space -/

section NormedSpace

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Convex open sets have bijective comparison (star-shaped case, and the empty set). -/
theorem isSmoothToSingularIso_of_convex (U : Opens E) (hU : Convex ℝ (U : Set E)) :
    IsSmoothToSingularIso 𝓘(ℝ, E) U := by
  rcases (U : Set E).eq_empty_or_nonempty with h | ⟨c, hc⟩
  · have : IsEmpty U := ⟨fun p => (Set.eq_empty_iff_forall_notMem.mp h) p.1 p.2⟩
    exact isSmoothToSingularIso_of_isEmpty
  · exact fun k => smoothToSingularHomologyMap_bijective_of_starConvex (hU.starConvex hc) hc k

/-- Every open subset of a finite-dimensional real normed space has bijective comparison, given
the Mayer–Vietoris step for open subsets of `E`. -/
theorem isSmoothToSingularIso_opens_normedSpace [FiniteDimensional ℝ E]
    (hMV : SmoothToSingularMayerVietorisStep 𝓘(ℝ, E) E) (W : Opens E) :
    IsSmoothToSingularIso 𝓘(ℝ, E) W :=
  bredon_induction (fun U => IsSmoothToSingularIso 𝓘(ℝ, E) U) isSmoothToSingularIso_of_convex
    hMV isSmoothToSingularIso_iSup_nat W

end NormedSpace

/-! ### Chart domains and compact manifolds -/

section Charts

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type u} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- If all open subsets of `E` have bijective comparison, so does every open subset of `M`
contained in a chart domain. -/
theorem isSmoothToSingularIso_of_subset_chartAt
    (hE : ∀ W : Opens E, IsSmoothToSingularIso 𝓘(ℝ, E) W) (x : M) (U : Opens M)
    (hU : (U : Set M) ⊆ (chartAt H x).source) : IsSmoothToSingularIso I U :=
  (isSmoothToSingularIso_iff_of_diffeomorph (chartDiffeomorph I x U hU)).mpr
    (hE (chartImage I x U))

omit [I.Boundaryless] [IsManifold I ∞ M] in
/-- A finite union of open sets each contained in a chart domain has bijective comparison, given
the chart case and the Mayer–Vietoris step on `M`. -/
theorem isSmoothToSingularIso_biSup_of_subset_chartAt
    (hchart : ∀ (x : M) (U : Opens M), (U : Set M) ⊆ (chartAt H x).source →
      IsSmoothToSingularIso I U)
    (hMV : SmoothToSingularMayerVietorisStep I M) {α : Type*} (s : Finset α) :
    ∀ W : α → Opens M, (∀ a ∈ s, ∃ x, (W a : Set M) ⊆ (chartAt H x).source) →
      IsSmoothToSingularIso I (⨆ a ∈ s, W a : Opens M) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro W _
    have : IsEmpty (⨆ a ∈ (∅ : Finset α), W a : Opens M) := ⟨fun p => by
      obtain ⟨a, ha⟩ := Opens.mem_iSup.mp p.2
      obtain ⟨h, _⟩ := Opens.mem_iSup.mp ha
      exact Finset.notMem_empty a h⟩
    exact isSmoothToSingularIso_of_isEmpty
  | @insert a s ha ih =>
    intro W hW
    obtain ⟨x, hx⟩ := hW a (Finset.mem_insert_self a s)
    refine IsSmoothToSingularIso.of_opens_eq (Finset.iSup_insert a s W).symm ?_
    refine hMV _ _ (hchart x _ hx) (ih W fun b hb => hW b (Finset.mem_insert_of_mem hb)) ?_
    exact (ih (fun b => W a ⊓ W b) fun b _ => ⟨x, fun y hy => hx hy.1⟩).of_opens_eq
      (inf_iSup₂_eq (f := fun b (_ : b ∈ s) => W b) (W a)).symm

omit [I.Boundaryless] [IsManifold I ∞ M] in
/-- A compact manifold has bijective comparison, given the chart case and the Mayer–Vietoris
step on `M`. -/
theorem isSmoothToSingularIso_of_compactSpace [CompactSpace M]
    (hchart : ∀ (x : M) (U : Opens M), (U : Set M) ⊆ (chartAt H x).source →
      IsSmoothToSingularIso I U)
    (hMV : SmoothToSingularMayerVietorisStep I M) : IsSmoothToSingularIso I M := by
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun x : M => (chartAt H x).source)
    (fun x : M => chart_source_mem_nhds H x)
  let W : M → Opens M := fun x => ⟨(chartAt H x).source, (chartAt H x).open_source⟩
  have hcov : (⨆ x ∈ t, W x : Opens M) = ⊤ := by
    apply Opens.ext
    simpa [W, Opens.coe_iSup] using ht
  have h := isSmoothToSingularIso_biSup_of_subset_chartAt I hchart hMV t W
    (fun x _ => ⟨x, subset_rfl⟩)
  exact (isSmoothToSingularIso_iff_of_diffeomorph (topDiffeomorph I)).mp (h.of_opens_eq hcov)

/-- **Smooth-to-continuous comparison for a compact manifold, conditional on Mayer–Vietoris.**
For a compact boundaryless manifold `M` modelled on a finite-dimensional real normed space `E`,
the canonical map from smooth singular homology to continuous singular homology (coefficients
`ULift ℝ`) is bijective in every degree, given the Mayer–Vietoris step for the comparison on
open subsets of `E` and on open subsets of `M`. -/
theorem smoothToSingularHomologyMap_bijective_of_compactSpace_of_mayerVietoris
    [FiniteDimensional ℝ E] [CompactSpace M]
    (hMVE : SmoothToSingularMayerVietorisStep 𝓘(ℝ, E) E)
    (hMVM : SmoothToSingularMayerVietorisStep I M) (k : ℕ) :
    Function.Bijective (smoothToSingularHomologyMap (I := I) (M := M) k) :=
  isSmoothToSingularIso_of_compactSpace I
    (isSmoothToSingularIso_of_subset_chartAt I (isSmoothToSingularIso_opens_normedSpace hMVE))
    hMVM k

end Charts

/-! ### σ-compact Hausdorff manifolds -/

section General

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type u} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

/-- `V` is a finite union of open sets each contained in a chart domain. -/
def IsFinChartUnion (V : Opens M) : Prop :=
  ∃ s : Finset (Opens M), (∀ W ∈ s, ∃ x : M, (W : Set M) ⊆ (chartAt H x).source) ∧
    s.sup id = V

theorem IsFinChartUnion.inf {U V : Opens M} (hU : IsFinChartUnion (H := H) U)
    (hV : IsFinChartUnion (H := H) V) : IsFinChartUnion (H := H) (U ⊓ V) := by
  classical
  obtain ⟨s, hs, rfl⟩ := hU
  obtain ⟨t, ht, rfl⟩ := hV
  refine ⟨(s ×ˢ t).image (fun p => p.1 ⊓ p.2), ?_, ?_⟩
  · intro W hW
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hW
    rw [Finset.mem_product] at hp
    obtain ⟨x, hx⟩ := hs _ hp.1
    exact ⟨x, fun y hy => hx hy.1⟩
  · rw [Finset.sup_image, Finset.sup_inf_sup]
    rfl

/-- A compact subset of an open set is covered by a finite union of chart-contained open subsets
of that open set. -/
theorem exists_isFinChartUnion_of_isCompact {K : Set M} (hK : IsCompact K) (O : Opens M)
    (hKO : K ⊆ O) : ∃ V : Opens M, IsFinChartUnion (H := H) V ∧ K ⊆ V ∧ V ≤ O := by
  classical
  let W : M → Opens M := fun x => ⟨(chartAt H x).source ∩ O, (chartAt H x).open_source.inter O.2⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x => (W x : Set M)) (fun x => (W x).2)
    (fun y hy => Set.mem_iUnion.mpr ⟨y, mem_chart_source H y, hKO hy⟩)
  refine ⟨t.sup W, ⟨t.image W, ?_, ?_⟩, ?_, ?_⟩
  · intro V hV
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hV
    exact ⟨x, fun y hy => hy.1⟩
  · rw [Finset.sup_image]
    rfl
  · intro y hy
    obtain ⟨x, hx, hyx⟩ := Set.mem_iUnion₂.mp (ht hy)
    exact (Finset.le_sup (f := W) hx) hyx
  · exact Finset.sup_le fun x _ y hy => hy.2

/-- A σ-compact Hausdorff locally compact space is the union of a sequence of finite unions of
chart-contained open sets, any two of which are disjoint unless their indices are adjacent. -/
theorem exists_seq_isFinChartUnion [T2Space M] [LocallyCompactSpace M] [SigmaCompactSpace M] :
    ∃ U : ℕ → Opens M, (∀ n, IsFinChartUnion (H := H) (U n)) ∧
      (∀ n m, n + 2 ≤ m → Disjoint (U n) (U m)) ∧ ⨆ n, U n = ⊤ := by
  let K := (CompactExhaustion.choice M).shiftr.shiftr.shiftr
  let O : ℕ → Opens M := fun n =>
    ⟨interior (K (2 * n + 4)) \ K (2 * n),
      isOpen_interior.sdiff ((K.isCompact (2 * n)).isClosed)⟩
  have hA : ∀ n, K (2 * n + 3) \ interior (K (2 * n + 1)) ⊆ O n := fun n x hx =>
    ⟨K.subset_interior_succ _ hx.1, fun h => hx.2 (K.subset_interior_succ _ h)⟩
  choose U hU hAU hUO using fun n =>
    exists_isFinChartUnion_of_isCompact (H := H)
      ((K.isCompact (2 * n + 3)).diff isOpen_interior) (O n) (hA n)
  refine ⟨U, hU, fun n m hnm => ?_, ?_⟩
  · rw [disjoint_iff, eq_bot_iff]
    intro x hx
    obtain ⟨hxn, hxm⟩ := Opens.mem_inf.mp hx
    have h1 : x ∈ K (2 * m) :=
      K.subset (by omega) (interior_subset (hUO n hxn).1)
    exact absurd h1 (hUO m hxm).2
  · refine eq_top_iff.mpr fun x _ => ?_
    have hf : K.find x = (CompactExhaustion.choice M).find x + 3 := by
      simp [K]
    let n := ((CompactExhaustion.choice M).find x + 1) / 2
    refine Opens.mem_iSup.mpr ⟨n, hAU n ⟨?_, fun h => ?_⟩⟩
    · have hle : K.find x ≤ 2 * n + 3 := by
        rw [hf]
        omega
      exact K.mem_iff_find_le.mpr hle
    · have h2 := K.mem_iff_find_le.mp (interior_subset h)
      rw [hf] at h2
      omega

variable [I.Boundaryless] [IsManifold I ∞ M]

omit [I.Boundaryless] [IsManifold I ∞ M] in
/-- A σ-compact Hausdorff locally compact manifold has bijective comparison, given the chart
case, the Mayer–Vietoris step on `M` and (proved) countable disjoint unions. -/
theorem isSmoothToSingularIso_of_sigmaCompactSpace [T2Space M] [LocallyCompactSpace M]
    [SigmaCompactSpace M]
    (hchart : ∀ (x : M) (U : Opens M), (U : Set M) ⊆ (chartAt H x).source →
      IsSmoothToSingularIso I U)
    (hMV : SmoothToSingularMayerVietorisStep I M) : IsSmoothToSingularIso I M := by
  have hfin : ∀ V : Opens M, IsFinChartUnion (H := H) V → IsSmoothToSingularIso I V := by
    rintro V ⟨s, hs, rfl⟩
    rw [Finset.sup_eq_iSup]
    exact isSmoothToSingularIso_biSup_of_subset_chartAt I hchart hMV s id hs
  obtain ⟨U, hU, hsep, hcov⟩ := exists_seq_isFinChartUnion (H := H) (M := M)
  have h := prop_iSup_of_disjoint_of_two_le (fun V => IsSmoothToSingularIso I V) hMV
    isSmoothToSingularIso_iSup_nat U hsep (fun n => hfin _ (hU n))
    (fun n => hfin _ ((hU n).inf (hU (n + 1))))
  exact (isSmoothToSingularIso_iff_of_diffeomorph (topDiffeomorph I)).mp (h.of_opens_eq hcov)

/-- **Smooth-to-continuous comparison for a σ-compact manifold, conditional on Mayer–Vietoris.**
For a σ-compact Hausdorff boundaryless manifold `M` modelled on a finite-dimensional real normed
space `E`, the canonical map from smooth singular homology to continuous singular homology is
bijective in every degree, given the Mayer–Vietoris step for the comparison on open subsets of
`E` and on open subsets of `M`. -/
theorem smoothToSingularHomologyMap_bijective_of_sigmaCompactSpace_of_mayerVietoris
    [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]
    (hMVE : SmoothToSingularMayerVietorisStep 𝓘(ℝ, E) E)
    (hMVM : SmoothToSingularMayerVietorisStep I M) (k : ℕ) :
    Function.Bijective (smoothToSingularHomologyMap (I := I) (M := M) k) :=
  haveI : LocallyCompactSpace H := I.locallyCompactSpace
  haveI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  isSmoothToSingularIso_of_sigmaCompactSpace I
    (isSmoothToSingularIso_of_subset_chartAt I (isSmoothToSingularIso_opens_normedSpace hMVE))
    hMVM k

end General

end IndexTheory.DeRham

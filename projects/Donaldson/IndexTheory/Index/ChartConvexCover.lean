import IndexTheory.Index.ConvexBallPreimage
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Tactic.Linter

/-!
# G1b: good covers of compact manifolds by chart-convex open sets

Let `M` be a compact Hausdorff `C²` manifold without boundary, modelled on a finite-dimensional
real inner product space `E`. Given any open cover `W` of `M`, we construct a finite open cover
`U` of `M` refining `W` such that every nonempty finite intersection `⋂ i ∈ s, U i` lies in the
source of a single chart `extChartAt I a` and has convex image in that chart
(`exists_chartConvexCover`). In particular such intersections are path-connected and their chart
images are star-convex (`exists_chartConvexCover_isPathConnected`).

Construction. Choose finitely many points `a ∈ t` and compact sets `K a ⊆ (chartAt H a).source`
whose interiors cover `M`. The members of the cover are the sets
`(extChartAt I a).source ∩ extChartAt I a ⁻¹' ball y r` for `a ∈ t` and `y` in a finite
`r`-net of `extChartAt I a '' K a`, for one uniform radius `r > 0` chosen so that
* (`eventually_exists_subset_of_chart`) each member lies in some `W k` (Lebesgue number);
* (`eventually_convex_of_inter_nonempty`) whenever the members with charts `a` and `b` meet,
  the image of the second one in the chart `a` is
  `{z ∈ V | dist (ψ z) (ψ x) < r}` for the transition `ψ` from chart `a` to chart `b`, its overlap
  domain `V` and a point `x` of a compact subset of `V` fixed in advance; it is therefore convex
  by `ConvexBallPreimage.exists_convex_preimage_ball_of_leftInvOn`.
Since `extChartAt I a` is injective on its source, the image of an intersection of members is the
intersection of the images (`convex_image_biInter`).
-/

noncomputable section

namespace IndexTheory.Index.ChartConvexCover

open Set Metric Filter Topology
open IndexTheory.Index.ConvexBallPreimage
open scoped ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The overlap domain
`(extChartAt I a).target ∩ (extChartAt I a).symm ⁻¹' (extChartAt I b).source` of a chart
transition is open (no boundary). -/
theorem isOpen_target_inter_preimage_source [I.Boundaryless] (a b : M) :
    IsOpen ((extChartAt I a).target ∩ (extChartAt I a).symm ⁻¹' (extChartAt I b).source) :=
  (continuousOn_extChartAt_symm a).isOpen_inter_preimage (isOpen_extChartAt_target a)
    (isOpen_extChartAt_source b)

/-- A compact subset of a chart source has a closed thickening (in chart coordinates) inside
the chart target, whose image under the inverse chart is a compact subset of `M`. -/
theorem exists_cthickening_extChartAt [I.Boundaryless] [ProperSpace E] (c : M) {K : Set M}
    (hK : IsCompact K) (hKs : K ⊆ (extChartAt I c).source) :
    ∃ δ > 0, cthickening δ (extChartAt I c '' K) ⊆ (extChartAt I c).target ∧
      IsCompact ((extChartAt I c).symm '' cthickening δ (extChartAt I c '' K)) := by
  have h1 : IsCompact (extChartAt I c '' K) :=
    hK.image_of_continuousOn ((continuousOn_extChartAt c).mono hKs)
  have h2 : extChartAt I c '' K ⊆ (extChartAt I c).target := by
    rintro _ ⟨x, hx, rfl⟩
    exact (extChartAt I c).map_source (hKs hx)
  obtain ⟨δ, hδ, hsub⟩ := h1.exists_cthickening_subset_open (isOpen_extChartAt_target c) h2
  exact ⟨δ, hδ, hsub, h1.cthickening.image_of_continuousOn
    ((continuousOn_extChartAt_symm c).mono hsub)⟩

/-- **Lebesgue number in a chart.** For a compact `K` in the source of the chart at `c` and an
open cover `W`, all sufficiently small chart balls centred at points of the image of `K` lie in
some member of the cover. -/
theorem eventually_exists_subset_of_chart [I.Boundaryless] (c : M) {K : Set M}
    (hK : IsCompact K) (hKs : K ⊆ (extChartAt I c).source) {κ : Type*} {W : κ → Set M}
    (hWo : ∀ k, IsOpen (W k)) (hW : K ⊆ ⋃ k, W k) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ y ∈ extChartAt I c '' K,
      ∃ k, (extChartAt I c).source ∩ extChartAt I c ⁻¹' ball y r ⊆ W k := by
  set e := extChartAt I c with he
  have hcpt : IsCompact (e '' K) := hK.image_of_continuousOn ((continuousOn_extChartAt c).mono hKs)
  have hopen : ∀ k, IsOpen (e.target ∩ e.symm ⁻¹' W k) := fun k =>
    (continuousOn_extChartAt_symm c).isOpen_inter_preimage (isOpen_extChartAt_target c) (hWo k)
  have hcover : e '' K ⊆ ⋃ k, e.target ∩ e.symm ⁻¹' W k := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hW hx)
    refine mem_iUnion.2 ⟨k, e.map_source (hKs hx), ?_⟩
    rw [mem_preimage, e.left_inv (hKs hx)]
    exact hk
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric hcpt hopen hcover
  filter_upwards [Ioc_mem_nhdsGT hδ] with r hr y hy
  obtain ⟨k, hk⟩ := hleb y hy
  refine ⟨k, fun q hq => ?_⟩
  have hmem := hk (ball_subset_ball hr.2 hq.2)
  rw [← e.left_inv hq.1]
  exact hmem.2

/-- If a finite intersection of sets is contained in the chart source at `a` and each member has
convex image `target ∩ symm ⁻¹' U j` in the chart, the image of the intersection is convex. -/
theorem convex_image_biInter {ι : Type*} {U : ι → Set M} {a : M} {s : Finset ι} {i₀ : ι}
    (hi₀ : i₀ ∈ s) (hsub : U i₀ ⊆ (extChartAt I a).source)
    (hconv : ∀ j ∈ s, Convex ℝ ((extChartAt I a).target ∩ (extChartAt I a).symm ⁻¹' U j)) :
    Convex ℝ (extChartAt I a '' ⋂ i ∈ s, U i) := by
  have hsub' : (⋂ i ∈ s, U i) ⊆ (extChartAt I a).source := (biInter_subset_of_mem hi₀).trans hsub
  rw [(extChartAt I a).image_eq_target_inter_inv_preimage hsub']
  have heq : (extChartAt I a).target ∩ (extChartAt I a).symm ⁻¹' (⋂ i ∈ s, U i) =
      ⋂ j ∈ s, ((extChartAt I a).target ∩ (extChartAt I a).symm ⁻¹' U j) := by
    ext z
    simp only [mem_inter_iff, mem_preimage, mem_iInter]
    exact ⟨fun h j hj => ⟨h.1, h.2 j hj⟩, fun h => ⟨(h i₀ hi₀).1, fun j hj => (h j hj).2⟩⟩
  rw [heq]
  exact convex_iInter₂ hconv

/-- A nonempty subset of a chart source with convex chart image is path-connected. -/
theorem isPathConnected_of_convex_image {a : M} {S : Set M} (hS : S ⊆ (extChartAt I a).source)
    (hconv : Convex ℝ (extChartAt I a '' S)) (hne : S.Nonempty) : IsPathConnected S := by
  have h := (hconv.isPathConnected (hne.image _)).image'
    ((continuousOn_extChartAt_symm a).mono (fun _ ⟨x, hx, hxz⟩ =>
      hxz ▸ (extChartAt I a).map_source (hS hx)))
  rwa [(extChartAt I a).symm_image_image_of_subset_source hS] at h

end General

section Inner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **Pairwise convexity.** For compact `Ka`, `Kb` in the chart sources at `a`, `b`: for all small
`r`, whenever the chart-`a` ball of radius `r` around a point of the image of `Ka` meets the
chart-`b` ball of radius `r` around a point `yb` of the image of `Kb` (both pulled back to `M`),
the image of the second set in the chart at `a` is convex. -/
theorem eventually_convex_of_inter_nonempty [FiniteDimensional ℝ E] [I.Boundaryless]
    [IsManifold I 2 M] [T2Space M] (a b : M) {Ka Kb : Set M} (hKa : IsCompact Ka)
    (hKas : Ka ⊆ (extChartAt I a).source) (hKb : IsCompact Kb)
    (hKbs : Kb ⊆ (extChartAt I b).source) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ ya ∈ extChartAt I a '' Ka, ∀ yb ∈ extChartAt I b '' Kb,
      ((extChartAt I a).source ∩ extChartAt I a ⁻¹' ball ya r ∩
        ((extChartAt I b).source ∩ extChartAt I b ⁻¹' ball yb r)).Nonempty →
      Convex ℝ ((extChartAt I a).target ∩
        (extChartAt I a).symm ⁻¹' ((extChartAt I b).source ∩ extChartAt I b ⁻¹' ball yb r)) := by
  set e := extChartAt I a with he
  set f := extChartAt I b with hf
  obtain ⟨δa, hδa, hDa, hNa⟩ := exists_cthickening_extChartAt a hKa hKas
  obtain ⟨δb, hδb, hDb, hNb⟩ := exists_cthickening_extChartAt b hKb hKbs
  rw [← he] at hDa hNa
  rw [← hf] at hDb hNb
  set Na := e.symm '' cthickening δa (e '' Ka) with hNa_def
  set Nb := f.symm '' cthickening δb (f '' Kb) with hNb_def
  have hNas : Na ⊆ e.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact e.map_target (hDa hz)
  have hNbs : Nb ⊆ f.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact f.map_target (hDb hz)
  set A := f '' (Na ∩ Nb) with hA_def
  have hA : IsCompact A := (hNa.inter hNb).image_of_continuousOn
    ((continuousOn_extChartAt b).mono (inter_subset_right.trans hNbs))
  set O := f.target ∩ f.symm ⁻¹' e.source with hO_def
  have hO : IsOpen O := isOpen_target_inter_preimage_source b a
  have hAO : A ⊆ O := by
    rintro _ ⟨q, ⟨hqa, hqb⟩, rfl⟩
    refine ⟨f.map_source (hNbs hqb), ?_⟩
    rw [mem_preimage, f.left_inv (hNbs hqb)]
    exact hNas hqa
  obtain ⟨δ', hδ', hBO⟩ := hA.exists_cthickening_subset_open hO hAO
  set B := cthickening δ' A with hB_def
  set V := e.target ∩ e.symm ⁻¹' f.source with hV_def
  have hV : IsOpen V := isOpen_target_inter_preimage_source a b
  set K := (e ∘ f.symm) '' B with hK_def
  have hK : IsCompact K := hA.cthickening.image_of_continuousOn
    ((continuousOn_extChartAt a).comp ((continuousOn_extChartAt_symm b).mono
      (hBO.trans inter_subset_left)) (fun _ hw => (hBO hw).2))
  have hKV : K ⊆ V := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨hwt, hws⟩ := hBO hw
    refine ⟨e.map_source hws, ?_⟩
    rw [Function.comp_apply, mem_preimage, e.left_inv hws]
    exact f.map_target hwt
  have hψ : ContDiffOn ℝ 2 (f ∘ e.symm) V := by
    have h := contDiffOn_ext_coord_change (I := I) (n := 2) b a
    rwa [PartialEquiv.trans_source, PartialEquiv.symm_source] at h
  have hφC : ContDiffOn ℝ 2 (e ∘ f.symm) O := by
    have h := contDiffOn_ext_coord_change (I := I) (n := 2) a b
    rwa [PartialEquiv.trans_source, PartialEquiv.symm_source] at h
  have hleft : LeftInvOn (e ∘ f.symm) (f ∘ e.symm) V := by
    intro z hz
    simp only [Function.comp_apply]
    rw [f.left_inv hz.2, e.right_inv hz.1]
  have hφ : ∀ z ∈ K, DifferentiableAt ℝ (e ∘ f.symm) ((f ∘ e.symm) z) := by
    intro z hz
    have hzV := hKV hz
    have hmem : (f ∘ e.symm) z ∈ O := by
      refine ⟨f.map_source hzV.2, ?_⟩
      rw [Function.comp_apply, mem_preimage, f.left_inv hzV.2]
      exact e.map_target hzV.1
    exact (hφC.contDiffAt (hO.mem_nhds hmem)).differentiableAt (by norm_num)
  obtain ⟨r₀, hr₀, hconv⟩ := exists_convex_preimage_ball_of_leftInvOn hV hψ hleft hφ hK hKV
  have hpos : (0 : ℝ) < min (min δa δb) (min δ' r₀) := by positivity
  filter_upwards [Ioc_mem_nhdsGT hpos] with r hr
  obtain ⟨hr0, hrle⟩ := hr
  have hra : r ≤ δa := hrle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hrb : r ≤ δb := hrle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hr' : r ≤ δ' := hrle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrr₀ : r ≤ r₀ := hrle.trans ((min_le_right _ _).trans (min_le_right _ _))
  rintro _ ⟨pa, hpa, rfl⟩ _ ⟨pb, hpb, rfl⟩ ⟨q, ⟨hqa, hqa'⟩, hqb, hqb'⟩
  have hqNa : q ∈ Na := ⟨e q, mem_cthickening_of_dist_le _ _ _ _ (mem_image_of_mem e hpa)
    ((mem_ball.1 hqa').le.trans hra), e.left_inv hqa⟩
  have hqNb : q ∈ Nb := ⟨f q, mem_cthickening_of_dist_le _ _ _ _ (mem_image_of_mem f hpb)
    ((mem_ball.1 hqb').le.trans hrb), f.left_inv hqb⟩
  have hyB : f pb ∈ B := mem_cthickening_of_dist_le _ _ _ _ (mem_image_of_mem f ⟨hqNa, hqNb⟩)
    (by rw [dist_comm]; exact (mem_ball.1 hqb').le.trans hr')
  have hpbs : pb ∈ f.source := hKbs hpb
  have hpbe : pb ∈ e.source := by
    have h := (hBO hyB).2
    rwa [mem_preimage, f.left_inv hpbs] at h
  have hxK : e pb ∈ K := ⟨f pb, hyB, by rw [Function.comp_apply, f.left_inv hpbs]⟩
  have hψx : (f ∘ e.symm) (e pb) = f pb := by
    rw [Function.comp_apply, e.left_inv hpbe]
  have h := hconv (e pb) hxK r hr0 hrr₀
  rw [hψx] at h
  convert h using 1
  ext z
  simp only [mem_inter_iff, mem_preimage, mem_ball, mem_ofPred_eq, V, Function.comp_apply,
    and_assoc]

/-- **Chart-convex refinement, pairwise form.** Every open cover `W` of a compact Hausdorff `C²`
manifold without boundary (modelled on a finite-dimensional real inner product space) has a finite
open refinement `U : Fin n → Set M` such that every `U i` lies in the source of a chart at some
`a`, and every `U j` meeting `U i` has convex image `target ∩ symm ⁻¹' U j` in that chart. -/
theorem exists_chartConvexCover_pairwise [FiniteDimensional ℝ E] [I.Boundaryless]
    [IsManifold I 2 M] [CompactSpace M] [T2Space M] {κ : Type*} (W : κ → Set M)
    (hWo : ∀ k, IsOpen (W k)) (hW : ⋃ k, W k = univ) :
    ∃ (n : ℕ) (U : Fin n → Set M),
      (∀ i, IsOpen (U i)) ∧ (⋃ i, U i = univ) ∧ (∀ i, ∃ k, U i ⊆ W k) ∧
      ∀ i, ∃ a : M, U i ⊆ (extChartAt I a).source ∧
        ∀ j, (U i ∩ U j).Nonempty →
          Convex ℝ ((extChartAt I a).target ∩ (extChartAt I a).symm ⁻¹' U j) := by
  have hKex : ∀ x : M, ∃ K : Set M, IsCompact K ∧ x ∈ interior K ∧ K ⊆ (extChartAt I x).source :=
    fun x => exists_compact_subset (isOpen_extChartAt_source x) (mem_extChartAt_source x)
  choose K hKc hKi hKs using hKex
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => interior (K x))
    (fun _ => isOpen_interior) (fun x _ => mem_iUnion.2 ⟨x, hKi x⟩)
  have hKW : ∀ a : M, K a ⊆ ⋃ k, W k := fun a => by rw [hW]; exact subset_univ _
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (∀ a ∈ t, ∀ y ∈ extChartAt I a '' K a,
        ∃ k, (extChartAt I a).source ∩ extChartAt I a ⁻¹' ball y r ⊆ W k) ∧
      (∀ a ∈ t, ∀ b ∈ t, ∀ ya ∈ extChartAt I a '' K a, ∀ yb ∈ extChartAt I b '' K b,
        ((extChartAt I a).source ∩ extChartAt I a ⁻¹' ball ya r ∩
          ((extChartAt I b).source ∩ extChartAt I b ⁻¹' ball yb r)).Nonempty →
        Convex ℝ ((extChartAt I a).target ∩
          (extChartAt I a).symm ⁻¹' ((extChartAt I b).source ∩ extChartAt I b ⁻¹' ball yb r))) :=
    ((eventually_all_finset t).2 fun a _ =>
        eventually_exists_subset_of_chart a (hKc a) (hKs a) hWo (hKW a)).and
      ((eventually_all_finset t).2 fun a _ => (eventually_all_finset t).2 fun b _ =>
        eventually_convex_of_inter_nonempty a b (hKc a) (hKs a) (hKc b) (hKs b))
  obtain ⟨r, ⟨hleb, hpair⟩, hr⟩ := (hev.and self_mem_nhdsWithin).exists
  have hY : ∀ a : M, ∃ Y ⊆ extChartAt I a '' K a, Y.Finite ∧
      extChartAt I a '' K a ⊆ ⋃ y ∈ Y, ball y r := fun a =>
    finite_cover_balls_of_compact
      ((hKc a).image_of_continuousOn ((continuousOn_extChartAt a).mono (hKs a))) hr
  choose Y hYK hYf hYc using hY
  set S : Set (M × E) := {p | p.1 ∈ t ∧ p.2 ∈ Y p.1} with hS_def
  have hSf : S.Finite := by
    refine (t.finite_toSet.prod (t.finite_toSet.biUnion fun a _ => hYf a)).subset ?_
    rintro ⟨a, y⟩ ⟨ha, hy⟩
    exact ⟨ha, mem_biUnion ha hy⟩
  have : Finite S := hSf.to_subtype
  set U₀ : S → Set M := fun p => (extChartAt I p.1.1).source ∩ extChartAt I p.1.1 ⁻¹' ball p.1.2 r
    with hU₀_def
  have hopen : ∀ p : S, IsOpen (U₀ p) := fun p =>
    (continuousOn_extChartAt _).isOpen_inter_preimage (isOpen_extChartAt_source _) isOpen_ball
  have hcover : ∀ x : M, ∃ p : S, x ∈ U₀ p := by
    intro x
    obtain ⟨a, ha, hxa⟩ : ∃ a ∈ t, x ∈ interior (K a) := by
      simpa only [mem_iUnion, exists_prop] using ht (mem_univ x)
    have hxK := interior_subset hxa
    obtain ⟨y, hy, hxy⟩ : ∃ y ∈ Y a, extChartAt I a x ∈ ball y r := by
      simpa only [mem_iUnion, exists_prop] using hYc a (mem_image_of_mem _ hxK)
    exact ⟨⟨(a, y), ha, hy⟩, hKs a hxK, hxy⟩
  have hsubW : ∀ p : S, ∃ k, U₀ p ⊆ W k := by
    rintro ⟨⟨a, y⟩, ha, hy⟩
    exact hleb a ha y (hYK a hy)
  have hpw : ∀ p : S, ∃ c : M, U₀ p ⊆ (extChartAt I c).source ∧ ∀ q : S,
      (U₀ p ∩ U₀ q).Nonempty →
        Convex ℝ ((extChartAt I c).target ∩ (extChartAt I c).symm ⁻¹' U₀ q) := by
    rintro ⟨⟨a, y⟩, ha, hy⟩
    refine ⟨a, inter_subset_left, ?_⟩
    rintro ⟨⟨b, y'⟩, hb, hy'⟩ hne
    exact hpair a ha b hb y (hYK a hy) y' (hYK b hy') hne
  set eqv := Finite.equivFin S
  refine ⟨Nat.card S, fun i => U₀ (eqv.symm i), fun i => hopen _, ?_, fun i => hsubW _, ?_⟩
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨p, hp⟩ := hcover x
    exact mem_iUnion.2 ⟨eqv p, by rwa [Equiv.symm_apply_apply]⟩
  · intro i
    obtain ⟨c, hc, hconv⟩ := hpw (eqv.symm i)
    exact ⟨c, hc, fun j => hconv (eqv.symm j)⟩

/-- **Chart-convex good covers (G1b).** Every open cover `W` of a compact Hausdorff `C²` manifold
without boundary, modelled on a finite-dimensional real inner product space, has a finite open
refinement `U` such that every nonempty finite intersection of members lies in the source of a
single chart `chartAt H a` and has convex image under `extChartAt I a`. -/
theorem exists_chartConvexCover [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I 2 M]
    [CompactSpace M] [T2Space M] {κ : Type*} (W : κ → Set M) (hWo : ∀ k, IsOpen (W k))
    (hW : ⋃ k, W k = univ) :
    ∃ (ι : Type) (_ : Fintype ι) (U : ι → Set M),
      (∀ i, IsOpen (U i)) ∧ (⋃ i, U i = univ) ∧ (∀ i, ∃ k, U i ⊆ W k) ∧
      ∀ s : Finset ι, s.Nonempty → (⋂ i ∈ s, U i).Nonempty →
        ∃ a : M, (⋂ i ∈ s, U i) ⊆ (chartAt H a).source ∧
          Convex ℝ (extChartAt I a '' ⋂ i ∈ s, U i) := by
  obtain ⟨n, U, hUo, hUc, hUW, hUconv⟩ := exists_chartConvexCover_pairwise (I := I) W hWo hW
  refine ⟨Fin n, inferInstance, U, hUo, hUc, hUW, ?_⟩
  rintro s ⟨i₀, hi₀⟩ ⟨x, hx⟩
  obtain ⟨a, hsub, hconv⟩ := hUconv i₀
  have hx' := mem_iInter₂.1 hx
  refine ⟨a, ?_, convex_image_biInter hi₀ hsub fun j hj => hconv j ⟨x, hx' i₀ hi₀, hx' j hj⟩⟩
  rw [← extChartAt_source I]
  exact (biInter_subset_of_mem hi₀).trans hsub

/-- **Chart-convex good covers, with connectivity.** As `exists_chartConvexCover`, and moreover
every nonempty finite intersection of members is path-connected and its chart image is
star-convex about each of its points. -/
theorem exists_chartConvexCover_isPathConnected [FiniteDimensional ℝ E] [I.Boundaryless]
    [IsManifold I 2 M] [CompactSpace M] [T2Space M] {κ : Type*} (W : κ → Set M)
    (hWo : ∀ k, IsOpen (W k)) (hW : ⋃ k, W k = univ) :
    ∃ (ι : Type) (_ : Fintype ι) (U : ι → Set M),
      (∀ i, IsOpen (U i)) ∧ (⋃ i, U i = univ) ∧ (∀ i, ∃ k, U i ⊆ W k) ∧
      ∀ s : Finset ι, s.Nonempty → (⋂ i ∈ s, U i).Nonempty →
        ∃ a : M, (⋂ i ∈ s, U i) ⊆ (chartAt H a).source ∧
          Convex ℝ (extChartAt I a '' ⋂ i ∈ s, U i) ∧
          (∀ z ∈ extChartAt I a '' ⋂ i ∈ s, U i,
            StarConvex ℝ z (extChartAt I a '' ⋂ i ∈ s, U i)) ∧
          IsPathConnected (⋂ i ∈ s, U i) := by
  obtain ⟨ι, hι, U, hUo, hUc, hUW, hU⟩ := exists_chartConvexCover (I := I) W hWo hW
  refine ⟨ι, hι, U, hUo, hUc, hUW, fun s hs hne => ?_⟩
  obtain ⟨a, hsub, hconv⟩ := hU s hs hne
  refine ⟨a, hsub, hconv, fun z hz => hconv.starConvex hz, ?_⟩
  rw [← extChartAt_source I] at hsub
  exact isPathConnected_of_convex_image hsub hconv hne

/-- The theorem applies to compact smooth `4`-manifolds modelled on `EuclideanSpace ℝ (Fin 4)`. -/
example {H : Type*} [TopologicalSpace H]
    (J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H) [J.Boundaryless]
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N] [CompactSpace N]
    [T2Space N] {κ : Type*} (W : κ → Set N) (hWo : ∀ k, IsOpen (W k)) (hW : ⋃ k, W k = univ) :
    ∃ (ι : Type) (_ : Fintype ι) (U : ι → Set N),
      (∀ i, IsOpen (U i)) ∧ (⋃ i, U i = univ) ∧ (∀ i, ∃ k, U i ⊆ W k) ∧
      ∀ s : Finset ι, s.Nonempty → (⋂ i ∈ s, U i).Nonempty →
        ∃ a : N, (⋂ i ∈ s, U i) ⊆ (chartAt H a).source ∧
          Convex ℝ (extChartAt J a '' ⋂ i ∈ s, U i) :=
  exists_chartConvexCover W hWo hW

end Inner

end IndexTheory.Index.ChartConvexCover

#lint- only unusedArguments simpNF checkType synTaut

import Continuation.SignatureSmoothSubdivision.SmoothSubdivision

/-! Iterated subdivision of a smooth simplex is carried by the open cover. -/

noncomputable section
open scoped Manifold ContDiff
namespace IndexTheory.DeRham

theorem mem_stdSimplexAff_of_baryCoord {k : ℕ} {x : Fin k → ℝ}
    (hx : baryCoord x ∈ stdBary (k + 1)) : x ∈ stdSimplexAff k := by
  refine ⟨fun i : Fin k => ?_, ?_⟩
  · have h := hx.1 i.succ
    rwa [baryCoord, Fin.cons_succ] at h
  · have h := hx.1 0
    rw [baryCoord, Fin.cons_zero, sub_nonneg] at h
    exact h

theorem tail_mem_stdSimplexAff {k : ℕ} {p : Fin (k + 1) → ℝ} (hp : p ∈ stdBary (k + 1)) :
    baryTail p ∈ stdSimplexAff k := by
  refine ⟨fun i : Fin k => hp.1 i.succ, ?_⟩
  have h := hp.2
  rw [Fin.sum_univ_succ] at h
  have h0 := hp.1 0
  change ∑ i : Fin k, p i.succ ≤ 1
  linarith

theorem convexHull_subset_stdSimplexAff {k n : ℕ} {w : Fin (n + 1) → Fin k → ℝ}
    (hw : ∀ j, baryCoord (w j) ∈ stdBary (k + 1)) :
    convexHull ℝ (Set.range w) ⊆ stdSimplexAff k :=
  convexHull_min (Set.range_subset_iff.2 fun j => mem_stdSimplexAff_of_baryCoord (hw j))
    (stdSimplexAff_convex k)

section Small

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} (U : ι → Set M)

/-- A smooth simplex is `U`-small when its image lies in one member of the family `U` (then it is
a smooth simplex of that open submanifold, `SmoothSimplex.restrict`). -/
def SmoothSimplex.IsSmall {k : ℕ} (σ : SmoothSimplex I M k) : Prop :=
  ∃ i, ∀ x, σ.1 x ∈ U i

/-- `σ` is `r`-fine for `U`: for every affine simplex in the model simplex of barycentric
diameter at most `(k/(k+1))^r`, the extension of `σ` maps its convex hull into one member of
`U`. -/
def SmoothSimplex.FineSmall {k : ℕ} (σ : SmoothSimplex I M k) (r : ℕ) : Prop :=
  ∀ (n : ℕ) (w : Fin (n + 1) → Fin k → ℝ), (∀ j, baryCoord (w j) ∈ stdBary (k + 1)) →
    Metric.diam (Set.range (baryCoord ∘ w)) ≤ ((k : ℝ) / (k + 1)) ^ r →
      ∃ l, ∀ x ∈ convexHull ℝ (Set.range w), σ.extension x ∈ U l

variable {U}

theorem SmoothSimplex.affComp_isSmall_of_hull {k m : ℕ} (σ : SmoothSimplex I M k)
    (w : Fin (m + 1) → Fin k → ℝ) (hw : ∀ j, w j ∈ stdSimplexAff k) {l : ι}
    (h : ∀ x ∈ convexHull ℝ (Set.range w), σ.extension x ∈ U l) :
    (σ.affComp w).IsSmall U :=
  ⟨l, fun x => by
    rw [σ.affComp_apply w hw, ← σ.extension_apply]
    exact h _ (affVert_mem_convexHull w x.2)⟩

/-- Lebesgue number argument: every smooth simplex is `r`-fine for some `r`. -/
theorem SmoothSimplex.exists_fineSmall (hU : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i)
    {k : ℕ} (σ : SmoothSimplex I M k) : ∃ r, σ.FineSmall U r := by
  have htail : Continuous (baryTail : (Fin (k + 1) → ℝ) → Fin k → ℝ) := continuous_baryTail
  have hcont : ContinuousOn (σ.extension ∘ baryTail) (baryTail ⁻¹' σ.extensionDomain) := by
    refine ContinuousOn.comp (t := σ.extensionDomain) σ.contMDiffOn_extension.continuousOn
      htail.continuousOn ?_
    intro p hp
    exact hp
  have hopen : ∀ l, IsOpen (baryTail ⁻¹' σ.extensionDomain ∩ (σ.extension ∘ baryTail) ⁻¹' U l) :=
    fun l => hcont.isOpen_inter_preimage (σ.isOpen_extensionDomain.preimage htail) (hU l)
  have hcover : stdBary (k + 1) ⊆
      ⋃ l, (baryTail ⁻¹' σ.extensionDomain ∩ (σ.extension ∘ baryTail) ⁻¹' U l) := by
    intro p hp
    obtain ⟨l, hl⟩ := hcov (σ.extension (baryTail p))
    exact Set.mem_iUnion.2
      ⟨l, σ.stdSimplexAff_subset_extensionDomain (tail_mem_stdSimplexAff hp), hl⟩
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric (isCompact_stdBary (k + 1)) hopen hcover
  have hf1 : (k : ℝ) / (k + 1) < 1 := (div_lt_one (by positivity)).2 (by linarith)
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one hδ hf1
  refine ⟨r, fun n w hw hd => ?_⟩
  obtain ⟨l, hl⟩ := hball (baryCoord (w 0)) (hw 0)
  refine ⟨l, fun x hx => ?_⟩
  have hmem : baryCoord x ∈ convexHull ℝ (Set.range (baryCoord ∘ w)) := by
    rw [Set.range_comp]
    exact image_convexHull_subset baryCoord baryCoord_two _ ⟨x, hx, rfl⟩
  have hdist : dist (baryCoord x) (baryCoord (w 0)) < δ := by
    refine lt_of_le_of_lt ?_ (lt_of_le_of_lt hd hr)
    rw [← convexHull_diam]
    exact Metric.dist_le_diam_of_mem
      (isBounded_convexHull.2 (Set.finite_range _).isBounded) hmem
      (subset_convexHull ℝ _ ⟨0, rfl⟩)
  have h := (hl hdist).2
  rw [Set.mem_preimage, Function.comp_apply, tail_baryCoord] at h
  exact h

theorem SmoothSimplex.FineSmall.mono {k : ℕ} {σ : SmoothSimplex I M k} {r r' : ℕ}
    (h : σ.FineSmall U r) (hr : r ≤ r') : σ.FineSmall U r' :=
  fun n w hw hd => h n w hw (hd.trans (pow_le_pow_of_le_one (by positivity)
    ((div_lt_one (by positivity)).2 (by linarith)).le hr))

/-- Fineness passes to faces (face maps are isometries in barycentric coordinates). -/
theorem SmoothSimplex.FineSmall.face {k : ℕ} {σ : SmoothSimplex I M (k + 1)} {r : ℕ}
    (h : σ.FineSmall U r) (i : Fin (k + 2)) : (σ.face i).FineSmall U r := by
  intro n w hw hd
  have hcomp : baryCoord ∘ (faceMap i ∘ w) =
      (fun p : Fin (k + 1) → ℝ => (Fin.insertNth i 0 p : Fin (k + 2) → ℝ)) ∘ (baryCoord ∘ w) := by
    funext j
    exact baryCoord_faceMap i (w j)
  have hw' : ∀ j, baryCoord ((faceMap i ∘ w) j) ∈ stdBary (k + 2) := fun j => by
    rw [Function.comp_apply, baryCoord_faceMap]
    exact insertNth_zero_mem_stdBary i (hw j)
  have hd' : Metric.diam (Set.range (baryCoord ∘ (faceMap i ∘ w))) ≤
      (((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) + 1)) ^ r := by
    rw [hcomp, Set.range_comp, (isometry_insertNth_zero i).diam_image]
    exact hd.trans (pow_le_pow_left₀ (by positivity) (div_succ_le_div_succ k) r)
  obtain ⟨l, hl⟩ := h n (faceMap i ∘ w) hw' hd'
  refine ⟨l, fun x hx => ?_⟩
  have hxΔ : x ∈ stdSimplexAff k := convexHull_subset_stdSimplexAff hw hx
  have hmem : faceMap i x ∈ convexHull ℝ (Set.range (faceMap i ∘ w)) := by
    rw [Set.range_comp]
    refine image_convexHull_subset (faceMap i) (fun x y a b hab => ?_) _ ⟨x, hx, rfl⟩
    rw [faceMap_eq_affVert]
    exact affVert_two _ x y a b hab
  have e2 : (σ.face i).extension x = σ.extension (faceMap i x) := by
    have e1 := (σ.face i).extension_apply ⟨x, hxΔ⟩
    have e3 := σ.extension_apply ⟨faceMap i x, faceMap_mem_stdSimplexAff i hxΔ⟩
    rw [SmoothSimplex.face_apply] at e1
    exact e1.trans e3.symm
  rw [e2]
  exact hl _ hmem

theorem SmoothSimplex.FineSmall.isSmall_of_mem_support {k : ℕ} {σ : SmoothSimplex I M k}
    {r : ℕ} (h : σ.FineSmall U r) {w : Fin (k + 1) → Fin k → ℝ}
    (hw : w ∈ (affSdIter (Fin k → ℝ) k r (Finsupp.single (stdVert k) 1)).support) :
    (σ.affComp w).IsSmall U := by
  obtain ⟨hv, hd⟩ := baryCoord_mem_meshSet_of_mem_support hw
  obtain ⟨l, hl⟩ := h k w hv hd
  exact σ.affComp_isSmall_of_hull w (fun j => mem_stdSimplexAff_of_baryCoord (hv j)) hl

/-- Stage (b): iterated subdivision makes every smooth simplex `U`-small. -/
theorem exists_affSdIter_isSmall (hU : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i) {k : ℕ}
    (σ : SmoothSimplex I M k) :
    ∃ r : ℕ, ∀ r' ≥ r, ∀ w ∈ (affSdIter (Fin k → ℝ) k r' (Finsupp.single (stdVert k) 1)).support,
      (σ.affComp w).IsSmall U := by
  obtain ⟨r, hr⟩ := σ.exists_fineSmall hU hcov
  exact ⟨r, fun r' hr' w hw => (hr.mono hr').isSmall_of_mem_support hw⟩

/-- A `U`-small simplex is `0`-fine. -/
theorem SmoothSimplex.IsSmall.fineSmall_zero {k : ℕ} {σ : SmoothSimplex I M k}
    (h : σ.IsSmall U) : σ.FineSmall U 0 := by
  obtain ⟨l, hl⟩ := h
  intro n w hw _
  refine ⟨l, fun x hx => ?_⟩
  have hxΔ := convexHull_subset_stdSimplexAff hw hx
  have e : σ.extension x = σ.1 ⟨x, hxΔ⟩ := σ.extension_apply ⟨x, hxΔ⟩
  rw [e]
  exact hl _

/-- Every `0`-simplex is small for a cover. -/
theorem SmoothSimplex.isSmall_zero (hcov : ∀ x, ∃ i, x ∈ U i) (σ : SmoothSimplex I M 0) :
    σ.IsSmall U := by
  obtain ⟨i, hi⟩ := hcov (σ.1 ⟨0, zero_mem_stdSimplexAff 0⟩)
  refine ⟨i, fun x => ?_⟩
  have hx : x = ⟨0, zero_mem_stdSimplexAff 0⟩ := Subtype.ext (Subsingleton.elim _ _)
  rw [hx]
  exact hi

theorem SmoothSimplex.IsSmall.face {k : ℕ} {σ : SmoothSimplex I M (k + 1)} (h : σ.IsSmall U)
    (i : Fin (k + 2)) : (σ.face i).IsSmall U := by
  obtain ⟨l, hl⟩ := h
  exact ⟨l, fun x => by
    rw [SmoothSimplex.face_apply]
    exact hl _⟩

end Small

end IndexTheory.DeRham

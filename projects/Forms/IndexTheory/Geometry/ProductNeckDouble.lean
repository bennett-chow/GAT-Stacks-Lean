import IndexTheory.Geometry.ProductNeckDomain
import DifferentialGeometry.Topology.Double.Basic
import DifferentialGeometry.Topology.Double.ClosedCover
import DifferentialGeometry.Topology.Manifold.OpenCoverAtlas

/-!
# The double of a product-neck domain: the height function

`K ⊆ M` is bounded by a product neck `c : Y × (−ε, ε) → M` (`c(z, s) ∈ K ↔ s ≤ 0`). The height
`r(x) = min(ε/2, max(0, −s(x)))` on the neck (and `ε/2` off it) is continuous on `K`, non-negative,
and vanishes exactly on `c(Y × {0}) = ∂K`. It is the height function of the double `Double B`,
`B = {r = 0}`.
-/

noncomputable section

open Set Filter Manifold DifferentialGeometry DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology

namespace IndexTheory

namespace NeckDouble

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "IR" => (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ))

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M] [T2Space M]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
  [CompactSpace Y]
  (c : PartialDiffeomorph IR (𝓡 4) (Y × ℝ) M ∞) (ε : ℝ)

/-- The open neck image `c(Y × (−ε, ε))`. -/
def neckSet : Set M := c '' (univ ×ˢ Ioo (-ε) ε)

open Classical in
/-- The height function on `M`: `min(ε/2, max(0, −s))` on the neck, `ε/2` elsewhere. -/
def height (x : M) : ℝ :=
  if x ∈ neckSet c ε then min (ε / 2) (max 0 (-(c.symm x).2)) else ε / 2

variable {c ε} (hε : 0 < ε) (hsrc : univ ×ˢ Ioo (-ε) ε ⊆ c.source)

include hsrc in
omit [IsManifold (𝓡 4) ∞ M] [T2Space M] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] in
theorem neckSet_subset_target : neckSet c ε ⊆ c.target := by
  rintro _ ⟨q, hq, rfl⟩
  exact c.toPartialEquiv.map_source (hsrc hq)

include hsrc in
omit [IsManifold (𝓡 4) ∞ M] [T2Space M] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] in
theorem isOpen_neckSet : IsOpen (neckSet c ε) :=
  c.toOpenPartialHomeomorph.isOpen_image_of_subset_source (isOpen_univ.prod isOpen_Ioo) hsrc

include hsrc in
omit [IsManifold (𝓡 4) ∞ M] [T2Space M] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] in
theorem symm_mem_of_mem_neckSet {x : M} (hx : x ∈ neckSet c ε) :
    c.symm x ∈ univ ×ˢ Ioo (-ε) ε ∧ c (c.symm x) = x := by
  obtain ⟨q, hq, rfl⟩ := hx
  have := c.toPartialEquiv.left_inv (hsrc hq)
  refine ⟨?_, ?_⟩
  · change c.toPartialEquiv.symm (c q) ∈ _
    rw [this]; exact hq
  · change c (c.toPartialEquiv.symm (c q)) = c q
    rw [this]

omit [IsManifold (𝓡 4) ∞ M] [T2Space M] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] in
theorem height_nonneg (hε : 0 < ε) (x : M) : 0 ≤ height c ε x := by
  unfold height
  split_ifs
  · exact le_min (by linarith) (le_max_left _ _)
  · linarith

include hε hsrc in
omit [IsManifold (𝓡 4) ∞ M] [T2Space M] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] in
/-- On the inner half of the neck, the height is minus the neck time. -/
theorem height_neck (z : Y) {s : ℝ} (hs : s ∈ Ioc (-(ε / 2)) 0) : height c ε (c (z, s)) = -s := by
  have hq : (z, s) ∈ (univ ×ˢ Ioo (-ε) ε : Set (Y × ℝ)) :=
    ⟨mem_univ _, show -ε < s by linarith [hs.1], show s < ε by linarith [hs.2]⟩
  have hmem : c (z, s) ∈ neckSet c ε := ⟨(z, s), hq, rfl⟩
  have hl : c.symm (c (z, s)) = (z, s) := c.toPartialEquiv.left_inv (hsrc hq)
  unfold height
  simp only [hmem, ↓reduceIte, hl]
  rw [max_eq_right (by linarith [hs.2]), min_eq_right (by linarith [hs.1])]

variable {K : Set M} (hside : ∀ z t, t ∈ Ioo (-ε) ε → (c (z, t) ∈ K ↔ t ≤ 0))

include hsrc hside in
omit [IsManifold (𝓡 4) ∞ M] [T2Space M] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] in
theorem neck_time_nonpos {x : M} (hxK : x ∈ K) (hW : x ∈ neckSet c ε) : (c.symm x).2 ≤ 0 := by
  obtain ⟨hs, hcx⟩ := symm_mem_of_mem_neckSet hsrc hW
  exact (hside (c.symm x).1 (c.symm x).2 hs.2).mp (by rw [Prod.mk.eta, hcx]; exact hxK)

include hε hsrc hside in
omit [IsManifold (𝓡 4) ∞ M] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] in
theorem continuousOn_height : ContinuousOn (height c ε) K := by
  intro x hx
  by_cases hW : x ∈ neckSet c ε
  · have hxT := neckSet_subset_target hsrc hW
    have hsymc : ContinuousAt c.symm x :=
      c.symm.contMDiffOn.continuousOn.continuousAt (c.open_target.mem_nhds hxT)
    have hf : ContinuousAt (fun y => min (ε / 2) (max 0 (-(c.symm y).2))) x :=
      ((continuous_const.min (continuous_const.max continuous_snd.neg)).continuousAt).comp
        (f := c.symm) hsymc
    have hev : height c ε =ᶠ[𝓝 x] fun y => min (ε / 2) (max 0 (-(c.symm y).2)) := by
      filter_upwards [(isOpen_neckSet hsrc).mem_nhds hW] with y hy
      unfold height
      simp only [hy, ↓reduceIte]
    exact (hf.congr_of_eventuallyEq hev).continuousWithinAt
  · set F : Set M := c '' (univ ×ˢ Icc (-(ε / 2)) (ε / 2)) with hF
    have hFsub : (univ ×ˢ Icc (-(ε / 2)) (ε / 2) : Set (Y × ℝ)) ⊆ univ ×ˢ Ioo (-ε) ε :=
      fun q hq => ⟨mem_univ _, by linarith [hq.2.1], by linarith [hq.2.2]⟩
    have hFc : IsCompact F :=
      (isCompact_univ.prod isCompact_Icc).image_of_continuousOn
        (c.contMDiffOn.continuousOn.mono (hFsub.trans hsrc))
    have hxF : x ∉ F := fun h => hW (image_mono hFsub h)
    have hev : height c ε =ᶠ[𝓝[K] x] fun _ => ε / 2 := by
      filter_upwards [nhdsWithin_le_nhds (hFc.isClosed.isOpen_compl.mem_nhds hxF),
        self_mem_nhdsWithin] with y hyF hyK
      unfold height
      split_ifs with hyW
      · obtain ⟨hs, hcy⟩ := symm_mem_of_mem_neckSet hsrc hyW
        have hle := neck_time_nonpos hsrc hside hyK hyW
        have hlt : (c.symm y).2 < -(ε / 2) := by
          by_contra hge
          exact hyF ⟨c.symm y, ⟨mem_univ _, not_lt.mp hge, by linarith⟩, hcy⟩
        rw [max_eq_right (by linarith), min_eq_left (by linarith)]
      · rfl
    have hx0 : height c ε x = ε / 2 := by unfold height; simp [hW]
    exact (continuousWithinAt_const.congr_of_eventuallyEq hev hx0)

include hε hsrc hside in
omit [IsManifold (𝓡 4) ∞ M] [T2Space M] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] in
/-- The height vanishes exactly on `c(Y × {0})`. -/
theorem height_eq_zero_iff {x : M} (hxK : x ∈ K) :
    height c ε x = 0 ↔ x ∈ range (fun z : Y => c (z, 0)) := by
  constructor
  · intro h0
    by_cases hW : x ∈ neckSet c ε
    · obtain ⟨hs, hcx⟩ := symm_mem_of_mem_neckSet hsrc hW
      have hle := neck_time_nonpos hsrc hside hxK hW
      unfold height at h0
      simp only [hW, ↓reduceIte] at h0
      have h1 : max 0 (-(c.symm x).2) = 0 := by
        rcases min_eq_iff.mp h0 with ⟨h, -⟩ | ⟨h, -⟩
        · linarith
        · exact h
      have h2 : (c.symm x).2 = 0 := by
        have := le_max_right 0 (-(c.symm x).2)
        linarith
      refine ⟨(c.symm x).1, ?_⟩
      show c ((c.symm x).1, 0) = x
      rw [← h2, Prod.mk.eta, hcx]
    · unfold height at h0
      simp only [hW, ↓reduceIte] at h0
      linarith
  · rintro ⟨z, rfl⟩
    rw [height_neck hε hsrc z ⟨by linarith, le_rfl⟩, neg_zero]

include hsrc hside in
omit [IsManifold (𝓡 4) ∞ M] [T2Space M] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] in
/-- Below the cap `ε/2`, a point of `K` is the neck point `c(z, −height)`. -/
theorem eq_neck_of_height_lt {x : M} (hxK : x ∈ K) (h : height c ε x < ε / 2) :
    x ∈ neckSet c ε ∧ (c.symm x).2 = -height c ε x ∧ c ((c.symm x).1, -height c ε x) = x := by
  have hW : x ∈ neckSet c ε := by
    by_contra hW
    unfold height at h
    simp [hW] at h
  obtain ⟨hs, hcx⟩ := symm_mem_of_mem_neckSet hsrc hW
  have hle := neck_time_nonpos hsrc hside hxK hW
  have hval : height c ε x = -(c.symm x).2 := by
    unfold height at h ⊢
    simp only [hW, ↓reduceIte] at h ⊢
    have h1 : max 0 (-(c.symm x).2) = -(c.symm x).2 := max_eq_right (by linarith)
    rw [h1] at h ⊢
    apply min_eq_right
    by_contra hc
    rw [min_eq_left (le_of_lt (not_le.mp hc))] at h
    exact lt_irrefl _ h
  refine ⟨hW, by linarith, ?_⟩
  rw [show -height c ε x = (c.symm x).2 by linarith, Prod.mk.eta, hcx]

section DoubleSpace

variable (c ε K)

/-- The seam `B = {height = 0} ⊆ K`. -/
def seamB : Set K := {x | height c ε x.val = 0}

/-- The double `K ∪_∂ K` of the domain. -/
abbrev NDouble := Double (seamB c ε K)

variable {c ε K}

/-- The height function on `K`. -/
def heightK : C(K, ℝ) :=
  ⟨K.domRestrict (height c ε), (continuousOn_height hε hsrc hside).domRestrict⟩

omit [IsManifold (𝓡 4) ∞ M] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] in
theorem heightK_apply (x : K) : heightK hε hsrc hside x = height c ε x.val := rfl

omit [IsManifold (𝓡 4) ∞ M] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] in
theorem heightK_seam (b : seamB c ε K) : heightK hε hsrc hside b.val = 0 := b.2

/-- The height on the double: `r` on the positive copy, `−r` on the negative copy. -/
def dHeight : C(NDouble c ε K, ℝ) :=
  doubleHeight (seamB c ε K) (heightK hε hsrc hside) (heightK_seam hε hsrc hside)

omit [IsManifold (𝓡 4) ∞ M] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] in
@[simp] theorem dHeight_pos (x : K) :
    dHeight hε hsrc hside (doublePositive (seamB c ε K) x) = height c ε x.val := rfl

omit [IsManifold (𝓡 4) ∞ M] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] in
@[simp] theorem dHeight_neg (x : K) :
    dHeight hε hsrc hside (doubleNegative (seamB c ε K) x) = -height c ε x.val := rfl

include hε hsrc hside in
omit [IsManifold (𝓡 4) ∞ M] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] in
theorem t2Space_nDouble (hK : IsCompact K) : T2Space (NDouble c ε K) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  exact t2Space_double (seamB c ε K) (heightK hε hsrc hside) (heightK_seam hε hsrc hside)
    (fun _ h => h)

omit [IsManifold (𝓡 4) ∞ M] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] in
theorem isEmbedding_realization (hK : IsCompact K) :
    Topology.IsEmbedding (doubleRealization (seamB c ε K) (heightK hε hsrc hside)
      (heightK_seam hε hsrc hside)) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  exact (isClosedEmbedding_doubleRealization (seamB c ε K) (heightK hε hsrc hside)
    (heightK_seam hε hsrc hside) (fun _ h => h)).isEmbedding

end DoubleSpace

section Patches

variable (hfr : frontier K ⊆ c '' (univ ×ˢ Ioo (-ε) ε)) (hK : IsCompact K)

include hε hsrc hside hK in
omit [IsManifold (𝓡 4) ∞ M] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] in
/-- The realization `w ↦ (fold w, height w)` of the double in `M × ℝ` is inducing. -/
theorem isInducing_toMR :
    Topology.IsInducing (fun w : NDouble c ε K =>
      (((doubleFold (seamB c ε K) w : K) : M), dHeight hε hsrc hside w)) := by
  have h1 := (isEmbedding_realization hε hsrc hside hK).isInducing
  have h2 : Topology.IsInducing (Prod.map (Subtype.val : K → M) (id : ℝ → ℝ)) :=
    (Topology.IsInducing.subtypeVal : Topology.IsInducing (Subtype.val : K → M)).prodMap
      (Topology.IsInducing.id : Topology.IsInducing (id : ℝ → ℝ))
  exact h2.comp h1

include hε hsrc hside hfr hK in
omit [IsManifold (𝓡 4) ∞ M] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] in
/-- Interior points have positive height. -/
theorem height_pos_of_mem_interior {x : M} (hx : x ∈ interior K) : 0 < height c ε x := by
  have hfront := frontier_productNeckDomain c hε hsrc hK.isClosed hside hfr
  rcases (height_nonneg (c := c) hε x).lt_or_eq with h | h
  · exact h
  · exfalso
    have hxr := (height_eq_zero_iff hε hsrc hside (interior_subset hx)).mp h.symm
    rw [← hfront] at hxr
    exact hxr.2 hx

include hε hsrc hside hfr hK in
omit [IsManifold (𝓡 4) ∞ M] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] in
/-- Points of `K` with positive height are interior. -/
theorem mem_interior_of_height_pos {x : M} (hxK : x ∈ K) (hx : 0 < height c ε x) : x ∈ interior K := by
  have hfront := frontier_productNeckDomain c hε hsrc hK.isClosed hside hfr
  by_contra hint
  have hfr' : x ∈ frontier K := by rw [hK.isClosed.frontier_eq]; exact ⟨hxK, hint⟩
  rw [hfront] at hfr'
  have := (height_eq_zero_iff hε hsrc hside hxK).mpr hfr'
  linarith

variable [Nonempty K]

open Classical in
/-- **The positive interior patch** `int K → D`. -/
def posPatch : OpenPartialHomeomorph M (NDouble c ε K) where
  toFun x := if h : x ∈ K then doublePositive (seamB c ε K) ⟨x, h⟩
    else doublePositive (seamB c ε K) (Classical.arbitrary K)
  invFun w := (doubleFold (seamB c ε K) w : M)
  source := interior K
  target := {w | 0 < dHeight hε hsrc hside w}
  map_source' x hx := by
    change 0 < dHeight hε hsrc hside _
    simp only [interior_subset hx, ↓reduceDIte, dHeight_pos]
    exact height_pos_of_mem_interior hε hsrc hside hfr hK hx
  map_target' w hw := by
    change 0 < dHeight hε hsrc hside w at hw
    rcases double_cases (seamB c ε K) w with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · rw [dHeight_pos] at hw
      exact mem_interior_of_height_pos hε hsrc hside hfr hK x.2 hw
    · rw [dHeight_neg] at hw
      exact absurd hw (not_lt.mpr (neg_nonpos.mpr (height_nonneg hε _)))
  left_inv' x hx := by
    change ((doubleFold (seamB c ε K) (if h : x ∈ K then _ else _) : K) : M) = x
    simp only [interior_subset hx, ↓reduceDIte, doubleFold_positive]
  right_inv' w hw := by
    change 0 < dHeight hε hsrc hside w at hw
    rcases double_cases (seamB c ε K) w with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · simp only [doubleFold_positive, x.2, ↓reduceDIte]
    · rw [dHeight_neg] at hw
      exact absurd hw (not_lt.mpr (neg_nonpos.mpr (height_nonneg hε _)))
  open_source := isOpen_interior
  open_target := isOpen_lt continuous_const (dHeight hε hsrc hside).continuous
  continuousOn_toFun := by
    rw [(isInducing_toMR hε hsrc hside hK).continuousOn_iff]
    have hc : ContinuousOn (fun x : M => (x, height c ε x)) (interior K) :=
      continuousOn_id.prodMk ((continuousOn_height hε hsrc hside).mono interior_subset)
    refine hc.congr fun x hx => ?_
    simp only [Function.comp_apply, interior_subset hx, ↓reduceDIte, doubleFold_positive, dHeight_pos]
  continuousOn_invFun :=
    (continuous_subtype_val.comp (doubleFold (seamB c ε K)).continuous).continuousOn

open Classical in
/-- **The negative interior patch** `int K → D`. -/
def negPatch : OpenPartialHomeomorph M (NDouble c ε K) where
  toFun x := if h : x ∈ K then doubleNegative (seamB c ε K) ⟨x, h⟩
    else doubleNegative (seamB c ε K) (Classical.arbitrary K)
  invFun w := (doubleFold (seamB c ε K) w : M)
  source := interior K
  target := {w | dHeight hε hsrc hside w < 0}
  map_source' x hx := by
    change dHeight hε hsrc hside _ < 0
    simp only [interior_subset hx, ↓reduceDIte, dHeight_neg]
    exact neg_neg_of_pos (height_pos_of_mem_interior hε hsrc hside hfr hK hx)
  map_target' w hw := by
    change dHeight hε hsrc hside w < 0 at hw
    rcases double_cases (seamB c ε K) w with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · rw [dHeight_pos] at hw
      exact absurd hw (not_lt.mpr (height_nonneg hε _))
    · rw [dHeight_neg] at hw
      exact mem_interior_of_height_pos hε hsrc hside hfr hK x.2 (neg_neg_iff_pos.mp hw)
  left_inv' x hx := by
    change ((doubleFold (seamB c ε K) (if h : x ∈ K then _ else _) : K) : M) = x
    simp only [interior_subset hx, ↓reduceDIte, doubleFold_negative]
  right_inv' w hw := by
    change dHeight hε hsrc hside w < 0 at hw
    rcases double_cases (seamB c ε K) w with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · rw [dHeight_pos] at hw
      exact absurd hw (not_lt.mpr (height_nonneg hε _))
    · simp only [doubleFold_negative, x.2, ↓reduceDIte]
  open_source := isOpen_interior
  open_target := isOpen_lt (dHeight hε hsrc hside).continuous continuous_const
  continuousOn_toFun := by
    rw [(isInducing_toMR hε hsrc hside hK).continuousOn_iff]
    have hc : ContinuousOn (fun x : M => (x, -height c ε x)) (interior K) :=
      continuousOn_id.prodMk ((continuousOn_height hε hsrc hside).mono interior_subset).neg
    refine hc.congr fun x hx => ?_
    simp only [Function.comp_apply, interior_subset hx, ↓reduceDIte, doubleFold_negative, dHeight_neg]
  continuousOn_invFun :=
    (continuous_subtype_val.comp (doubleFold (seamB c ε K)).continuous).continuousOn

end Patches

section Seam

variable (hK : IsCompact K) [Nonempty K]

omit [IsManifold (𝓡 4) ∞ M] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [Nonempty K] in
theorem height_fold (w : NDouble c ε K) :
    height c ε ((doubleFold (seamB c ε K) w : K) : M) = |dHeight hε hsrc hside w| := by
  rcases double_cases (seamB c ε K) w with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · rw [doubleFold_positive, dHeight_pos, abs_of_nonneg (height_nonneg hε _)]
  · rw [doubleFold_negative, dHeight_neg, abs_neg, abs_of_nonneg (height_nonneg hε _)]

include hε hside in
omit [IsManifold (𝓡 4) ∞ M] [T2Space M] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  [Nonempty K] in
theorem seamPoint_mem {q : Y × ℝ} (hq : q ∈ (univ ×ˢ Ioo (-(ε / 2)) (ε / 2) : Set (Y × ℝ))) :
    c (q.1, -|q.2|) ∈ K := by
  have h1 : |q.2| < ε / 2 := abs_lt.mpr hq.2
  refine (hside q.1 (-|q.2|) ⟨by linarith, by linarith [abs_nonneg q.2]⟩).mpr ?_
  linarith [abs_nonneg q.2]

open Classical in
/-- The seam map `q ↦ c(z, −|s|)` on the positive copy (`s ≤ 0`) or the negative copy (`s > 0`). -/
def seamFun (q : Y × ℝ) : NDouble c ε K :=
  if h : c (q.1, -|q.2|) ∈ K then
    (if q.2 ≤ 0 then doublePositive (seamB c ε K) ⟨_, h⟩ else doubleNegative (seamB c ε K) ⟨_, h⟩)
  else doublePositive (seamB c ε K) (Classical.arbitrary K)

include hε hside in
omit [IsManifold (𝓡 4) ∞ M] [T2Space M] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] in
theorem seamFun_fold {q : Y × ℝ} (hq : q ∈ (univ ×ˢ Ioo (-(ε / 2)) (ε / 2) : Set (Y × ℝ))) :
    ((doubleFold (seamB c ε K) (seamFun (c := c) (ε := ε) (K := K) q) : K) : M) = c (q.1, -|q.2|) := by
  have hm := seamPoint_mem hε hside hq
  unfold seamFun
  simp only [hm, ↓reduceDIte]
  split_ifs <;> simp

include hε hsrc hside in
omit [IsManifold (𝓡 4) ∞ M] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] in
theorem seamFun_height {q : Y × ℝ} (hq : q ∈ (univ ×ˢ Ioo (-(ε / 2)) (ε / 2) : Set (Y × ℝ))) :
    dHeight hε hsrc hside (seamFun (c := c) (ε := ε) (K := K) q) = -q.2 := by
  have hm := seamPoint_mem hε hside hq
  have h1 : |q.2| < ε / 2 := abs_lt.mpr hq.2
  unfold seamFun
  simp only [hm, ↓reduceDIte]
  split_ifs with hle
  · rw [dHeight_pos]
    show height c ε (c (q.1, -|q.2|)) = -q.2
    rw [abs_of_nonpos hle, neg_neg]
    exact height_neck hε hsrc q.1 ⟨by linarith [abs_of_nonpos hle], hle⟩
  · rw [dHeight_neg]
    show -height c ε (c (q.1, -|q.2|)) = -q.2
    have hpos : 0 < q.2 := lt_of_not_ge hle
    rw [abs_of_pos hpos, height_neck hε hsrc q.1 ⟨by linarith [abs_of_pos hpos], by linarith⟩, neg_neg]

/-- **The seam patch** `Y × (−ε/2, ε/2) → D`. -/
def seamPatch : OpenPartialHomeomorph (Y × ℝ) (NDouble c ε K) where
  toFun := seamFun (c := c) (ε := ε) (K := K)
  invFun w := ((c.symm ((doubleFold (seamB c ε K) w : K) : M)).1, -dHeight hε hsrc hside w)
  source := univ ×ˢ Ioo (-(ε / 2)) (ε / 2)
  target := {w | |dHeight hε hsrc hside w| < ε / 2}
  map_source' q hq := by
    change |dHeight hε hsrc hside _| < ε / 2
    rw [seamFun_height hε hsrc hside hq, abs_neg]
    exact abs_lt.mpr hq.2
  map_target' w hw := by
    change |dHeight hε hsrc hside w| < ε / 2 at hw
    obtain ⟨h1, h2⟩ := abs_lt.mp hw
    exact ⟨mem_univ _, by linarith, by linarith⟩
  left_inv' q hq := by
    rw [seamFun_fold hε hside hq, seamFun_height hε hsrc hside hq, neg_neg]
    have hsrc' : (q.1, -|q.2|) ∈ c.source :=
      hsrc ⟨mem_univ _, by linarith [abs_lt.mp (abs_lt.mpr hq.2), (abs_lt.mpr hq.2 : |q.2| < ε / 2)],
        by linarith [abs_nonneg q.2]⟩
    have hl : c.symm (c (q.1, -|q.2|)) = (q.1, -|q.2|) := c.toPartialEquiv.left_inv hsrc'
    rw [hl]
  right_inv' w hw := by
    change |dHeight hε hsrc hside w| < ε / 2 at hw
    set x := doubleFold (seamB c ε K) w with hx
    have hxh : height c ε (x : M) < ε / 2 := by rw [hx, height_fold]; exact hw
    obtain ⟨hW, hs2, hcx⟩ := eq_neck_of_height_lt hsrc hside x.2 hxh
    have habs : |-dHeight hε hsrc hside w| = height c ε (x : M) := by
      rw [abs_neg, hx, height_fold]
    change seamFun ((c.symm (x : M)).1, -dHeight hε hsrc hside w) = w
    unfold seamFun
    have hpt : c ((c.symm (x : M)).1, -|-dHeight hε hsrc hside w|) = (x : M) := by
      rw [habs]; exact hcx
    simp only [hpt, x.2, ↓reduceDIte]
    rcases double_cases (seamB c ε K) w with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · have hy : x = y := by rw [hx, doubleFold_positive]
      have hle : -dHeight hε hsrc hside (doublePositive (seamB c ε K) y) ≤ 0 := by
        rw [dHeight_pos]; linarith [height_nonneg (c := c) hε (y : M)]
      simp only [hle, ↓reduceIte]
      congr 1
    · have hy : x = y := by rw [hx, doubleFold_negative]
      split_ifs with hle
      · have h0 : height c ε (y : M) = 0 := by
          rw [dHeight_neg, neg_neg] at hle
          exact le_antisymm hle (height_nonneg hε _)
        have hyB : y ∈ seamB c ε K := h0
        rw [show (⟨(x : M), x.2⟩ : K) = y from Subtype.ext (by rw [hy])]
        exact double_seam (seamB c ε K) ⟨y, hyB⟩
      · congr 1
  open_source := isOpen_univ.prod isOpen_Ioo
  open_target := isOpen_lt (dHeight hε hsrc hside).continuous.abs continuous_const
  continuousOn_toFun := by
    rw [(isInducing_toMR hε hsrc hside hK).continuousOn_iff]
    have hmap : MapsTo (fun q : Y × ℝ => (q.1, -|q.2|)) (univ ×ˢ Ioo (-(ε / 2)) (ε / 2)) c.source :=
      fun q hq => hsrc ⟨mem_univ _, by linarith [(abs_lt.mpr hq.2 : |q.2| < ε / 2)],
        by linarith [abs_nonneg q.2]⟩
    have hc1 : ContinuousOn (fun q : Y × ℝ => c (q.1, -|q.2|)) (univ ×ˢ Ioo (-(ε / 2)) (ε / 2)) :=
      c.contMDiffOn.continuousOn.comp (continuous_fst.prodMk continuous_snd.abs.neg).continuousOn hmap
    refine (hc1.prodMk continuous_snd.neg.continuousOn).congr fun q hq => ?_
    simp only [Function.comp_apply]
    rw [seamFun_fold hε hside hq, seamFun_height hε hsrc hside hq]
    rfl
  continuousOn_invFun := by
    have hmap : MapsTo (fun w : NDouble c ε K => ((doubleFold (seamB c ε K) w : K) : M))
        {w | |dHeight hε hsrc hside w| < ε / 2} c.target := fun w hw => by
      have hxh : height c ε ((doubleFold (seamB c ε K) w : K) : M) < ε / 2 := by
        rw [height_fold]; exact hw
      exact neckSet_subset_target hsrc
        (eq_neck_of_height_lt hsrc hside (doubleFold (seamB c ε K) w).2 hxh).1
    have h1 : ContinuousOn (fun w : NDouble c ε K => c.symm ((doubleFold (seamB c ε K) w : K) : M))
        {w | |dHeight hε hsrc hside w| < ε / 2} :=
      c.symm.contMDiffOn.continuousOn.comp
        (continuous_subtype_val.comp (doubleFold (seamB c ε K)).continuous).continuousOn hmap
    exact (continuous_fst.comp_continuousOn h1).prodMk
      (dHeight hε hsrc hside).continuous.neg.continuousOn

end Seam

section Atlas

variable (hK : IsCompact K) [Nonempty K] (hfr : frontier K ⊆ c '' (univ ×ˢ Ioo (-ε) ε))

/-- The seam patch read from `M` through the neck: `x ↦ seamPatch (c⁻¹ x)`. -/
def seamPatchM : OpenPartialHomeomorph M (NDouble c ε K) :=
  c.symm.toOpenPartialHomeomorph.trans (seamPatch hε hsrc hside hK)

/-- The three patches of the double, all read from `M`. -/
inductive DPatch | pos | neg | seam

/-- The patches. -/
def patch : DPatch → OpenPartialHomeomorph M (NDouble c ε K)
  | .pos => posPatch hε hsrc hside hfr hK
  | .neg => negPatch hε hsrc hside hfr hK
  | .seam => seamPatchM hε hsrc hside hK

omit [IsManifold (𝓡 4) ∞ M] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] in
theorem mem_seamPatchM_target {w : NDouble c ε K} (hw : |dHeight hε hsrc hside w| < ε / 2) :
    w ∈ (seamPatchM hε hsrc hside hK).target := by
  refine ⟨hw, ?_⟩
  change ((c.symm ((doubleFold (seamB c ε K) w : K) : M)).1, -dHeight hε hsrc hside w) ∈ c.symm.target
  obtain ⟨h1, h2⟩ := abs_lt.mp hw
  exact hsrc ⟨mem_univ _, by linarith, by linarith⟩

omit [IsManifold (𝓡 4) ∞ M] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] in
theorem patch_cover (w : NDouble c ε K) : ∃ i, w ∈ (patch hε hsrc hside hK hfr i).target := by
  rcases lt_trichotomy (dHeight hε hsrc hside w) 0 with h | h | h
  · exact ⟨.neg, h⟩
  · refine ⟨.seam, mem_seamPatchM_target hε hsrc hside hK ?_⟩
    rw [h, abs_zero]; linarith
  · exact ⟨.pos, h⟩

/-- The reflection of the neck `c(z, s) ↦ c(z, −s)`. -/
def neckReflect (x : M) : M := c ((c.symm x).1, -(c.symm x).2)

include hsrc in
omit [IsManifold (𝓡 4) ∞ M] [T2Space M] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] in
theorem contMDiffOn_neckReflect :
    ContMDiffOn (𝓡 4) (𝓡 4) ∞ (neckReflect (c := c))
      {x | x ∈ c.target ∧ c.symm x ∈ (univ ×ˢ Ioo (-ε) ε : Set (Y × ℝ))} := by
  have h1 : ContMDiffOn (𝓡 4) IR ∞ c.symm
      {x | x ∈ c.target ∧ c.symm x ∈ (univ ×ˢ Ioo (-ε) ε : Set (Y × ℝ))} :=
    c.symm.contMDiffOn.mono fun x hx => hx.1
  have h2 : ContMDiffOn IR IR ∞ (fun q : Y × ℝ => (q.1, -q.2)) univ :=
    (contMDiff_fst.prodMk (contMDiff_snd.neg)).contMDiffOn
  have h3 : ContMDiffOn IR (𝓡 4) ∞ c (univ ×ˢ Ioo (-ε) ε) := c.contMDiffOn.mono hsrc
  refine h3.comp (h2.comp h1 (fun _ _ => mem_univ _)) ?_
  intro x hx
  exact ⟨mem_univ _, by linarith [hx.2.2.2], by linarith [hx.2.2.1]⟩

end Atlas

section Transitions

variable (hK : IsCompact K) [Nonempty K] (hfr : frontier K ⊆ c '' (univ ×ˢ Ioo (-ε) ε))

omit [IsManifold (𝓡 4) ∞ M] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] in
theorem seamPatchM_apply (x : M) :
    seamPatchM hε hsrc hside hK x = seamFun (c := c) (ε := ε) (K := K) (c.symm x) := rfl

omit [IsManifold (𝓡 4) ∞ M] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] in
theorem seamPatchM_symm_apply (w : NDouble c ε K) :
    (seamPatchM hε hsrc hside hK).symm w =
      c ((c.symm ((doubleFold (seamB c ε K) w : K) : M)).1, -dHeight hε hsrc hside w) := rfl

omit [IsManifold (𝓡 4) ∞ M] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] in
theorem mem_seamPatchM_source {x : M} (hx : x ∈ (seamPatchM hε hsrc hside hK).source) :
    x ∈ c.target ∧ c.symm x ∈ (univ ×ˢ Ioo (-(ε / 2)) (ε / 2) : Set (Y × ℝ)) := hx

omit [IsManifold (𝓡 4) ∞ M] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] in
/-- **The transitions of the double are smooth**: the identity on the positive and negative
patches, and the neck reflection between the negative and the seam patch. -/
theorem contMDiffOn_patch_transition (i j : DPatch) :
    ContMDiffOn (𝓡 4) (𝓡 4) ∞
      ((patch hε hsrc hside hK hfr i).trans (patch hε hsrc hside hK hfr j).symm)
      ((patch hε hsrc hside hK hfr i).trans (patch hε hsrc hside hK hfr j).symm).source := by
  classical
  have hid : ∀ (s : Set M) (f : M → M), EqOn f id s → ContMDiffOn (𝓡 4) (𝓡 4) ∞ f s :=
    fun s f h => contMDiffOn_id.congr h
  have hrefl : ∀ (s : Set M) (f : M → M),
      s ⊆ {x | x ∈ c.target ∧ c.symm x ∈ (univ ×ˢ Ioo (-ε) ε : Set (Y × ℝ))} →
      EqOn f (neckReflect (c := c)) s → ContMDiffOn (𝓡 4) (𝓡 4) ∞ f s :=
    fun s f hs h => ((contMDiffOn_neckReflect hsrc).mono hs).congr h
  have hhalf : ∀ x : M, c.symm x ∈ (univ ×ˢ Ioo (-(ε / 2)) (ε / 2) : Set (Y × ℝ)) →
      c.symm x ∈ (univ ×ˢ Ioo (-ε) ε : Set (Y × ℝ)) :=
    fun x hx => ⟨mem_univ _, by linarith [hx.2.1], by linarith [hx.2.2]⟩
  cases i <;> cases j
  -- pos → pos
  · exact hid _ _ fun x hx => (patch hε hsrc hside hK hfr .pos).left_inv hx.1
  -- pos → neg : empty
  · intro x hx
    exfalso
    have h1 : 0 < dHeight hε hsrc hside (patch hε hsrc hside hK hfr .pos x) :=
      (patch hε hsrc hside hK hfr .pos).map_source hx.1
    have h2 : dHeight hε hsrc hside (patch hε hsrc hside hK hfr .pos x) < 0 := hx.2
    linarith
  -- pos → seam : identity
  · refine hid _ _ fun x hx => ?_
    have hxK : x ∈ K := interior_subset hx.1
    have hw : |dHeight hε hsrc hside (patch hε hsrc hside hK hfr .pos x)| < ε / 2 := hx.2.1
    change (seamPatchM hε hsrc hside hK).symm (posPatch hε hsrc hside hfr hK x) = x
    rw [seamPatchM_symm_apply]
    have hp : posPatch hε hsrc hside hfr hK x = doublePositive (seamB c ε K) ⟨x, hxK⟩ := by
      change (if h : x ∈ K then _ else _) = _
      simp only [hxK, ↓reduceDIte]
    rw [hp, doubleFold_positive, dHeight_pos]
    change |dHeight hε hsrc hside (posPatch hε hsrc hside hfr hK x)| < ε / 2 at hw
    rw [hp, dHeight_pos] at hw
    have hlt : height c ε x < ε / 2 := by
      rwa [abs_of_nonneg (height_nonneg hε _)] at hw
    exact (eq_neck_of_height_lt hsrc hside hxK hlt).2.2
  -- neg → pos : empty
  · intro x hx
    exfalso
    have h1 : dHeight hε hsrc hside (patch hε hsrc hside hK hfr .neg x) < 0 :=
      (patch hε hsrc hside hK hfr .neg).map_source hx.1
    have h2 : 0 < dHeight hε hsrc hside (patch hε hsrc hside hK hfr .neg x) := hx.2
    linarith
  -- neg → neg
  · exact hid _ _ fun x hx => (patch hε hsrc hside hK hfr .neg).left_inv hx.1
  -- neg → seam : reflection
  · have hxdata : ∀ x ∈ ((patch hε hsrc hside hK hfr .neg).trans
        (patch hε hsrc hside hK hfr .seam).symm).source,
        x ∈ K ∧ height c ε x < ε / 2 := by
      intro x hx
      have hxK : x ∈ K := interior_subset hx.1
      have hw : |dHeight hε hsrc hside (patch hε hsrc hside hK hfr .neg x)| < ε / 2 := hx.2.1
      have hn : negPatch hε hsrc hside hfr hK x = doubleNegative (seamB c ε K) ⟨x, hxK⟩ := by
        change (if h : x ∈ K then _ else _) = _
        simp only [hxK, ↓reduceDIte]
      change |dHeight hε hsrc hside (negPatch hε hsrc hside hfr hK x)| < ε / 2 at hw
      rw [hn, dHeight_neg, abs_neg, abs_of_nonneg (height_nonneg hε _)] at hw
      exact ⟨hxK, hw⟩
    refine hrefl _ _ (fun x hx => ?_) fun x hx => ?_
    · obtain ⟨hxK, hlt⟩ := hxdata x hx
      obtain ⟨hW, -, -⟩ := eq_neck_of_height_lt hsrc hside hxK hlt
      exact ⟨neckSet_subset_target hsrc hW, (symm_mem_of_mem_neckSet hsrc hW).1⟩
    · obtain ⟨hxK, hlt⟩ := hxdata x hx
      obtain ⟨-, hs2, -⟩ := eq_neck_of_height_lt hsrc hside hxK hlt
      change (seamPatchM hε hsrc hside hK).symm (negPatch hε hsrc hside hfr hK x) = neckReflect x
      have hn : negPatch hε hsrc hside hfr hK x = doubleNegative (seamB c ε K) ⟨x, hxK⟩ := by
        change (if h : x ∈ K then _ else _) = _
        simp only [hxK, ↓reduceDIte]
      rw [seamPatchM_symm_apply, hn, doubleFold_negative, dHeight_neg, neg_neg]
      unfold neckReflect
      rw [hs2, neg_neg]
  -- seam → pos : identity
  · refine hid _ _ fun x hx => ?_
    obtain ⟨hxT, hq⟩ := mem_seamPatchM_source hε hsrc hside hK hx.1
    have hpos : 0 < dHeight hε hsrc hside (seamPatchM hε hsrc hside hK x) := hx.2
    rw [seamPatchM_apply, seamFun_height hε hsrc hside hq] at hpos
    change ((doubleFold (seamB c ε K) (seamPatchM hε hsrc hside hK x) : K) : M) = x
    rw [seamPatchM_apply, seamFun_fold hε hside hq, abs_of_neg (by linarith), neg_neg, Prod.mk.eta]
    exact c.toPartialEquiv.right_inv hxT
  -- seam → neg : reflection
  · refine hrefl _ _ (fun x hx => ?_) fun x hx => ?_
    · obtain ⟨hxT, hq⟩ := mem_seamPatchM_source hε hsrc hside hK hx.1
      exact ⟨hxT, hhalf x hq⟩
    · obtain ⟨hxT, hq⟩ := mem_seamPatchM_source hε hsrc hside hK hx.1
      have hneg : dHeight hε hsrc hside (seamPatchM hε hsrc hside hK x) < 0 := hx.2
      rw [seamPatchM_apply, seamFun_height hε hsrc hside hq] at hneg
      change ((doubleFold (seamB c ε K) (seamPatchM hε hsrc hside hK x) : K) : M) = neckReflect x
      rw [seamPatchM_apply, seamFun_fold hε hside hq, abs_of_pos (by linarith)]
      rfl
  -- seam → seam
  · exact hid _ _ fun x hx => (patch hε hsrc hside hK hfr .seam).left_inv hx.1

end Transitions

section Structure

variable (hK : IsCompact K) [Nonempty K] (hfr : frontier K ⊆ c '' (univ ×ˢ Ioo (-ε) ε))

/-- **The smooth structure of the double**, from the three patches. -/
@[reducible]
def dCharted : ChartedSpace E4 (NDouble c ε K) :=
  DifferentialGeometry.Manifold.openCoverChartedSpace (fun _ : DPatch => E4) (fun _ => E4)
    (fun _ => M) (fun _ => 𝓡 4) (fun _ => ContinuousLinearEquiv.refl ℝ E4)
    (patch hε hsrc hside hK hfr) (patch_cover hε hsrc hside hK hfr)
    (fun _ _ _ => BoundarylessManifold.isInteriorPoint)

omit [IsManifold (𝓡 3) ∞ Y] [T2Space Y] in
theorem dIsManifold :
    let _ := dCharted hε hsrc hside hK hfr
    IsManifold (𝓡 4) ∞ (NDouble c ε K) :=
  DifferentialGeometry.Manifold.isManifold_openCoverChartedSpace (fun _ : DPatch => E4)
    (fun _ => E4) (fun _ => M) (fun _ => 𝓡 4) (fun _ => ContinuousLinearEquiv.refl ℝ E4)
    (patch hε hsrc hside hK hfr) (patch_cover hε hsrc hside hK hfr)
    (fun _ _ _ => BoundarylessManifold.isInteriorPoint)
    (contMDiffOn_patch_transition hε hsrc hside hK hfr)

omit [IsManifold (𝓡 3) ∞ Y] [T2Space Y] in
theorem contMDiffOn_patch (i : DPatch) :
    let _ := dCharted hε hsrc hside hK hfr
    ContMDiffOn (𝓡 4) (𝓡 4) ∞ (patch hε hsrc hside hK hfr i) (patch hε hsrc hside hK hfr i).source :=
  DifferentialGeometry.Manifold.contMDiffOn_openCover_parametrization (fun _ : DPatch => E4)
    (fun _ => E4) (fun _ => M) (fun _ => 𝓡 4) (fun _ => ContinuousLinearEquiv.refl ℝ E4)
    (patch hε hsrc hside hK hfr) (patch_cover hε hsrc hside hK hfr)
    (fun _ _ _ => BoundarylessManifold.isInteriorPoint)
    (contMDiffOn_patch_transition hε hsrc hside hK hfr) i

omit [IsManifold (𝓡 3) ∞ Y] [T2Space Y] in
theorem contMDiffOn_patch_symm (i : DPatch) :
    let _ := dCharted hε hsrc hside hK hfr
    ContMDiffOn (𝓡 4) (𝓡 4) ∞ (patch hε hsrc hside hK hfr i).symm
      (patch hε hsrc hside hK hfr i).target :=
  DifferentialGeometry.Manifold.contMDiffOn_openCover_inverse (fun _ : DPatch => E4)
    (fun _ => E4) (fun _ => M) (fun _ => 𝓡 4) (fun _ => ContinuousLinearEquiv.refl ℝ E4)
    (patch hε hsrc hside hK hfr) (patch_cover hε hsrc hside hK hfr)
    (fun _ _ _ => BoundarylessManifold.isInteriorPoint)
    (contMDiffOn_patch_transition hε hsrc hside hK hfr) i

include hK in
omit [IsManifold (𝓡 4) ∞ M] [T2Space M] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  [Nonempty K] in
theorem compactSpace_nDouble : CompactSpace (NDouble c ε K) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  infer_instance

end Structure

end NeckDouble

end IndexTheory

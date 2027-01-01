import Continuation.SignatureSmoothSubdivision.AffineVertices
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.BarycenterBounds

/-! The sharp barycenter bound controls the mesh of iterates on the original affine model. -/

noncomputable section
open scoped Manifold ContDiff
namespace IndexTheory.DeRham

variable (F : Type*) [AddCommGroup F] [Module ℝ F] in
/-- Iterated barycentric subdivision of affine chains. -/
def affSdIter (m : ℕ) : ℕ → AffChain F m →ₗ[ℝ] AffChain F m
  | 0 => LinearMap.id
  | r + 1 => affSdIter m r ∘ₗ affSd F m

/-! ### Mesh of iterated subdivisions -/

/-- A linear map sends chains supported on `s` into `T` once it sends the single vertex lists of
`s` into `T`. -/
theorem map_mem_of_mem_supported {F : Type*} {m : ℕ} {N : Type*} [AddCommGroup N] [Module ℝ N]
    (φ : AffChain F m →ₗ[ℝ] N) {T : Submodule ℝ N} {s : Set (Fin (m + 1) → F)}
    (h : ∀ w ∈ s, φ (Finsupp.single w 1) ∈ T) {c : AffChain F m}
    (hc : c ∈ Finsupp.supported ℝ ℝ s) : φ c ∈ T := by
  rw [Finsupp.supported_eq_span_single] at hc
  have hle : Submodule.span ℝ ((fun w => Finsupp.single w (1 : ℝ)) '' s) ≤ T.comap φ :=
    Submodule.span_le.2 (by
      rintro _ ⟨w, hw, rfl⟩
      exact h w hw)
  exact hle hc

theorem div_succ_le_div_succ (m : ℕ) :
    (m : ℝ) / (m + 1) ≤ ((m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) + 1) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  nlinarith

section Mesh

variable {F : Type*} [NormedAddCommGroup F]

/-- Vertex lists with all vertices in `A` and vertex diameter at most `δ`. -/
def meshSet (m : ℕ) (A : Set F) (δ : ℝ) : Set (Fin (m + 1) → F) :=
  {w | (∀ j, w j ∈ A) ∧ Metric.diam (Set.range w) ≤ δ}

theorem meshSet_mono {m : ℕ} {A B : Set F} {δ ε : ℝ} (hAB : A ⊆ B) (hδε : δ ≤ ε) :
    meshSet m A δ ⊆ meshSet m B ε :=
  fun _ hw => ⟨fun j => hAB (hw.1 j), hw.2.trans hδε⟩

variable [NormedSpace ℝ F]

theorem affBary_eq_affineSimplexBarycenter {m : ℕ} (v : Fin (m + 1) → F) :
    affBary v = DifferentialGeometry.Topology.affineSimplexBarycenter m v := by
  have h := DifferentialGeometry.Topology.affineSimplexBarycenter_sub m v 0
  simp only [sub_zero] at h
  rw [affBary, ← Finset.smul_sum, h]

/-- One barycentric subdivision of a vertex list: every new vertex list lies in the convex hull
of the old one and has diameter at most `m/(m+1)` times the old diameter. -/
theorem affSd_single_mem_supported : ∀ (m : ℕ) (v : Fin (m + 1) → F),
    affSd F m (Finsupp.single v 1) ∈ Finsupp.supported ℝ ℝ
      (meshSet m (convexHull ℝ (Set.range v)) ((m : ℝ) / (m + 1) * Metric.diam (Set.range v)))
  | 0, v => by
    rw [affSd_zero]
    refine Finsupp.single_mem_supported ℝ _ ⟨fun j => subset_convexHull ℝ _ ⟨j, rfl⟩, ?_⟩
    have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
    rw [Metric.diam_subsingleton (Set.subsingleton_range v)]
    simp
  | m + 1, v => by
    have hbd : Bornology.IsBounded (Set.range v) := (Set.finite_range v).isBounded
    have hD0 : 0 ≤ Metric.diam (Set.range v) := Metric.diam_nonneg
    have h1 : affSd F m (affBoundary F m (Finsupp.single v 1)) ∈ Finsupp.supported ℝ ℝ
        (meshSet m (convexHull ℝ (Set.range v))
          ((m : ℝ) / (m + 1) * Metric.diam (Set.range v))) := by
      rw [affBoundary_single, map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [map_smul]
      refine Submodule.smul_mem _ _ ?_
      refine Finsupp.supported_mono (meshSet_mono ?_ ?_)
        (affSd_single_mem_supported m (v ∘ i.succAbove))
      · exact convexHull_mono (Set.range_comp_subset_range _ _)
      · exact mul_le_mul_of_nonneg_left
          (Metric.diam_mono (Set.range_comp_subset_range _ _) hbd) (by positivity)
    rw [affSd_succ_single]
    refine map_mem_of_mem_supported (affCone (affBary v) m) (fun w hw => ?_) h1
    rw [affCone_single]
    have hbar : ∀ l, dist (affBary v) (w l) ≤
        ((m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) + 1) * Metric.diam (Set.range v) := fun l => by
      rw [affBary_eq_affineSimplexBarycenter]
      exact DifferentialGeometry.Topology.affineSimplexBarycenter_dist_convexHull (m + 1) v
        (hw.1 l)
    have hwb : Bornology.IsBounded (Set.range w) := (Set.finite_range w).isBounded
    have hww : ∀ j l, dist (w j) (w l) ≤
        ((m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) + 1) * Metric.diam (Set.range v) := fun j l =>
      (Metric.dist_le_diam_of_mem hwb ⟨j, rfl⟩ ⟨l, rfl⟩).trans
        (hw.2.trans (mul_le_mul_of_nonneg_right (div_succ_le_div_succ m) hD0))
    refine Finsupp.single_mem_supported ℝ _ ⟨fun j => ?_, ?_⟩
    · refine Fin.cases ?_ (fun l => ?_) j
      · rw [Fin.cons_zero, affBary_eq_affineSimplexBarycenter]
        exact DifferentialGeometry.Topology.affineSimplexBarycenter_mem (m + 1) v
          (convex_convexHull ℝ _) (fun i => subset_convexHull ℝ _ ⟨i, rfl⟩)
      · rw [Fin.cons_succ]
        exact hw.1 l
    · refine Metric.diam_le_of_forall_dist_le (mul_nonneg (by positivity) hD0) ?_
      rintro _ ⟨j, rfl⟩ _ ⟨l, rfl⟩
      refine Fin.cases ?_ (fun j' => ?_) j <;> refine Fin.cases ?_ (fun l' => ?_) l
      · rw [Fin.cons_zero, dist_self]
        exact mul_nonneg (by positivity) hD0
      · rw [Fin.cons_zero, Fin.cons_succ]
        exact hbar l'
      · rw [Fin.cons_zero, Fin.cons_succ, dist_comm]
        exact hbar j'
      · rw [Fin.cons_succ, Fin.cons_succ]
        exact hww j' l'

/-- Subdivision shrinks the mesh of every chain carried by a convex set. -/
theorem affSd_mem_supported {m : ℕ} {A : Set F} (hA : Convex ℝ A) {δ : ℝ}
    {c : AffChain F m} (hc : c ∈ Finsupp.supported ℝ ℝ (meshSet m A δ)) :
    affSd F m c ∈ Finsupp.supported ℝ ℝ (meshSet m A ((m : ℝ) / (m + 1) * δ)) :=
  map_mem_of_mem_supported (affSd F m) (fun w (hw : w ∈ meshSet m A δ) =>
    Finsupp.supported_mono (meshSet_mono (convexHull_min (Set.range_subset_iff.2 hw.1) hA)
      (mul_le_mul_of_nonneg_left hw.2 (by positivity))) (affSd_single_mem_supported m w)) hc

/-- Iterated subdivision shrinks the mesh geometrically. -/
theorem affSdIter_mem_supported {m : ℕ} {A : Set F} (hA : Convex ℝ A) (r : ℕ) :
    ∀ {δ : ℝ} {c : AffChain F m}, c ∈ Finsupp.supported ℝ ℝ (meshSet m A δ) →
      affSdIter F m r c ∈ Finsupp.supported ℝ ℝ (meshSet m A (((m : ℝ) / (m + 1)) ^ r * δ)) := by
  induction r with
  | zero =>
    intro δ c hc
    rw [pow_zero, one_mul]
    exact hc
  | succ r ih =>
    intro δ c hc
    have h := ih (affSd_mem_supported hA hc)
    rw [← mul_assoc, ← pow_succ] at h
    exact h

end Mesh
/-! ### Barycentric coordinates of vertex lists -/

/-- Drop the zeroth barycentric coordinate (inverse of `baryCoord`). -/
def baryTail {m : ℕ} (p : Fin (m + 1) → ℝ) : Fin m → ℝ :=
  Fin.tail p

theorem tail_baryCoord {m : ℕ} (x : Fin m → ℝ) : baryTail (baryCoord x) = x := by
  simp [baryTail, baryCoord]

theorem continuous_baryTail {m : ℕ} : Continuous (baryTail : (Fin (m + 1) → ℝ) → Fin m → ℝ) :=
  continuous_pi fun _ => continuous_apply _

theorem baryCoord_affBary {k n : ℕ} (v : Fin (n + 1) → Fin k → ℝ) :
    baryCoord (affBary v) = affBary (baryCoord ∘ v) := by
  unfold affBary
  rw [baryCoord_affComb _ _ v]
  · rfl
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp

theorem baryCoord_affVert {k m : ℕ} (w : Fin (m + 1) → Fin k → ℝ) (y : Fin m → ℝ) :
    baryCoord (affVert w y) = affVert (baryCoord ∘ w) y :=
  baryCoord_affComb _ (sum_baryCoord y) w

theorem affMap_affSdIter {F G : Type*} [AddCommGroup F] [Module ℝ F] [AddCommGroup G]
    [Module ℝ G] (L : F → G)
    (hL : ∀ (n : ℕ) (v : Fin (n + 1) → F), L (affBary v) = affBary (L ∘ v)) (m r : ℕ)
    (c : AffChain F m) : affMap L m (affSdIter F m r c) = affSdIter G m r (affMap L m c) := by
  induction r generalizing c with
  | zero => rfl
  | succ r ih =>
    simp only [affSdIter, LinearMap.comp_apply]
    rw [ih, affMap_affSd L hL]

/-! ### Affine images of convex hulls and the barycentric standard simplex -/

theorem image_convexHull_subset {F G : Type*} [AddCommGroup F] [Module ℝ F] [AddCommGroup G]
    [Module ℝ G] (L : F → G)
    (hL : ∀ (x y : F) (a b : ℝ), a + b = 1 → L (a • x + b • y) = a • L x + b • L y)
    (s : Set F) : L '' convexHull ℝ s ⊆ convexHull ℝ (L '' s) := by
  have hconv : Convex ℝ (L ⁻¹' convexHull ℝ (L '' s)) := by
    intro x hx y hy a b ha hb hab
    rw [Set.mem_preimage, hL x y a b hab]
    exact convex_convexHull ℝ _ hx hy ha hb hab
  have hsub : s ⊆ L ⁻¹' convexHull ℝ (L '' s) :=
    fun y hy => subset_convexHull ℝ (L '' s) (Set.mem_image_of_mem L hy)
  rintro _ ⟨x, hx, rfl⟩
  exact convexHull_min hsub hconv hx

theorem affVert_two {F : Type*} [AddCommGroup F] [Module ℝ F] {m : ℕ} (w : Fin (m + 1) → F)
    (x y : Fin m → ℝ) (a b : ℝ) (hab : a + b = 1) :
    affVert w (a • x + b • y) = a • affVert w x + b • affVert w y := by
  have h := affVert_affComb w ![a, b] (by simp [Fin.sum_univ_two, hab]) ![x, y]
  simpa [Fin.sum_univ_two] using h

theorem baryCoord_two {m : ℕ} (x y : Fin m → ℝ) (a b : ℝ) (hab : a + b = 1) :
    baryCoord (a • x + b • y) = a • baryCoord x + b • baryCoord y := by
  have h := baryCoord_affComb ![a, b] (by simp [Fin.sum_univ_two, hab]) ![x, y]
  simpa [Fin.sum_univ_two] using h

/-- The standard simplex in barycentric coordinates. -/
def stdBary (n : ℕ) : Set (Fin n → ℝ) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

theorem convex_stdBary (n : ℕ) : Convex ℝ (stdBary n) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.2, hy.2, mul_one, hab]

theorem le_one_of_mem_stdBary {n : ℕ} {p : Fin n → ℝ} (hp : p ∈ stdBary n) (i : Fin n) :
    p i ≤ 1 := by
  have h := Finset.single_le_sum (f := p) (fun j _ => hp.1 j) (Finset.mem_univ i)
  rw [hp.2] at h
  exact h

theorem isCompact_stdBary (n : ℕ) : IsCompact (stdBary n) := by
  have hcl : IsClosed (stdBary n) := by
    have h : stdBary n = (⋂ i, {p : Fin n → ℝ | 0 ≤ p i}) ∩ {p | ∑ i, p i = 1} := by
      ext p
      simp [stdBary]
    rw [h]
    exact IsClosed.inter
      (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i))
      (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  refine (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := 1)).of_isClosed_subset hcl ?_
  intro p hp
  exact ⟨fun i => hp.1 i, fun i => le_one_of_mem_stdBary hp i⟩

theorem single_mem_stdBary {n : ℕ} (j : Fin n) : (Pi.single j 1 : Fin n → ℝ) ∈ stdBary n := by
  refine ⟨fun i => ?_, ?_⟩
  · rw [Pi.single_apply]
    split_ifs <;> norm_num
  · simp

theorem dist_le_one_of_mem_stdBary {n : ℕ} {p q : Fin n → ℝ}
    (hp : p ∈ stdBary n) (hq : q ∈ stdBary n) : dist p q ≤ 1 := by
  refine (dist_pi_le_iff zero_le_one).2 fun i => ?_
  have hp1 := le_one_of_mem_stdBary hp i
  have hq1 := le_one_of_mem_stdBary hq i
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [hp.1 i, hq.1 i]

theorem diam_range_le_one {n m : ℕ} (v : Fin (m + 1) → Fin n → ℝ)
    (hv : ∀ j, v j ∈ stdBary n) : Metric.diam (Set.range v) ≤ 1 := by
  refine Metric.diam_le_of_forall_dist_le zero_le_one ?_
  rintro _ ⟨j, rfl⟩ _ ⟨l, rfl⟩
  exact dist_le_one_of_mem_stdBary (hv j) (hv l)

theorem insertNth_zero_mem_stdBary {k : ℕ} (i : Fin (k + 2)) {p : Fin (k + 1) → ℝ}
    (hp : p ∈ stdBary (k + 1)) :
    (Fin.insertNth i 0 p : Fin (k + 2) → ℝ) ∈ stdBary (k + 2) := by
  refine ⟨fun j => ?_, ?_⟩
  · rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨j', rfl⟩
    · rw [Fin.insertNth_apply_same]
    · rw [Fin.insertNth_apply_succAbove]
      exact hp.1 j'
  · rw [Fin.sum_insertNth, zero_add, hp.2]

theorem isometry_insertNth_zero {k : ℕ} (i : Fin (k + 2)) :
    Isometry (fun p : Fin (k + 1) → ℝ => (Fin.insertNth i 0 p : Fin (k + 2) → ℝ)) :=
  Isometry.of_dist_eq fun p q => by
    rw [Fin.dist_insertNth_insertNth, dist_self, max_eq_right dist_nonneg]

/-- Every vertex list occurring in an iterated subdivision of the model simplex has its vertices
in the model simplex and barycentric (sup-metric) diameter at most `(k/(k+1))^r`. -/
theorem baryCoord_mem_meshSet_of_mem_support {k r : ℕ} {w : Fin (k + 1) → Fin k → ℝ}
    (hw : w ∈ (affSdIter (Fin k → ℝ) k r (Finsupp.single (stdVert k) 1)).support) :
    baryCoord ∘ w ∈ meshSet k (stdBary (k + 1)) (((k : ℝ) / (k + 1)) ^ r) := by
  classical
  have hvert : ∀ j, (baryCoord ∘ stdVert k) j ∈ stdBary (k + 1) := fun j => by
    rw [Function.comp_apply, baryCoord_stdVert]
    exact single_mem_stdBary j
  have hV : Finsupp.single (baryCoord ∘ stdVert k) (1 : ℝ) ∈ Finsupp.supported ℝ ℝ
      (meshSet k (stdBary (k + 1)) 1) :=
    Finsupp.single_mem_supported ℝ _ ⟨hvert, diam_range_le_one _ hvert⟩
  have h := affSdIter_mem_supported (convex_stdBary _) r hV
  rw [mul_one, ← affMap_single, ← affMap_affSdIter _ (fun n v => baryCoord_affBary v), affMap,
    Finsupp.lmapDomain_apply, Finsupp.mem_supported,
    Finsupp.mapDomain_support_of_injective] at h
  · exact h (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hw))
  · intro a b hab
    funext j
    exact baryCoord_injective (congrFun hab j)

end IndexTheory.DeRham

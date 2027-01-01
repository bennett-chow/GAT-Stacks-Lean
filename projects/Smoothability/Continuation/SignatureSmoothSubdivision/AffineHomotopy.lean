import Continuation.SignatureSmoothSubdivision.Mesh

/-! Iteration of the subdivision homotopy and its geometric carriers. -/

noncomputable section
open scoped Manifold ContDiff
namespace IndexTheory.DeRham

/-- Vertex lists with all vertices in `A`. -/
def carrierSet {F : Type*} (m : ℕ) (A : Set F) : Set (Fin (m + 1) → F) :=
  {w | ∀ j, w j ∈ A}

theorem affSd_single_mem_carrier {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (m : ℕ)
    (v : Fin (m + 1) → F) :
    affSd F m (Finsupp.single v 1) ∈
      Finsupp.supported ℝ ℝ (carrierSet m (convexHull ℝ (Set.range v))) :=
  Finsupp.supported_mono (s := meshSet m (convexHull ℝ (Set.range v))
    ((m : ℝ) / (m + 1) * Metric.diam (Set.range v))) (fun _ hw => hw.1)
    (affSd_single_mem_supported m v)

/-- The subdivision homotopy of a vertex list is carried by the convex hull of its vertices. -/
theorem affHt_single_mem_carrier {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ∀ (m : ℕ) (v : Fin (m + 1) → F), affHt F m (Finsupp.single v 1) ∈
      Finsupp.supported ℝ ℝ (carrierSet (m + 1) (convexHull ℝ (Set.range v)))
  | 0, v => by
    rw [affHt_zero]
    exact Submodule.zero_mem _
  | m + 1, v => by
    have hbd : Finsupp.single v (1 : ℝ) ∈
        Finsupp.supported ℝ ℝ (carrierSet (m + 1) (convexHull ℝ (Set.range v))) :=
      Finsupp.single_mem_supported ℝ _ fun j => subset_convexHull ℝ _ ⟨j, rfl⟩
    have hT : affHt F m (affBoundary F m (Finsupp.single v 1)) ∈
        Finsupp.supported ℝ ℝ (carrierSet (m + 1) (convexHull ℝ (Set.range v))) := by
      rw [affBoundary_single, map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [map_smul]
      refine Submodule.smul_mem _ _ ?_
      have hsub : carrierSet (m + 1) (convexHull ℝ (Set.range (v ∘ i.succAbove))) ⊆
          carrierSet (m + 1) (convexHull ℝ (Set.range v)) :=
        fun w hw j => convexHull_mono (Set.range_comp_subset_range _ _) (hw j)
      exact Finsupp.supported_mono hsub (affHt_single_mem_carrier m (v ∘ i.succAbove))
    have hx := Submodule.sub_mem _ (Submodule.sub_mem _ hbd (affSd_single_mem_carrier (m + 1) v)) hT
    rw [affHt_succ_single]
    refine map_mem_of_mem_supported (affCone (affBary v) (m + 1)) (fun w hw => ?_) hx
    rw [affCone_single]
    refine Finsupp.single_mem_supported ℝ _ fun j => ?_
    refine Fin.cases ?_ (fun l => ?_) j
    · rw [Fin.cons_zero, affBary_eq_affineSimplexBarycenter]
      exact DifferentialGeometry.Topology.affineSimplexBarycenter_mem (m + 1) v
        (convex_convexHull ℝ _) (fun i => subset_convexHull ℝ _ ⟨i, rfl⟩)
    · rw [Fin.cons_succ]
      exact hw l

/-! ### The chain homotopy `D_r` between the identity and `Sd^r` -/

section ChainHomotopy

variable {F : Type*} [AddCommGroup F] [Module ℝ F]

theorem affSd_affSdIter (m i : ℕ) (c : AffChain F m) :
    affSd F m (affSdIter F m i c) = affSdIter F m (i + 1) c := by
  induction i generalizing c with
  | zero => rfl
  | succ i ih =>
    change affSd F m (affSdIter F m i (affSd F m c)) = affSdIter F m (i + 1) (affSd F m c)
    exact ih (affSd F m c)

theorem affBoundary_affSdIter (m i : ℕ) (c : AffChain F (m + 1)) :
    affBoundary F m (affSdIter F (m + 1) i c) = affSdIter F m i (affBoundary F m c) := by
  induction i generalizing c with
  | zero => rfl
  | succ i ih =>
    change affBoundary F m (affSdIter F (m + 1) i (affSd F (m + 1) c)) =
      affSdIter F m i (affSd F m (affBoundary F m c))
    rw [ih, affBoundary_affSd]

variable (F) in
/-- `D_r = ∑_{i < r} T ∘ Sd^i`, a chain homotopy between the identity and `Sd^r`. -/
def affD (m r : ℕ) : AffChain F m →ₗ[ℝ] AffChain F (m + 1) :=
  ∑ i ∈ Finset.range r, affHt F m ∘ₗ affSdIter F m i

theorem affD_apply (m r : ℕ) (c : AffChain F m) :
    affD F m r c = ∑ i ∈ Finset.range r, affHt F m (affSdIter F m i c) := by
  rw [affD, LinearMap.sum_apply]
  rfl

theorem affD_zero_right (m : ℕ) (c : AffChain F m) : affD F m 0 c = 0 := by
  rw [affD_apply, Finset.sum_range_zero]

/-- The chain homotopy identity `∂ D_r + D_r ∂ = 1 - Sd^r`. -/
theorem affBoundary_affD (m r : ℕ) (c : AffChain F (m + 1)) :
    affBoundary F (m + 1) (affD F (m + 1) r c) + affD F m r (affBoundary F m c) =
      c - affSdIter F (m + 1) r c := by
  rw [affD_apply, affD_apply, map_sum, ← Finset.sum_add_distrib]
  have h : ∀ i ∈ Finset.range r,
      affBoundary F (m + 1) (affHt F (m + 1) (affSdIter F (m + 1) i c)) +
        affHt F m (affSdIter F m i (affBoundary F m c)) =
      affSdIter F (m + 1) i c - affSdIter F (m + 1) (i + 1) c := fun i _ => by
    rw [affBoundary_affHt, affBoundary_affSdIter, affSd_affSdIter]
    abel
  rw [Finset.sum_congr rfl h, Finset.sum_range_sub' (fun i => affSdIter F (m + 1) i c)]
  rfl

theorem affD_sub (m : ℕ) {r' r : ℕ} (h : r' ≤ r) (c : AffChain F m) :
    affD F m r c - affD F m r' c =
      ∑ i ∈ Finset.Ico r' r, affHt F m (affSdIter F m i c) := by
  rw [affD_apply, affD_apply, Finset.sum_Ico_eq_sub _ h]

variable {G : Type*} [AddCommGroup G] [Module ℝ G]

theorem affMap_affD (L : F → G)
    (hL : ∀ (n : ℕ) (v : Fin (n + 1) → F), L (affBary v) = affBary (L ∘ v)) (m r : ℕ)
    (c : AffChain F m) : affMap L (m + 1) (affD F m r c) = affD G m r (affMap L m c) := by
  rw [affD_apply, affD_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [affMap_affHt L hL, affMap_affSdIter L hL]

end ChainHomotopy
/-! ### Carriers of the standard chains -/

/-- Two linear maps agree on chains supported on `s` once they agree on its vertex lists. -/
theorem affChain_eq_of_supported {F : Type*} {m : ℕ} {N : Type*} [AddCommGroup N] [Module ℝ N]
    {φ ψ : AffChain F m →ₗ[ℝ] N} {s : Set (Fin (m + 1) → F)}
    (h : ∀ w ∈ s, φ (Finsupp.single w 1) = ψ (Finsupp.single w 1)) {c : AffChain F m}
    (hc : c ∈ Finsupp.supported ℝ ℝ s) : φ c = ψ c := by
  have h' := map_mem_of_mem_supported (φ - ψ) (T := ⊥) (fun w hw => by
    rw [LinearMap.sub_apply, h w hw, sub_self]
    exact Submodule.zero_mem _) hc
  rw [Submodule.mem_bot, LinearMap.sub_apply, sub_eq_zero] at h'
  exact h'

theorem affBoundary_mem_carrier {F : Type*} {m : ℕ} {A : Set F} {c : AffChain F (m + 1)}
    (hc : c ∈ Finsupp.supported ℝ ℝ (carrierSet (m + 1) A)) :
    affBoundary F m c ∈ Finsupp.supported ℝ ℝ (carrierSet m A) := by
  refine map_mem_of_mem_supported (affBoundary F m) (fun w hw => ?_) hc
  rw [affBoundary_single]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  exact Finsupp.single_mem_supported ℝ _ fun j => hw _

theorem affMap_mem_carrier {F G : Type*} (L : F → G) {m : ℕ} {A : Set F} {B : Set G}
    (hL : Set.MapsTo L A B) {c : AffChain F m}
    (hc : c ∈ Finsupp.supported ℝ ℝ (carrierSet m A)) :
    affMap L m c ∈ Finsupp.supported ℝ ℝ (carrierSet m B) := by
  refine map_mem_of_mem_supported (affMap L m) (fun w hw => ?_) hc
  rw [affMap_single]
  exact Finsupp.single_mem_supported ℝ _ fun j => hL (hw j)

section CarrierChains

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem affSd_mem_carrier {m : ℕ} {A : Set F} (hA : Convex ℝ A) {c : AffChain F m}
    (hc : c ∈ Finsupp.supported ℝ ℝ (carrierSet m A)) :
    affSd F m c ∈ Finsupp.supported ℝ ℝ (carrierSet m A) := by
  refine map_mem_of_mem_supported (affSd F m) (fun w hw => ?_) hc
  have hsub : carrierSet m (convexHull ℝ (Set.range w)) ⊆ carrierSet m A :=
    fun u hu j => convexHull_min (Set.range_subset_iff.2 hw) hA (hu j)
  exact Finsupp.supported_mono hsub (affSd_single_mem_carrier m w)

theorem affSdIter_mem_carrier {m : ℕ} {A : Set F} (hA : Convex ℝ A) (r : ℕ) :
    ∀ {c : AffChain F m}, c ∈ Finsupp.supported ℝ ℝ (carrierSet m A) →
      affSdIter F m r c ∈ Finsupp.supported ℝ ℝ (carrierSet m A) := by
  induction r with
  | zero => exact fun hc => hc
  | succ r ih => exact fun hc => ih (affSd_mem_carrier hA hc)

theorem affHt_mem_carrier {m : ℕ} {A : Set F} (hA : Convex ℝ A) {c : AffChain F m}
    (hc : c ∈ Finsupp.supported ℝ ℝ (carrierSet m A)) :
    affHt F m c ∈ Finsupp.supported ℝ ℝ (carrierSet (m + 1) A) := by
  refine map_mem_of_mem_supported (affHt F m) (fun w hw => ?_) hc
  have hsub : carrierSet (m + 1) (convexHull ℝ (Set.range w)) ⊆ carrierSet (m + 1) A :=
    fun u hu j => convexHull_min (Set.range_subset_iff.2 hw) hA (hu j)
  exact Finsupp.supported_mono hsub (affHt_single_mem_carrier m w)

theorem affD_mem_carrier {m : ℕ} {A : Set F} (hA : Convex ℝ A) (r : ℕ) {c : AffChain F m}
    (hc : c ∈ Finsupp.supported ℝ ℝ (carrierSet m A)) :
    affD F m r c ∈ Finsupp.supported ℝ ℝ (carrierSet (m + 1) A) := by
  rw [affD_apply]
  exact Submodule.sum_mem _ fun i _ => affHt_mem_carrier hA (affSdIter_mem_carrier hA i hc)

end CarrierChains

theorem stdVert_single_mem_carrier (k : ℕ) :
    Finsupp.single (stdVert k) (1 : ℝ) ∈
      Finsupp.supported ℝ ℝ (carrierSet k (stdSimplexAff k)) :=
  Finsupp.single_mem_supported ℝ _ (stdVert_mem_stdSimplexAff k)

theorem affSd_stdVert_mem (k : ℕ) :
    affSd _ k (Finsupp.single (stdVert k) (1 : ℝ)) ∈
      Finsupp.supported ℝ ℝ (carrierSet k (stdSimplexAff k)) :=
  affSd_mem_carrier (stdSimplexAff_convex k) (stdVert_single_mem_carrier k)

theorem affHt_stdVert_mem (k : ℕ) :
    affHt _ k (Finsupp.single (stdVert k) (1 : ℝ)) ∈
      Finsupp.supported ℝ ℝ (carrierSet (k + 1) (stdSimplexAff k)) :=
  affHt_mem_carrier (stdSimplexAff_convex k) (stdVert_single_mem_carrier k)

theorem affD_stdVert_mem (k r : ℕ) :
    affD _ k r (Finsupp.single (stdVert k) (1 : ℝ)) ∈
      Finsupp.supported ℝ ℝ (carrierSet (k + 1) (stdSimplexAff k)) :=
  affD_mem_carrier (stdSimplexAff_convex k) r (stdVert_single_mem_carrier k)

theorem affVert_comp_stdVert {k m : ℕ} (w : Fin (m + 1) → Fin k → ℝ) :
    affVert w ∘ stdVert m = w := by
  funext i
  exact affVert_stdVert_apply w i

/-- The boundary of the standard vertex list, pushed into the faces. -/
theorem affMap_faceMap_stdVert {k : ℕ} (i : Fin (k + 2)) :
    affMap (faceMap i) k (Finsupp.single (stdVert k) 1) =
      Finsupp.single (stdVert (k + 1) ∘ i.succAbove) 1 := by
  rw [affMap_single, faceMap_comp_stdVert]

end IndexTheory.DeRham

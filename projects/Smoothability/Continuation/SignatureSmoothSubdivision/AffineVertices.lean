import Continuation.SignatureSmoothSubdivision.AffineSubdivision
import Continuation.SignatureSmoothContractible.Barycentric

/-! Affine vertex maps on the original closed simplex, their faces and their images. -/

noncomputable section
open scoped Manifold ContDiff
namespace IndexTheory.DeRham

/-- Barycentric coordinates are affine. -/
theorem baryCoord_affComb {m n : ℕ} (t : Fin (n + 1) → ℝ) (ht : ∑ j, t j = 1)
    (v : Fin (n + 1) → Fin m → ℝ) :
    baryCoord (∑ j, t j • v j) = ∑ j, t j • baryCoord (v j) := by
  funext i
  refine Fin.cases ?_ (fun l => ?_) i
  · simp only [baryCoord, Fin.cons_zero, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, ht, Finset.mul_sum]
    rw [Finset.sum_comm]
  · simp only [baryCoord, Fin.cons_succ, Finset.sum_apply, Pi.smul_apply]

section AffVert

variable {F : Type*} [AddCommGroup F] [Module ℝ F]

/-- The affine map `ℝ^m → F` sending the vertices `0, e₀, …, e_{m-1}` of the model simplex to
the vertex list `w`. -/
def affVert {m : ℕ} (w : Fin (m + 1) → F) (x : Fin m → ℝ) : F :=
  ∑ i, baryCoord x i • w i

theorem affVert_affComb {m n : ℕ} (w : Fin (m + 1) → F) (t : Fin (n + 1) → ℝ)
    (ht : ∑ j, t j = 1) (v : Fin (n + 1) → Fin m → ℝ) :
    affVert w (∑ j, t j • v j) = ∑ j, t j • affVert w (v j) := by
  unfold affVert
  rw [baryCoord_affComb t ht]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul, Finset.smul_sum,
    mul_smul]
  rw [Finset.sum_comm]

theorem affVert_affBary {m n : ℕ} (w : Fin (m + 1) → F) (v : Fin (n + 1) → Fin m → ℝ) :
    affVert w (affBary v) = affBary (affVert w ∘ v) := by
  unfold affBary
  rw [affVert_affComb w _ _ v]
  · rfl
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp

theorem affVert_affVert {k m : ℕ} (u : Fin (k + 1) → F) (w : Fin (m + 1) → Fin k → ℝ)
    (x : Fin m → ℝ) : affVert u (affVert w x) = affVert (affVert u ∘ w) x := by
  change affVert u (∑ i, baryCoord x i • w i) = _
  rw [affVert_affComb u _ (sum_baryCoord x)]
  rfl

theorem affVert_faceMap {m : ℕ} (w : Fin (m + 2) → F) (i : Fin (m + 2)) (y : Fin m → ℝ) :
    affVert w (faceMap i y) = affVert (w ∘ i.succAbove) y := by
  unfold affVert
  rw [baryCoord_faceMap, Fin.sum_univ_succAbove _ i, Fin.insertNth_apply_same, zero_smul,
    zero_add]
  simp only [Fin.insertNth_apply_succAbove, Function.comp_apply]

end AffVert

/-- The standard vertex list `0, e₀, …, e_{k-1}` of the model simplex in `ℝ^k`. -/
def stdVert (k : ℕ) : Fin (k + 1) → Fin k → ℝ :=
  Fin.cons 0 fun j => Pi.single j 1

theorem affVert_stdVert {k : ℕ} (x : Fin k → ℝ) : affVert (stdVert k) x = x := by
  unfold affVert
  rw [Fin.sum_univ_succ]
  funext l
  simp [stdVert, baryCoord, Finset.sum_apply, Pi.single_apply]

theorem faceMap_eq_affVert {k : ℕ} (i : Fin (k + 2)) :
    (faceMap i : (Fin k → ℝ) → Fin (k + 1) → ℝ) = affVert (stdVert (k + 1) ∘ i.succAbove) := by
  funext y
  rw [← affVert_faceMap, affVert_stdVert]

theorem faceMap_affBary {k n : ℕ} (i : Fin (k + 2)) (v : Fin (n + 1) → Fin k → ℝ) :
    faceMap i (affBary v) = affBary (faceMap i ∘ v) := by
  rw [faceMap_eq_affVert, affVert_affBary]

theorem baryCoord_stdVert {k : ℕ} (i : Fin (k + 1)) :
    baryCoord (stdVert k i) = Pi.single i 1 := by
  funext l
  refine Fin.cases ?_ (fun j => ?_) i <;> refine Fin.cases ?_ (fun l' => ?_) l <;>
    simp [baryCoord, stdVert, Pi.single_apply]

theorem affVert_stdVert_apply {k : ℕ} {F : Type*} [AddCommGroup F] [Module ℝ F]
    (w : Fin (k + 1) → F) (i : Fin (k + 1)) : affVert w (stdVert k i) = w i := by
  unfold affVert
  rw [baryCoord_stdVert]
  simp [Pi.single_apply]

theorem faceMap_comp_stdVert {k : ℕ} (i : Fin (k + 2)) :
    faceMap i ∘ stdVert k = stdVert (k + 1) ∘ i.succAbove := by
  funext m
  rw [Function.comp_apply, faceMap_eq_affVert, affVert_stdVert_apply]

theorem baryCoord_contDiff {k : ℕ} {n : WithTop ℕ∞} :
    ContDiff ℝ n (baryCoord : (Fin k → ℝ) → Fin (k + 1) → ℝ) := by
  refine contDiff_pi.2 fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [baryCoord, Fin.cons_zero]
    exact contDiff_const.sub (ContDiff.sum fun m _ => contDiff_apply ℝ (fun _ => ℝ) m)
  · simp only [baryCoord, Fin.cons_succ]
    exact contDiff_apply ℝ (fun _ => ℝ) j

theorem contDiff_affVert {k m : ℕ} {n : WithTop ℕ∞} (w : Fin (m + 1) → Fin k → ℝ) :
    ContDiff ℝ n (affVert w) :=
  ContDiff.sum fun i _ => ((contDiff_pi.1 baryCoord_contDiff) i).smul contDiff_const

theorem stdVert_mem_stdSimplexAff (k : ℕ) (j : Fin (k + 1)) : stdVert k j ∈ stdSimplexAff k := by
  refine Fin.cases ?_ (fun l => ?_) j
  · rw [stdVert, Fin.cons_zero]
    exact zero_mem_stdSimplexAff k
  · rw [stdVert, Fin.cons_succ]
    refine ⟨fun i => ?_, ?_⟩
    · rw [Pi.single_apply]
      split_ifs <;> norm_num
    · simp

theorem stdSimplexAff_convex (k : ℕ) : Convex ℝ (stdSimplexAff k) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    nlinarith [hx.2, hy.2]

theorem baryCoord_nonneg {m : ℕ} {y : Fin m → ℝ} (hy : y ∈ stdSimplexAff m) (i : Fin (m + 1)) :
    0 ≤ baryCoord y i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [baryCoord, Fin.cons_zero, sub_nonneg]
    exact hy.2
  · rw [baryCoord, Fin.cons_succ]
    exact hy.1 j

theorem affVert_mem_convexHull {F : Type*} [AddCommGroup F] [Module ℝ F] {m : ℕ}
    (w : Fin (m + 1) → F) {y : Fin m → ℝ} (hy : y ∈ stdSimplexAff m) :
    affVert w y ∈ convexHull ℝ (Set.range w) :=
  (convex_convexHull ℝ _).sum_mem (fun i _ => baryCoord_nonneg hy i) (by
      rw [sum_baryCoord]) (fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩)

theorem mapsTo_affVert {k m : ℕ} {w : Fin (m + 1) → Fin k → ℝ}
    (hw : ∀ j, w j ∈ stdSimplexAff k) :
    Set.MapsTo (affVert w) (stdSimplexAff m) (stdSimplexAff k) := fun _ hy =>
  convexHull_min (Set.range_subset_iff.2 hw) (stdSimplexAff_convex k) (affVert_mem_convexHull w hy)

end IndexTheory.DeRham

import IndexTheory.Geometry.CollarProductStar

/-!
# The product-collar star in odd degrees

On `Y × ℝ` with `h + dt²` and the time-first orientation, the four-dimensional star on one- and
three-forms exchanges slices and normal parts through the three-dimensional star:
`(⋆₄w)|_s = ⋆₃((ι_{∂t} w)|_s)` and `(ι_{∂t} ⋆₄w)|_s = -⋆₃(w|_s)`.
-/
noncomputable section
open Bundle Manifold DifferentialGeometry

namespace IndexTheory

section ProductStarOdd
open Set
open scoped Manifold ContDiff Topology

namespace Collar

section Alt
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]

private theorem s5_swap01 (f : V [⋀^Fin 3]→L[ℝ] ℝ) (a b c : V) : f ![a, b, c] = -f ![b, a, c] := by
  have h := f.toAlternatingMap.map_swap ![a, b, c] (show (0 : Fin 3) ≠ 1 by decide)
  have hv : ![a, b, c] ∘ Equiv.swap (0 : Fin 3) 1 = ![b, a, c] := by
    funext i
    fin_cases i <;> rfl
  simp only [hv, ContinuousAlternatingMap.coe_toAlternatingMap] at h
  rw [h, neg_neg]

private theorem s5_cycle (f : V [⋀^Fin 3]→L[ℝ] ℝ) (a b c : V) : f ![a, b, c] = f ![b, c, a] := by
  have h1 := f.toAlternatingMap.map_swap ![a, b, c] (show (0 : Fin 3) ≠ 1 by decide)
  have h2 := f.toAlternatingMap.map_swap ![b, a, c] (show (1 : Fin 3) ≠ 2 by decide)
  have hv1 : ![a, b, c] ∘ Equiv.swap (0 : Fin 3) 1 = ![b, a, c] := by
    funext i
    fin_cases i <;> rfl
  have hv2 : ![b, a, c] ∘ Equiv.swap (1 : Fin 3) 2 = ![b, c, a] := by
    funext i
    fin_cases i <;> rfl
  simp only [hv1, hv2, ContinuousAlternatingMap.coe_toAlternatingMap] at h1 h2
  rw [h2, h1, neg_neg]

end Alt

private theorem s5_cons3 {V : Type*} (a b c d : V) : (Fin.cons a ![b, c, d] : Fin 4 → V) = ![a, b, c, d] :=
  rfl

private theorem s5_cons2 {V : Type*} (a b c : V) : (Fin.cons a ![b, c] : Fin 3 → V) = ![a, b, c] :=
  rfl

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

section TimeFirst
variable (α : DifferentialForm (𝓡 3) Y 3) (y : Y) (s : ℝ)

private theorem s5_r01 (p : Y × ℝ) (a b c : TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) p) :
    timeFirstForm α p ![a, a, b, c] = 0 :=
  (timeFirstForm α p).map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
private theorem s5_r02 (p : Y × ℝ) (a b c : TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) p) :
    timeFirstForm α p ![a, b, a, c] = 0 :=
  (timeFirstForm α p).map_eq_zero_of_eq _ (i := 0) (j := 2) rfl (by decide)
private theorem s5_r03 (p : Y × ℝ) (a b c : TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) p) :
    timeFirstForm α p ![a, b, c, a] = 0 :=
  (timeFirstForm α p).map_eq_zero_of_eq _ (i := 0) (j := 3) rfl (by decide)
private theorem s5_r12 (p : Y × ℝ) (a b c : TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) p) :
    timeFirstForm α p ![b, a, a, c] = 0 :=
  (timeFirstForm α p).map_eq_zero_of_eq _ (i := 1) (j := 2) rfl (by decide)
private theorem s5_r13 (p : Y × ℝ) (a b c : TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) p) :
    timeFirstForm α p ![b, a, c, a] = 0 :=
  (timeFirstForm α p).map_eq_zero_of_eq _ (i := 1) (j := 3) rfl (by decide)
private theorem s5_r23 (p : Y × ℝ) (a b c : TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) p) :
    timeFirstForm α p ![b, c, a, a] = 0 :=
  (timeFirstForm α p).map_eq_zero_of_eq _ (i := 2) (j := 3) rfl (by decide)

private theorem s5_t0 (v a c : TangentSpace (𝓡 3) y) :
    timeFirstForm α ((y, s) : Y × ℝ) ![timeVec y s, spaceVec s v, spaceVec s a, spaceVec s c] =
      α y ![v, a, c] := by
  rw [timeFirstForm_apply]
  simp [timeVec, spaceVec]

private theorem s5_t1 (v a c : TangentSpace (𝓡 3) y) :
    timeFirstForm α ((y, s) : Y × ℝ) ![spaceVec s v, timeVec y s, spaceVec s a, spaceVec s c] =
      -α y ![v, a, c] := by
  rw [timeFirstForm_apply]
  simp [timeVec, spaceVec]

private theorem s5_t2 (v a c : TangentSpace (𝓡 3) y) :
    timeFirstForm α ((y, s) : Y × ℝ) ![spaceVec s v, spaceVec s a, timeVec y s, spaceVec s c] =
      α y ![v, a, c] := by
  rw [timeFirstForm_apply]
  simp [timeVec, spaceVec]

private theorem s5_t3 (v a c : TangentSpace (𝓡 3) y) :
    timeFirstForm α ((y, s) : Y × ℝ) ![spaceVec s v, spaceVec s a, spaceVec s c, timeVec y s] =
      -α y ![v, a, c] := by
  rw [timeFirstForm_apply]
  simp [timeVec, spaceVec]

private theorem s5_sp (v₁ v₂ a c : TangentSpace (𝓡 3) y) :
    timeFirstForm α ((y, s) : Y × ℝ) ![spaceVec s v₁, spaceVec s v₂, spaceVec s a, spaceVec s c] =
      0 := by
  rw [timeFirstForm_apply]
  simp [spaceVec]

end TimeFirst

section Eval
variable (y : Y) (s : ℝ)

/-- The slice of a one-form, evaluated on a vector. -/
theorem slice_apply_single (w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1)
    (u : TangentSpace (𝓡 3) y) :
    slice s w y ![u] = w ((y, s) : Y × ℝ) ![spaceVec s u] := by
  rw [slice_apply_apply]
  congr 1
  funext k
  fin_cases k
  rfl

/-- The slice of a three-form, evaluated on a triple. -/
theorem slice_apply_triple (w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3)
    (u₁ u₂ u₃ : TangentSpace (𝓡 3) y) :
    slice s w y ![u₁, u₂, u₃] = w ((y, s) : Y × ℝ) ![spaceVec s u₁, spaceVec s u₂, spaceVec s u₃] := by
  rw [slice_apply_apply]
  congr 1
  funext k
  fin_cases k <;> rfl

/-- The slice of the normal part of a one-form. -/
theorem slice_normal_apply_empty (w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1) :
    slice s (normal w) y ![] = w ((y, s) : Y × ℝ) ![timeVec y s] := by
  rw [slice_apply_apply, normal_apply]
  erw [ContinuousAlternatingMap.curryLeft_apply_apply]
  congr 1
  funext k
  fin_cases k
  rfl

/-- The slice of the normal part of a three-form, evaluated on a pair. -/
theorem slice_normal_apply_pair (w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3)
    (u₁ u₂ : TangentSpace (𝓡 3) y) :
    slice s (normal w) y ![u₁, u₂] = w ((y, s) : Y × ℝ) ![timeVec y s, spaceVec s u₁, spaceVec s u₂] := by
  rw [slice_apply_apply, normal_apply]
  erw [ContinuousAlternatingMap.curryLeft_apply_apply]
  congr 1
  funext k
  refine Fin.cases ?_ (fun k => ?_) k
  · rfl
  · fin_cases k <;> rfl

private theorem s5_w3_10 (w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3)
    (a c : TangentSpace (𝓡 3) y) :
    w ((y, s) : Y × ℝ) ![spaceVec s a, timeVec y s, spaceVec s c] =
      -w ((y, s) : Y × ℝ) ![timeVec y s, spaceVec s a, spaceVec s c] :=
  s5_swap01 _ _ _ _

private theorem s5_w3_20 (w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3)
    (a c : TangentSpace (𝓡 3) y) :
    w ((y, s) : Y × ℝ) ![spaceVec s a, spaceVec s c, timeVec y s] =
      w ((y, s) : Y × ℝ) ![timeVec y s, spaceVec s a, spaceVec s c] :=
  (s5_cycle _ _ _ _).trans (s5_cycle _ _ _ _)

end Eval

variable [T2Space Y]

theorem hodgeStarOneForm_product_space (h : SmoothRiemannianMetric (𝓡 3) Y)
    (o : ManifoldOrientation (𝓡 3) Y 3) (w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1)
    (y : Y) (s : ℝ) (v₁ v₂ v₃ : TangentSpace (𝓡 3) y) :
    metricHodgeStarOneForm (productMetric h) (timeFirstOrientation h o) w ((y, s) : Y × ℝ)
        ![spaceVec s v₁, spaceVec s v₂, spaceVec s v₃] =
      metricHodgeStar3Zero h o (slice s (normal w)) y ![v₁, v₂, v₃] := by
  obtain ⟨b, hb, hbo⟩ := exists_pos_metricOrthonormalBasis h o y (by decide)
  rw [metricHodgeStarOneForm_apply_orthonormal _ _ w _ (productFrame b s)
      (productFrame_orthonormal h b hb s), metricHodgeStar3Zero_apply_apply,
    slice_normal_apply_empty]
  simp only [Fin.sum_univ_succ (n := 3), productFrame_zero', productFrame_succ', s5_cons3,
    metricVolumeFormAt_productMetric, s5_t0, s5_sp, zero_mul, Finset.sum_const_zero, add_zero,
    metricVolumeForm_apply]

theorem hodgeStarOneForm_product_time (h : SmoothRiemannianMetric (𝓡 3) Y)
    (o : ManifoldOrientation (𝓡 3) Y 3) (w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1)
    (y : Y) (s : ℝ) (v₁ v₂ : TangentSpace (𝓡 3) y) :
    metricHodgeStarOneForm (productMetric h) (timeFirstOrientation h o) w ((y, s) : Y × ℝ)
        ![timeVec y s, spaceVec s v₁, spaceVec s v₂] =
      -metricHodgeStar3One h o (slice s w) y ![v₁, v₂] := by
  obtain ⟨b, hb, hbo⟩ := exists_pos_metricOrthonormalBasis h o y (by decide)
  rw [metricHodgeStarOneForm_apply_orthonormal _ _ w _ (productFrame b s)
      (productFrame_orthonormal h b hb s),
    metricHodgeStar3One_apply_orthonormal h o (slice s w) y b hb]
  simp only [Fin.sum_univ_succ (n := 3), productFrame_zero', productFrame_succ', s5_cons3, s5_cons2,
    metricVolumeFormAt_productMetric, s5_r01, s5_t1, zero_mul, zero_add, metricVolumeForm_apply,
    slice_apply_single, neg_mul, Finset.sum_neg_distrib]

theorem hodgeStarThreeForm_product_space (h : SmoothRiemannianMetric (𝓡 3) Y)
    (o : ManifoldOrientation (𝓡 3) Y 3) (w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3)
    (y : Y) (s : ℝ) (u : TangentSpace (𝓡 3) y) :
    metricHodgeStarThreeForm (productMetric h) (timeFirstOrientation h o) w ((y, s) : Y × ℝ)
        ![spaceVec s u] =
      metricHodgeStar3Two h o (slice s (normal w)) y ![u] := by
  obtain ⟨b, hb, hbo⟩ := exists_pos_metricOrthonormalBasis h o y (by decide)
  rw [metricHodgeStarThreeForm_apply_orthonormal _ _ w _ (productFrame b s)
      (productFrame_orthonormal h b hb s), metricHodgeStar3Two_apply,
    metricHodgeStarAt_two_apply_orthonormal h o y _ b hb]
  simp only [Fin.sum_univ_succ (n := 3), productFrame_zero', productFrame_succ', Matrix.cons_val,
    metricVolumeFormAt_productMetric, s5_r01, s5_r02, s5_r12, s5_t0, s5_t1, s5_t2, s5_sp,
    zero_mul, zero_add, add_zero, Finset.sum_const_zero, metricVolumeForm_apply,
    slice_normal_apply_pair, s5_w3_10, s5_w3_20, neg_mul_neg]
  ring_nf
  rw [← Finset.sum_mul]
  ring

theorem hodgeStarThreeForm_product_time (h : SmoothRiemannianMetric (𝓡 3) Y)
    (o : ManifoldOrientation (𝓡 3) Y 3) (w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3)
    (y : Y) (s : ℝ) :
    metricHodgeStarThreeForm (productMetric h) (timeFirstOrientation h o) w ((y, s) : Y × ℝ)
        ![timeVec y s] =
      -metricHodgeStar3Three h o (slice s w) y ![] := by
  obtain ⟨b, hb, hbo⟩ := exists_pos_metricOrthonormalBasis h o y (by decide)
  rw [metricHodgeStarThreeForm_apply_orthonormal _ _ w _ (productFrame b s)
      (productFrame_orthonormal h b hb s), metricHodgeStar3Three_apply,
    metricHodgeStarAt_three_apply_orthonormal h o y _ b hb]
  simp only [Fin.sum_univ_succ (n := 3), productFrame_zero', productFrame_succ', Matrix.cons_val,
    metricVolumeFormAt_productMetric, s5_r03, s5_r13, s5_r23, s5_t3,
    zero_mul, zero_add, Finset.sum_const_zero, metricVolumeForm_apply,
    slice_apply_triple, neg_mul, Finset.sum_neg_distrib]
  ring

/-- `(⋆₄ w)|_s = ⋆₃ ((ι_{∂t} w)|_s)` for one-forms. -/
theorem slice_hodgeStarOneForm_product (h : SmoothRiemannianMetric (𝓡 3) Y)
    (o : ManifoldOrientation (𝓡 3) Y 3) (w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1)
    (s : ℝ) :
    slice s (metricHodgeStarOneForm (productMetric h) (timeFirstOrientation h o) w) =
      metricHodgeStar3Zero h o (slice s (normal w)) := by
  apply ContMDiffSection.ext
  intro y
  refine ContinuousAlternatingMap.ext fun u => ?_
  have hu : u = ![u 0, u 1, u 2] := by
    funext k
    fin_cases k <;> rfl
  rw [hu, slice_apply_triple, hodgeStarOneForm_product_space]

/-- `(ι_{∂t} ⋆₄ w)|_s = -⋆₃ (w|_s)` for one-forms. -/
theorem slice_normal_hodgeStarOneForm_product (h : SmoothRiemannianMetric (𝓡 3) Y)
    (o : ManifoldOrientation (𝓡 3) Y 3) (w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1)
    (s : ℝ) :
    slice s (normal (metricHodgeStarOneForm (productMetric h) (timeFirstOrientation h o) w)) =
      -metricHodgeStar3One h o (slice s w) := by
  apply ContMDiffSection.ext
  intro y
  refine ContinuousAlternatingMap.ext fun u => ?_
  have hu : u = ![u 0, u 1] := by
    funext k
    fin_cases k <;> rfl
  rw [hu, slice_normal_apply_pair, hodgeStarOneForm_product_time]
  simp [DifferentialForm.neg_apply]

/-- `(⋆₄ w)|_s = ⋆₃ ((ι_{∂t} w)|_s)` for three-forms. -/
theorem slice_hodgeStarThreeForm_product (h : SmoothRiemannianMetric (𝓡 3) Y)
    (o : ManifoldOrientation (𝓡 3) Y 3) (w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3)
    (s : ℝ) :
    slice s (metricHodgeStarThreeForm (productMetric h) (timeFirstOrientation h o) w) =
      metricHodgeStar3Two h o (slice s (normal w)) := by
  apply ContMDiffSection.ext
  intro y
  refine ContinuousAlternatingMap.ext fun u => ?_
  have hu : u = ![u 0] := by
    funext k
    fin_cases k
    rfl
  rw [hu, slice_apply_single, hodgeStarThreeForm_product_space]

/-- `(ι_{∂t} ⋆₄ w)|_s = -⋆₃ (w|_s)` for three-forms. -/
theorem slice_normal_hodgeStarThreeForm_product (h : SmoothRiemannianMetric (𝓡 3) Y)
    (o : ManifoldOrientation (𝓡 3) Y 3) (w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3)
    (s : ℝ) :
    slice s (normal (metricHodgeStarThreeForm (productMetric h) (timeFirstOrientation h o) w)) =
      -metricHodgeStar3Three h o (slice s w) := by
  apply ContMDiffSection.ext
  intro y
  refine ContinuousAlternatingMap.ext fun u => ?_
  have hu : u = ![] := by
    funext k
    exact Fin.elim0 k
  rw [hu, slice_normal_apply_empty, hodgeStarThreeForm_product_time]
  simp [DifferentialForm.neg_apply]

end Collar

end ProductStarOdd

end IndexTheory

import IndexTheory.Geometry.OddSignatureOperator3
import IndexTheory.Geometry.CollarProductMetric
import IndexTheory.Geometry.CollarCartan

/-!
# The Hodge star of a product collar and the collar equation

On `Y × ℝ` with the metric `h + dt²` and the time-first orientation: the product frame is
orthonormal, the volume form is `dt ∧ vol_Y`, and the four-dimensional star on two-forms exchanges
slices and normal parts through the three-dimensional star. A closed self-dual (anti-self-dual)
two-form satisfies `∂_t α_t = ±B α_t` for its slices. The odd signature operator `B_odd` is
conjugate to `B_ev` by the star identification `Ω⁰ × Ω² ≃ Ω¹ × Ω³`.
-/
noncomputable section
open Bundle Manifold DifferentialGeometry

namespace IndexTheory

section ProductVolume
open Set
open scoped Manifold ContDiff Topology

namespace Collar
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y]

/-- The identification `T_y Y × ℝ = T_{(y,s)}(Y × ℝ)` as a linear equivalence. -/
def prodTangentEquiv (y : Y) (s : ℝ) :
    (TangentSpace (𝓡 3) y × ℝ) ≃ₗ[ℝ] TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) ((y, s) : Y × ℝ) where
  toFun v := v
  invFun v := v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The product frame `(∂_t, b₁, b₂, b₃)` at `(y, s)` built from a frame `b` of `T_y Y`. -/
def productFrame {y : Y} (b : Module.Basis (Fin 3) ℝ (TangentSpace (𝓡 3) y)) (s : ℝ) :
    Module.Basis (Fin 4) ℝ (TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) ((y, s) : Y × ℝ)) :=
  ((b.prod (Module.Basis.singleton (Fin 1) ℝ)).reindex
    ((Equiv.sumComm (Fin 3) (Fin 1)).trans finSumFinEquiv)).map (prodTangentEquiv y s)

omit [IsManifold (𝓡 3) ∞ Y] [T2Space Y] in
theorem productFrame_zero {y : Y} (b : Module.Basis (Fin 3) ℝ (TangentSpace (𝓡 3) y)) (s : ℝ) :
    productFrame b s 0 = ((0 : EuclideanSpace ℝ (Fin 3)), (1 : ℝ)) := by
  have he : ((Equiv.sumComm (Fin 3) (Fin 1)).trans finSumFinEquiv).symm 0 = Sum.inr 0 := by
    rw [Equiv.symm_apply_eq]
    rfl
  rw [productFrame, Module.Basis.map_apply, Module.Basis.reindex_apply, he]
  change (b.prod (Module.Basis.singleton (Fin 1) ℝ)) _ = _
  simp [Module.Basis.prod_apply]
  rfl

omit [IsManifold (𝓡 3) ∞ Y] [T2Space Y] in
theorem productFrame_succ {y : Y} (b : Module.Basis (Fin 3) ℝ (TangentSpace (𝓡 3) y)) (s : ℝ)
    (i : Fin 3) :
    productFrame b s i.succ = ((b i : EuclideanSpace ℝ (Fin 3)), (0 : ℝ)) := by
  have he : ((Equiv.sumComm (Fin 3) (Fin 1)).trans finSumFinEquiv).symm i.succ = Sum.inl i := by
    rw [Equiv.symm_apply_eq]
    simp only [Equiv.trans_apply, Equiv.sumComm_apply, Sum.swap_inl, finSumFinEquiv_apply_right]
    ext
    simp [Fin.val_succ, add_comm]
  rw [productFrame, Module.Basis.map_apply, Module.Basis.reindex_apply, he]
  change (b.prod (Module.Basis.singleton (Fin 1) ℝ)) _ = _
  simp [Module.Basis.prod_apply]

/-- The tangential vector `(u, 0)` at `(y, s)`. -/
def spaceVec {y : Y} (s : ℝ) (u : TangentSpace (𝓡 3) y) :
    TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) ((y, s) : Y × ℝ) :=
  ((u : EuclideanSpace ℝ (Fin 3)), (0 : ℝ))

/-- The unit time vector `∂_t = (0, 1)` at `(y, s)`. -/
def timeVec (y : Y) (s : ℝ) : TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) ((y, s) : Y × ℝ) :=
  ((0 : EuclideanSpace ℝ (Fin 3)), (1 : ℝ))

omit [IsManifold (𝓡 3) ∞ Y] [T2Space Y] in
theorem productFrame_zero' {y : Y} (b : Module.Basis (Fin 3) ℝ (TangentSpace (𝓡 3) y))
    (s : ℝ) : productFrame b s 0 = timeVec y s :=
  productFrame_zero b s

omit [IsManifold (𝓡 3) ∞ Y] [T2Space Y] in
theorem productFrame_succ' {y : Y} (b : Module.Basis (Fin 3) ℝ (TangentSpace (𝓡 3) y))
    (s : ℝ) (i : Fin 3) : productFrame b s i.succ = spaceVec s (b i) :=
  productFrame_succ b s i

omit [IsManifold (𝓡 3) ∞ Y] [T2Space Y] in
theorem productFrame_eq_cons {y : Y} (b : Module.Basis (Fin 3) ℝ (TangentSpace (𝓡 3) y))
    (s : ℝ) :
    (⇑(productFrame b s) : Fin 4 → TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) ((y, s) : Y × ℝ)) =
      Fin.cons (((0 : EuclideanSpace ℝ (Fin 3)), (1 : ℝ)) :
          TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) ((y, s) : Y × ℝ))
        (fun i => (((b i : EuclideanSpace ℝ (Fin 3)), (0 : ℝ)) :
          TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) ((y, s) : Y × ℝ))) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · exact productFrame_zero b s
  · exact productFrame_succ b s i

/-- The product frame of an orthonormal frame is orthonormal for the product metric. -/
theorem productFrame_orthonormal (h : SmoothRiemannianMetric (𝓡 3) Y) {y : Y}
    (b : Module.Basis (Fin 3) ℝ (TangentSpace (𝓡 3) y))
    (hb : ∀ i j, h.inner y (b i) (b j) = if i = j then 1 else 0) (s : ℝ) (i j : Fin 4) :
    (productMetric h).inner (y, s) (productFrame b s i) (productFrame b s j) =
      if i = j then 1 else 0 := by
  have z1 : ((productFrame b s 0).1 : EuclideanSpace ℝ (Fin 3)) = 0 := by
    rw [productFrame_zero]
  have z2 : (productFrame b s 0).2 = 1 := by rw [productFrame_zero]
  have s1 : ∀ i : Fin 3, ((productFrame b s i.succ).1 : EuclideanSpace ℝ (Fin 3)) = b i :=
    fun i => by rw [productFrame_succ]
  have s2 : ∀ i : Fin 3, (productFrame b s i.succ).2 = 0 := fun i => by rw [productFrame_succ]
  have hz1 : ∀ v : TangentSpace (𝓡 3) y, h.inner y 0 v = 0 := fun v => by
    rw [map_zero, zero_apply]
  have hz2 : ∀ v : TangentSpace (𝓡 3) y, h.inner y v 0 = 0 := fun v => map_zero _
  refine (productMetric_inner h _ _ _).trans ?_
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp only [z1, z2, s1, s2] <;> simp [hb, Fin.succ_ne_zero, eq_comm (a := (0 : Fin 4))] <;>
    first | exact hz1 _ | exact hz2 _

omit [T2Space Y] in
theorem timeFirstForm_productFrame (h : SmoothRiemannianMetric (𝓡 3) Y)
    (o : ManifoldOrientation (𝓡 3) Y 3) {y : Y}
    (b : Module.Basis (Fin 3) ℝ (TangentSpace (𝓡 3) y))
    (hb : ∀ i j, h.inner y (b i) (b j) = if i = j then 1 else 0)
    (hbo : b.orientation = o.orientation y) (s : ℝ) :
    timeFirstForm (metricVolumeForm h o) ((y, s) : Y × ℝ) (productFrame b s) = 1 := by
  rw [productFrame_eq_cons]
  refine (timeFirstForm_apply_time_cons (metricVolumeForm h o) ((y, s) : Y × ℝ) b).trans ?_
  rw [metricVolumeForm_apply]
  exact metricVolumeFormAt_apply_basis h o y b hb hbo

/-- **The product volume form.** For the product metric `h + dt²` and the time-first
orientation, the metric volume form of `Y × ℝ` is `dt ∧ vol_Y`. -/
theorem metricVolumeFormAt_productMetric (h : SmoothRiemannianMetric (𝓡 3) Y)
    (o : ManifoldOrientation (𝓡 3) Y 3) (p : Y × ℝ) :
    metricVolumeFormAt (productMetric h) (timeFirstOrientation h o) p =
      timeFirstForm (metricVolumeForm h o) p := by
  obtain ⟨y, s⟩ := p
  obtain ⟨b, hb, hbo⟩ := exists_pos_metricOrthonormalBasis h o y (by decide)
  have htf := timeFirstForm_productFrame h o b hb hbo s
  have hpos : (productFrame b s).orientation =
      (timeFirstOrientation h o).orientation ((y, s) : Y × ℝ) := by
    unfold timeFirstOrientation
    rw [DifferentialForm.basis_orientation_eq_iff, htf]
    exact one_pos
  have hv := metricVolumeFormAt_apply_basis (productMetric h) (timeFirstOrientation h o)
    ((y, s) : Y × ℝ) (productFrame b s) (productFrame_orthonormal h b hb s) hpos
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  have h1 := (metricVolumeFormAt (productMetric h) (timeFirstOrientation h o)
    ((y, s) : Y × ℝ)).toAlternatingMap.eq_smul_basis_det (productFrame b s)
  have h2 := (timeFirstForm (metricVolumeForm h o)
    ((y, s) : Y × ℝ)).toAlternatingMap.eq_smul_basis_det (productFrame b s)
  rw [h1, h2]
  congr 1
  exact hv.trans htf.symm

end Collar

end ProductVolume

section ProductStar
open Set
open scoped Manifold ContDiff Topology

namespace Collar

section Alt
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]

private theorem s2_swap (f : V [⋀^Fin 2]→L[ℝ] ℝ) (a b : V) : f ![a, b] = -f ![b, a] := by
  have h := f.toAlternatingMap.map_swap ![a, b] (show (0 : Fin 2) ≠ 1 by decide)
  have hv : ![a, b] ∘ Equiv.swap (0 : Fin 2) 1 = ![b, a] := by
    funext i
    fin_cases i <;> rfl
  simp only [hv, ContinuousAlternatingMap.coe_toAlternatingMap] at h
  rw [h, neg_neg]

private theorem s2_cycle (f : V [⋀^Fin 3]→L[ℝ] ℝ) (a b c : V) : f ![a, b, c] = f ![b, c, a] := by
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

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

private theorem s2_rep02 (α : DifferentialForm (𝓡 3) Y 3) (p : Y × ℝ)
    (a b c : TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) p) : timeFirstForm α p ![a, b, a, c] = 0 :=
  (timeFirstForm α p).map_eq_zero_of_eq _ (i := 0) (j := 2) rfl (by decide)

private theorem s2_rep03 (α : DifferentialForm (𝓡 3) Y 3) (p : Y × ℝ)
    (a b c : TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) p) : timeFirstForm α p ![a, b, c, a] = 0 :=
  (timeFirstForm α p).map_eq_zero_of_eq _ (i := 0) (j := 3) rfl (by decide)

private theorem s2_rep23 (α : DifferentialForm (𝓡 3) Y 3) (p : Y × ℝ)
    (a b c : TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) p) : timeFirstForm α p ![a, b, c, c] = 0 :=
  (timeFirstForm α p).map_eq_zero_of_eq _ (i := 2) (j := 3) rfl (by decide)

private theorem s2_vol_time01 (α : DifferentialForm (𝓡 3) Y 3) (y : Y) (s : ℝ)
    (v a c : TangentSpace (𝓡 3) y) :
    timeFirstForm α ((y, s) : Y × ℝ) ![timeVec y s, spaceVec s v, spaceVec s a, spaceVec s c] =
      α y ![v, a, c] := by
  rw [timeFirstForm_apply]
  simp [timeVec, spaceVec]

private theorem s2_vol_space (α : DifferentialForm (𝓡 3) Y 3) (y : Y) (s : ℝ)
    (v₁ v₂ a c : TangentSpace (𝓡 3) y) :
    timeFirstForm α ((y, s) : Y × ℝ) ![spaceVec s v₁, spaceVec s v₂, spaceVec s a, spaceVec s c] =
      0 := by
  rw [timeFirstForm_apply]
  simp [spaceVec]

private theorem s2_vol_time2 (α : DifferentialForm (𝓡 3) Y 3) (y : Y) (s : ℝ)
    (v₁ v₂ c : TangentSpace (𝓡 3) y) :
    timeFirstForm α ((y, s) : Y × ℝ) ![spaceVec s v₁, spaceVec s v₂, timeVec y s, spaceVec s c] =
      α y ![v₁, v₂, c] := by
  rw [timeFirstForm_apply]
  simp [timeVec, spaceVec]

private theorem s2_vol_time3 (α : DifferentialForm (𝓡 3) Y 3) (y : Y) (s : ℝ)
    (v₁ v₂ a : TangentSpace (𝓡 3) y) :
    timeFirstForm α ((y, s) : Y × ℝ) ![spaceVec s v₁, spaceVec s v₂, spaceVec s a, timeVec y s] =
      -α y ![v₁, v₂, a] := by
  rw [timeFirstForm_apply]
  simp [timeVec, spaceVec]

private theorem s2_w_swap (w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2) (y : Y) (s : ℝ)
    (a : TangentSpace (𝓡 3) y) :
    w ((y, s) : Y × ℝ) ![spaceVec s a, timeVec y s] = -w ((y, s) : Y × ℝ) ![timeVec y s, spaceVec s a] :=
  s2_swap _ _ _

/-- The slice of a two-form, evaluated on a pair. -/
theorem slice_apply_pair (w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2) (y : Y) (s : ℝ)
    (u₁ u₂ : TangentSpace (𝓡 3) y) :
    slice s w y ![u₁, u₂] = w ((y, s) : Y × ℝ) ![spaceVec s u₁, spaceVec s u₂] := by
  rw [slice_apply_apply]
  congr 1
  funext k
  fin_cases k <;> rfl

/-- The slice of the normal part of a two-form, evaluated on a vector. -/
theorem slice_normal_apply_single (w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2) (y : Y)
    (s : ℝ) (u : TangentSpace (𝓡 3) y) :
    slice s (normal w) y ![u] = w ((y, s) : Y × ℝ) ![timeVec y s, spaceVec s u] := by
  rw [slice_apply_apply, normal_apply]
  erw [ContinuousAlternatingMap.curryLeft_apply_apply]
  congr 1
  funext k
  refine Fin.cases ?_ (fun k => ?_) k
  · rfl
  · fin_cases k
    rfl

variable [T2Space Y]

/-- **The product star on (∂_t, tangential) pairs.** For the product metric `h + dt²` with the
time-first orientation, `(⋆₄ w)(∂_t, v) = (⋆₃ (w|_s))(v)`. -/
theorem hodgeStarTwoForm_product_time (h : SmoothRiemannianMetric (𝓡 3) Y)
    (o : ManifoldOrientation (𝓡 3) Y 3) (w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2)
    (y : Y) (s : ℝ) (v : TangentSpace (𝓡 3) y) :
    metricHodgeStarTwoForm (productMetric h) (timeFirstOrientation h o) w ((y, s) : Y × ℝ)
        ![timeVec y s, spaceVec s v] =
      metricHodgeStarAt (k := 2) (l := 1) rfl h o y (slice s w y) ![v] := by
  obtain ⟨b, hb, hbo⟩ := exists_pos_metricOrthonormalBasis h o y (by decide)
  rw [metricHodgeStarTwoForm_apply_orthonormal _ _ w _ (productFrame b s)
      (productFrame_orthonormal h b hb s),
    metricHodgeStarAt_two_apply_orthonormal h o y _ b hb]
  congr 1
  simp only [Fin.sum_univ_succ (n := 3), productFrame_zero', productFrame_succ', Matrix.cons_val,
    metricVolumeFormAt_productMetric, s2_rep02, s2_rep03, zero_mul, Finset.sum_const_zero, zero_add,
    s2_vol_time01, metricVolumeForm_apply, slice_apply_pair]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
  rw [s2_cycle (metricVolumeFormAt h o y)]

/-- **The product star on tangential pairs.** For the product metric `h + dt²` with the
time-first orientation, `(⋆₄ w)(v₁, v₂) = (⋆₃ ((ι_{∂t} w)|_s))(v₁, v₂)`. -/
theorem hodgeStarTwoForm_product_space (h : SmoothRiemannianMetric (𝓡 3) Y)
    (o : ManifoldOrientation (𝓡 3) Y 3) (w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2)
    (y : Y) (s : ℝ) (v₁ v₂ : TangentSpace (𝓡 3) y) :
    metricHodgeStarTwoForm (productMetric h) (timeFirstOrientation h o) w ((y, s) : Y × ℝ)
        ![spaceVec s v₁, spaceVec s v₂] =
      metricHodgeStarAt (k := 1) (l := 2) rfl h o y (slice s (normal w) y) ![v₁, v₂] := by
  obtain ⟨b, hb, hbo⟩ := exists_pos_metricOrthonormalBasis h o y (by decide)
  rw [metricHodgeStarTwoForm_apply_orthonormal _ _ w _ (productFrame b s)
      (productFrame_orthonormal h b hb s),
    metricHodgeStarAt_one_apply_orthonormal h o y _ b hb]
  have hc : ∀ i : Fin 3, metricVolumeFormAt h o y (Fin.cons (b i) ![v₁, v₂]) =
      metricVolumeFormAt h o y ![v₁, v₂, b i] := fun i => s2_cycle _ (b i) v₁ v₂
  simp only [Fin.sum_univ_succ (n := 3), productFrame_zero', productFrame_succ', Matrix.cons_val,
    metricVolumeFormAt_productMetric, s2_rep23, zero_mul, Finset.sum_const_zero, add_zero,
    s2_vol_space, s2_vol_time2, s2_vol_time3, metricVolumeForm_apply, s2_w_swap, neg_mul_neg, hc,
    slice_normal_apply_single]
  ring

/-- **Tangential part of the product star.** `(⋆₄ w)|_s = ⋆₃ ((ι_{∂t} w)|_s)`. -/
theorem slice_hodgeStarTwoForm_product (h : SmoothRiemannianMetric (𝓡 3) Y)
    (o : ManifoldOrientation (𝓡 3) Y 3) (w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2)
    (s : ℝ) :
    slice s (metricHodgeStarTwoForm (productMetric h) (timeFirstOrientation h o) w) =
      metricHodgeStar3One h o (slice s (normal w)) := by
  apply ContMDiffSection.ext
  intro y
  refine ContinuousAlternatingMap.ext fun u => ?_
  have hu : u = ![u 0, u 1] := by
    funext k
    fin_cases k <;> rfl
  rw [hu, slice_apply_pair, hodgeStarTwoForm_product_space, metricHodgeStar3One_apply]

/-- **Normal part of the product star.** `(ι_{∂t} ⋆₄ w)|_s = ⋆₃ (w|_s)`. -/
theorem slice_normal_hodgeStarTwoForm_product (h : SmoothRiemannianMetric (𝓡 3) Y)
    (o : ManifoldOrientation (𝓡 3) Y 3) (w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2)
    (s : ℝ) :
    slice s (normal (metricHodgeStarTwoForm (productMetric h) (timeFirstOrientation h o) w)) =
      metricHodgeStar3Two h o (slice s w) := by
  apply ContMDiffSection.ext
  intro y
  refine ContinuousAlternatingMap.ext fun u => ?_
  have hu : u = ![u 0] := by
    funext k
    fin_cases k
    rfl
  rw [hu, slice_normal_apply_single, hodgeStarTwoForm_product_time, metricHodgeStar3Two_apply]

end Collar

end ProductStar

section CollarSelfDual
open Set
open scoped Manifold ContDiff Topology

namespace Collar
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

private theorem s3_slice_zero (t : ℝ) {k : ℕ} :
    slice t (0 : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k) = 0 := by
  apply ContMDiffSection.ext
  intro y
  refine ContinuousAlternatingMap.ext fun u => ?_
  rw [slice_apply_apply]
  rfl

private theorem s3_normal_zero {k : ℕ} :
    normal (0 : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) (k + 1)) = 0 := by
  apply ContMDiffSection.ext
  intro p
  refine ContinuousAlternatingMap.ext fun u => ?_
  rw [normal_apply]
  erw [ContinuousAlternatingMap.curryLeft_apply_apply]

private theorem s3_d_zero {k : ℕ} :
    DifferentialForm.exteriorDerivative (0 : DifferentialForm (𝓡 3) Y k) = 0 :=
  (DifferentialForm.exteriorDerivativeLinearMap (IM := 𝓡 3) (M := Y) k).map_zero

/-- A closed form on the product has closed slices. -/
theorem exteriorDerivative_slice_of_closed {k : ℕ}
    {w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k}
    (hw : DifferentialForm.exteriorDerivative w = 0) (t : ℝ) :
    DifferentialForm.exteriorDerivative (slice t w) = 0 := by
  rw [← slice_exteriorDerivative, hw, s3_slice_zero]

/-- **Collar equation for closed forms.** If `w` is closed on `Y × ℝ`, its slices evolve by
`∂_t (w|_t) = d_Y ((ι_{∂t} w)|_t)`. -/
theorem hasDerivAt_slice_of_closed {k : ℕ}
    {w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) (k + 1)}
    (hw : DifferentialForm.exteriorDerivative w = 0) (y : Y) (t : ℝ)
    (u : Fin (k + 1) → TangentSpace (𝓡 3) y) :
    HasDerivAt (fun s => slice s w y u)
      (DifferentialForm.exteriorDerivative (slice t (normal w)) y u) t := by
  have h := hasDerivAt_slice_apply w y t u
  rw [hw, s3_normal_zero, s3_slice_zero] at h
  exact h.congr_deriv (zero_add _)

private theorem s3_slice_neg (t : ℝ) {k : ℕ} (w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k) :
    slice t (-w) = -slice t w := by
  apply ContMDiffSection.ext
  intro y
  refine ContinuousAlternatingMap.ext fun u => ?_
  simp only [DifferentialForm.neg_apply, ContinuousAlternatingMap.smul_apply, slice_apply_apply]
  rfl

private theorem s3_normal_neg {k : ℕ} (w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) (k + 1)) :
    normal (-w) = -normal w := by
  apply ContMDiffSection.ext
  intro p
  refine ContinuousAlternatingMap.ext fun u => ?_
  simp only [DifferentialForm.neg_apply, normal_apply, ContinuousAlternatingMap.curryLeft_smul,
    ContinuousAlternatingMap.smul_apply]
  rfl

variable [T2Space Y]

/-- **The collar equation on self-dual closed two-forms (APS I (4.3)–(4.6), two-form sector).**
For the product metric `h + dt²` with the time-first orientation, let `w` be a closed self-dual
two-form on `Y × ℝ` and `α_t = w|_t`. Then `(0, α_t)` satisfies `B_ev (0, α_t) = (0, d⋆α_t)`
(its function part vanishes because `α_t` is closed), and `∂_t α_t = (B_ev (0, α_t))₂`. -/
theorem selfDual_closed_collar_equation (h : SmoothRiemannianMetric (𝓡 3) Y)
    (o : ManifoldOrientation (𝓡 3) Y 3) {w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2}
    (hd : DifferentialForm.exteriorDerivative w = 0)
    (hsd : metricHodgeStarTwoForm (productMetric h) (timeFirstOrientation h o) w = w) (t : ℝ) :
    (evenSignatureOperator3 h o (0, slice t w)).1 = 0 ∧
      ∀ (y : Y) (u : Fin 2 → TangentSpace (𝓡 3) y),
        HasDerivAt (fun s => slice s w y u) ((evenSignatureOperator3 h o (0, slice t w)).2 y u) t := by
  have hn : slice t (normal w) = metricHodgeStar3Two h o (slice t w) := by
    conv_lhs => rw [← hsd]
    exact slice_normal_hodgeStarTwoForm_product h o w t
  refine ⟨?_, fun y u => ?_⟩
  · rw [evenSignatureOperator3_apply, exteriorDerivative_slice_of_closed hd, map_zero, neg_zero]
  · have h1 := hasDerivAt_slice_of_closed hd y t u
    rw [hn] at h1
    rw [evenSignatureOperator3_apply, s3_d_zero, map_zero, zero_add]
    exact h1

/-- **The collar equation on anti-self-dual closed two-forms.** If `w` is closed and
`⋆₄ w = -w`, then `B_ev (0, α_t)` has vanishing function part and `∂_t α_t = -(B_ev (0, α_t))₂`. -/
theorem antiSelfDual_closed_collar_equation (h : SmoothRiemannianMetric (𝓡 3) Y)
    (o : ManifoldOrientation (𝓡 3) Y 3) {w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2}
    (hd : DifferentialForm.exteriorDerivative w = 0)
    (hasd : metricHodgeStarTwoForm (productMetric h) (timeFirstOrientation h o) w = -w) (t : ℝ) :
    (evenSignatureOperator3 h o (0, slice t w)).1 = 0 ∧
      ∀ (y : Y) (u : Fin 2 → TangentSpace (𝓡 3) y),
        HasDerivAt (fun s => slice s w y u)
          (-(evenSignatureOperator3 h o (0, slice t w)).2 y u) t := by
  have hn : slice t (normal w) = -metricHodgeStar3Two h o (slice t w) := by
    have h2 := slice_normal_hodgeStarTwoForm_product h o w t
    rw [hasd, s3_normal_neg, s3_slice_neg] at h2
    rw [← h2, neg_neg]
  refine ⟨?_, fun y u => ?_⟩
  · rw [evenSignatureOperator3_apply, exteriorDerivative_slice_of_closed hd, map_zero, neg_zero]
  · have h1 := hasDerivAt_slice_of_closed hd y t u
    have hneg : DifferentialForm.exteriorDerivative (-metricHodgeStar3Two h o (slice t w)) =
        -DifferentialForm.exteriorDerivative (metricHodgeStar3Two h o (slice t w)) :=
      (DifferentialForm.exteriorDerivativeLinearMap (IM := 𝓡 3) (M := Y) 1).map_neg _
    rw [hn, hneg] at h1
    rw [evenSignatureOperator3_apply, s3_d_zero, map_zero, zero_add]
    refine h1.congr_deriv ?_
    simp [DifferentialForm.neg_apply]

end Collar

end CollarSelfDual

section OddSignature
open DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff

namespace Collar
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]

/-- The star identification `Ω⁰ × Ω² ≃ Ω¹ × Ω³`, `(f, w) ↦ (⋆w, ⋆f)`, of even and odd forms on an
oriented Riemannian three-manifold. -/
def evenOddStar (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) :
    (DifferentialForm I M 0 × DifferentialForm I M 2) ≃ₗ[ℝ]
      (DifferentialForm I M 1 × DifferentialForm I M 3) :=
  ((metricHodgeStar3Zero g o).prodCongr (metricHodgeStar3Two g o)).trans
    (LinearEquiv.prodComm ℝ (DifferentialForm I M 3) (DifferentialForm I M 1))

omit [BoundarylessManifold I M] in
theorem evenOddStar_apply (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (f : DifferentialForm I M 0) (w : DifferentialForm I M 2) :
    evenOddStar g o (f, w) = (metricHodgeStar3Two g o w, metricHodgeStar3Zero g o f) := rfl

omit [BoundarylessManifold I M] in
theorem evenOddStar_symm_apply (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (β : DifferentialForm I M 1) (γ : DifferentialForm I M 3) :
    (evenOddStar g o).symm (β, γ) = (metricHodgeStar3Three g o γ, metricHodgeStar3One g o β) := rfl

/-- The odd-form odd signature operator `B_odd = S B_ev S⁻¹` on `Ω¹ × Ω³` (APS I (4.6)), where
`S = evenOddStar` is the star identification of even and odd forms. -/
def oddSignatureOperator3 (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) :
    (DifferentialForm I M 1 × DifferentialForm I M 3) →ₗ[ℝ]
      (DifferentialForm I M 1 × DifferentialForm I M 3) :=
  (evenOddStar g o).toLinearMap.comp
    ((evenSignatureOperator3 g o).comp (evenOddStar g o).symm.toLinearMap)

/-- **Explicit form of `B_odd`.** `B_odd (β, γ) = (⋆dβ + d⋆γ, -d⋆β)`. -/
theorem oddSignatureOperator3_apply (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (β : DifferentialForm I M 1) (γ : DifferentialForm I M 3) :
    oddSignatureOperator3 g o (β, γ) =
      (metricHodgeStar3Two g o (exteriorDerivative β) +
          exteriorDerivative (metricHodgeStar3Three g o γ),
        -exteriorDerivative (metricHodgeStar3One g o β)) := by
  change evenOddStar g o (evenSignatureOperator3 g o
    (metricHodgeStar3Three g o γ, metricHodgeStar3One g o β)) = _
  rw [evenSignatureOperator3_apply, evenOddStar_apply, metricHodgeStar3Two_one, map_add,
    metricHodgeStar3Two_one, map_neg, metricHodgeStar3Zero_three, add_comm]

/-- `B_odd` intertwines with `B_ev` through the star identification. -/
theorem oddSignatureOperator3_evenOddStar (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (u : DifferentialForm I M 0 × DifferentialForm I M 2) :
    oddSignatureOperator3 g o (evenOddStar g o u) = evenOddStar g o (evenSignatureOperator3 g o u) := by
  change evenOddStar g o (evenSignatureOperator3 g o ((evenOddStar g o).symm (evenOddStar g o u))) = _
  rw [LinearEquiv.symm_apply_apply]

/-- Eigenvectors of `B_ev` and `B_odd` correspond under the star identification. -/
theorem oddSignatureOperator3_eigen_iff (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (u : DifferentialForm I M 0 × DifferentialForm I M 2) (c : ℝ) :
    oddSignatureOperator3 g o (evenOddStar g o u) = c • evenOddStar g o u ↔
      evenSignatureOperator3 g o u = c • u := by
  rw [oddSignatureOperator3_evenOddStar, ← map_smul]
  exact (evenOddStar g o).injective.eq_iff

end Collar

end OddSignature

end IndexTheory

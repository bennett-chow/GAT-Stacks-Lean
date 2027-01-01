import IndexTheory.Geometry.CollarSignatureOperator
import IndexTheory.Geometry.WhitneyFormEmbedding
import IndexTheory.Tensor.ModelForms
import IndexTheory.Integration.VolumeFormNaturality
import IndexTheory.Integration.TopFormDensity

/-!
# The positive signature complex on a product collar

Hodge stars are natural under orientation-preserving linear isometries between tangent spaces.
On a product collar every covector is determined by its slice and normal parts, and for forms
in the positive part of the signature complex the normal parts are product stars of tangential
parts, with the signs of the APS identification.
-/
noncomputable section
open Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology

namespace IndexTheory

/-! ### Pointwise naturality of the four-dimensional Hodge stars (APS step A2.4(a))

If `L : T_pN → T_xM` is a linear isometry carrying the orientation of `N` at `p` to that of `M` at
`x`, and the value of a form `w` on `N` at `p` is the pullback `α(x) ∘ L` of a form `α` on `M`, then
the same holds for the Hodge stars: `(⋆w)(p) = (⋆α)(x) ∘ L`, in every degree. Only the values at
the two points enter (through orthonormal evaluation formulas), so no global map is needed. -/

section StarNaturality4

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  (gM : SmoothRiemannianMetric I M) (gN : SmoothRiemannianMetric J N)
  (oM : ManifoldOrientation I M 4) (oN : ManifoldOrientation J N 4)
  {p : N} {x : M} (L : TangentSpace J p ≃L[ℝ] TangentSpace I x)

private theorem n4_vol (hL : ∀ v w, gM.inner x (L v) (L w) = gN.inner p v w)
    (ho : Orientation.map (Fin 4) L.toLinearEquiv (oN.orientation p) = oM.orientation x)
    (u : Fin 4 → TangentSpace J p) :
    metricVolumeFormAt gM oM x (fun i => L (u i)) = metricVolumeFormAt gN oN p u := by
  have : Nontrivial F := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [oN.dimension_eq]; norm_num)
  exact congrArg (fun A => A u) (metricVolumeFormAt_map gN gM oN oM p x L hL ho)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem n4_basis (hL : ∀ v w, gM.inner x (L v) (L w) = gN.inner p v w)
    {ι : Type*} [DecidableEq ι] (b : Module.Basis ι ℝ (TangentSpace J p))
    (hb : ∀ i j, gN.inner p (b i) (b j) = if i = j then 1 else 0) :
    ∀ i j, gM.inner x ((b.map L.toLinearEquiv) i) ((b.map L.toLinearEquiv) j) =
      if i = j then 1 else 0 := fun i j => by
  simp only [Module.Basis.map_apply]
  exact (hL (b i) (b j)).trans (hb i j)

/-- **Naturality of the star on two-forms**, pointwise. -/
theorem metricHodgeStarTwoForm_naturalAt
    (hL : ∀ v w, gM.inner x (L v) (L w) = gN.inner p v w)
    (ho : Orientation.map (Fin 4) L.toLinearEquiv (oN.orientation p) = oM.orientation x)
    (α : DifferentialForm I M 2) (w : DifferentialForm J N 2)
    (hw : w p = (α x).compContinuousLinearMap L.toContinuousLinearMap) :
    metricHodgeStarTwoForm gN oN w p =
      (metricHodgeStarTwoForm gM oM α x).compContinuousLinearMap L.toContinuousLinearMap := by
  classical
  obtain ⟨b, hb, -⟩ := exists_pos_metricOrthonormalBasis gN oN p (by norm_num)
  let c := b.map L.toLinearEquiv
  have hc := n4_basis gM gN L hL b hb
  ext v
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    metricHodgeStarTwoForm_apply_orthonormal gN oN w p b hb,
    metricHodgeStarTwoForm_apply_orthonormal gM oM α x c hc]
  congr 1
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have h1 : metricVolumeFormAt gM oM x ![(L.toContinuousLinearMap ∘ v) 0,
      (L.toContinuousLinearMap ∘ v) 1, c i, c j] = metricVolumeFormAt gN oN p ![v 0, v 1, b i, b j] := by
    rw [← n4_vol gM gN oM oN L hL ho]
    congr 1
    funext k
    fin_cases k <;> rfl
  have h2 : α x ![c i, c j] = w p ![b i, b j] := by
    rw [hw, ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1
    funext k
    fin_cases k <;> rfl
  rw [h1, h2]

/-- **Naturality of the star on one-forms**, pointwise. -/
theorem metricHodgeStarOneForm_naturalAt
    (hL : ∀ v w, gM.inner x (L v) (L w) = gN.inner p v w)
    (ho : Orientation.map (Fin 4) L.toLinearEquiv (oN.orientation p) = oM.orientation x)
    (α : DifferentialForm I M 1) (w : DifferentialForm J N 1)
    (hw : w p = (α x).compContinuousLinearMap L.toContinuousLinearMap) :
    metricHodgeStarOneForm gN oN w p =
      (metricHodgeStarOneForm gM oM α x).compContinuousLinearMap L.toContinuousLinearMap := by
  classical
  obtain ⟨b, hb, -⟩ := exists_pos_metricOrthonormalBasis gN oN p (by norm_num)
  let c := b.map L.toLinearEquiv
  have hc := n4_basis gM gN L hL b hb
  ext v
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    metricHodgeStarOneForm_apply_orthonormal gN oN w p b hb,
    metricHodgeStarOneForm_apply_orthonormal gM oM α x c hc]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : metricVolumeFormAt gM oM x (Fin.cons (c i) (L.toContinuousLinearMap ∘ v)) =
      metricVolumeFormAt gN oN p (Fin.cons (b i) v) := by
    rw [← n4_vol gM gN oM oN L hL ho]
    congr 1
    funext k
    refine Fin.cases ?_ (fun l => ?_) k <;> rfl
  have h2 : α x ![c i] = w p ![b i] := by
    rw [hw, ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1
    funext k
    fin_cases k
    rfl
  rw [h1, h2]

/-- **Naturality of the star on three-forms**, pointwise. -/
theorem metricHodgeStarThreeForm_naturalAt
    (hL : ∀ v w, gM.inner x (L v) (L w) = gN.inner p v w)
    (ho : Orientation.map (Fin 4) L.toLinearEquiv (oN.orientation p) = oM.orientation x)
    (α : DifferentialForm I M 3) (w : DifferentialForm J N 3)
    (hw : w p = (α x).compContinuousLinearMap L.toContinuousLinearMap) :
    metricHodgeStarThreeForm gN oN w p =
      (metricHodgeStarThreeForm gM oM α x).compContinuousLinearMap L.toContinuousLinearMap := by
  classical
  obtain ⟨b, hb, -⟩ := exists_pos_metricOrthonormalBasis gN oN p (by norm_num)
  let c := b.map L.toLinearEquiv
  have hc := n4_basis gM gN L hL b hb
  ext v
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    metricHodgeStarThreeForm_apply_orthonormal gN oN w p b hb,
    metricHodgeStarThreeForm_apply_orthonormal gM oM α x c hc]
  congr 1
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun i _ => ?_
  have h1 : metricVolumeFormAt gM oM x ![c i, c j, c k, (L.toContinuousLinearMap ∘ v) 0] =
      metricVolumeFormAt gN oN p ![b i, b j, b k, v 0] := by
    rw [← n4_vol gM gN oM oN L hL ho]
    congr 1
    funext l
    fin_cases l <;> rfl
  have h2 : α x ![c i, c j, c k] = w p ![b i, b j, b k] := by
    rw [hw, ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1
    funext l
    fin_cases l <;> rfl
  rw [h1, h2]

/-- **Naturality of the star on functions** (into four-forms), pointwise. -/
theorem metricHodgeStarZeroForm4_naturalAt
    (hL : ∀ v w, gM.inner x (L v) (L w) = gN.inner p v w)
    (ho : Orientation.map (Fin 4) L.toLinearEquiv (oN.orientation p) = oM.orientation x)
    (α : DifferentialForm I M 0) (w : DifferentialForm J N 0)
    (hw : w p = (α x).compContinuousLinearMap L.toContinuousLinearMap) :
    metricHodgeStarZeroForm4 gN oN w p =
      (metricHodgeStarZeroForm4 gM oM α x).compContinuousLinearMap L.toContinuousLinearMap := by
  ext v
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, metricHodgeStarZeroForm4_apply,
    metricHodgeStarZeroForm4_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.smul_apply, hw, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have h1 : metricVolumeFormAt gM oM x (L.toContinuousLinearMap ∘ v) = metricVolumeFormAt gN oN p v :=
    n4_vol gM gN oM oN L hL ho v
  rw [h1]
  congr 2
  funext k
  exact k.elim0

/-- **Naturality of the star on four-forms** (into functions), pointwise. -/
theorem metricHodgeStarFourForm_naturalAt
    (hL : ∀ v w, gM.inner x (L v) (L w) = gN.inner p v w)
    (ho : Orientation.map (Fin 4) L.toLinearEquiv (oN.orientation p) = oM.orientation x)
    (α : DifferentialForm I M 4) (w : DifferentialForm J N 4)
    (hw : w p = (α x).compContinuousLinearMap L.toContinuousLinearMap) :
    metricHodgeStarFourForm gN oN w p =
      (metricHodgeStarFourForm gM oM α x).compContinuousLinearMap L.toContinuousLinearMap := by
  have : Nontrivial F := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [oN.dimension_eq]; norm_num)
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [oM.dimension_eq]; norm_num)
  obtain ⟨b, -, -⟩ := exists_pos_metricOrthonormalBasis gN oN p (by norm_num)
  let c := b.map L.toLinearEquiv
  ext v
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, metricHodgeStarFourForm_apply_apply,
    metricHodgeStarFourForm_apply_apply, topFormDensity_apply_eq_div gN oN w p b,
    topFormDensity_apply_eq_div gM oM α x c]
  have h1 : metricVolumeFormAt gM oM x c = metricVolumeFormAt gN oN p b := by
    rw [← n4_vol gM gN oM oN L hL ho]
    rfl
  have h2 : α x c = w p b := by
    rw [hw, ContinuousAlternatingMap.compContinuousLinearMap_apply]
    rfl
  rw [h1, h2]

end StarNaturality4

/-! ### Realizing covectors on the product collar by global forms (APS step A2.4(a))

Every covector at a point `(y, s)` of `Y × ℝ` is the value of a global smooth form: the tangential
part is lifted from a form on `Y` (a Whitney constant form), and the normal part is produced by the
product star from a lifted form. This lets the form-level product-star identities of
`CollarProductStar` be used for arbitrary covectors. -/

namespace Collar

section Realize
open Set

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

/-- The normal part of a lifted form has vanishing slices. -/
theorem slice_normal_lift (t : ℝ) {k : ℕ} (a : DifferentialForm (𝓡 3) Y (k + 1)) :
    slice t (normal (lift a)) = 0 := by
  apply ContMDiffSection.ext
  intro y
  ext v
  rw [slice_apply_apply, normal_apply]
  change (lift a (y, t)) (Matrix.vecCons ((0 : EuclideanSpace ℝ (Fin 3)), (1 : ℝ))
    (fun i => ((v i : EuclideanSpace ℝ (Fin 3)), (0 : ℝ)))) = 0
  simp only [lift, DifferentialForm.pullback_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  apply ContinuousAlternatingMap.map_coord_zero _ 0
  have hf : ∀ z : TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) ((y, t) : Y × ℝ),
      mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 3) Prod.fst (y, t) z = z.1 := fun z => by
    rw [mfderiv_fst]
    rfl
  exact hf _

/-- **Pointwise splitting**: forms on the product with the same slice and normal slice at `y`
agree at `(y, t)`. -/
theorem apply_eq_of_slice_normal {k : ℕ}
    (w₁ w₂ : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) (k + 1)) (y : Y) (t : ℝ)
    (h1 : slice t w₁ y = slice t w₂ y) (h2 : slice t (normal w₁) y = slice t (normal w₂) y) :
    w₁ (y, t) = w₂ (y, t) := by
  refine alternating_eq_of_split (E := EuclideanSpace ℝ (Fin 3)) (w₁ (y, t)) (w₂ (y, t))
    (fun x => ?_) (fun u => ?_)
  · have h : slice t w₁ y (fun i => (x i : TangentSpace (𝓡 3) y)) =
        slice t w₂ y (fun i => (x i : TangentSpace (𝓡 3) y)) := by rw [h1]
    exact (slice_apply_apply t w₁ y _).symm.trans (h.trans (slice_apply_apply t w₂ y _))
  · have h : slice t (normal w₁) y (fun i => (u i : TangentSpace (𝓡 3) y)) =
        slice t (normal w₂) y (fun i => (u i : TangentSpace (𝓡 3) y)) := by rw [h2]
    exact (slice_apply_apply t (normal w₁) y _).symm.trans
      (h.trans (slice_apply_apply t (normal w₂) y _))

/-- **Pointwise splitting against a covector**: a form whose slice and normal slice at `y` are the
tangential and normal parts of a covector `β` at `(y, t)` takes the value `β` there. -/
theorem apply_eq_of_slices {k : ℕ}
    (w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) (k + 1)) (y : Y) (t : ℝ)
    (β : (EuclideanSpace ℝ (Fin 3) × ℝ) [⋀^Fin (k + 1)]→L[ℝ] ℝ)
    (h1 : slice t w y = β.compContinuousLinearMap (ContinuousLinearMap.inl ℝ _ ℝ))
    (h2 : slice t (normal w) y =
      (β.curryLeft ((0 : EuclideanSpace ℝ (Fin 3)), (1 : ℝ))).compContinuousLinearMap
        (ContinuousLinearMap.inl ℝ _ ℝ)) :
    w (y, t) = β := by
  refine alternating_eq_of_split (E := EuclideanSpace ℝ (Fin 3)) (w (y, t)) β
    (fun x => ?_) (fun u => ?_)
  · have h : slice t w y (fun i => (x i : TangentSpace (𝓡 3) y)) =
        (β.compContinuousLinearMap (ContinuousLinearMap.inl ℝ _ ℝ))
          (fun i => (x i : TangentSpace (𝓡 3) y)) := by
      rw [h1]
      rfl
    exact (slice_apply_apply t w y _).symm.trans h
  · have h : slice t (normal w) y (fun i => (u i : TangentSpace (𝓡 3) y)) =
        ((β.curryLeft ((0 : EuclideanSpace ℝ (Fin 3)), (1 : ℝ))).compContinuousLinearMap
          (ContinuousLinearMap.inl ℝ _ ℝ)) (fun i => (u i : TangentSpace (𝓡 3) y)) := by
      rw [h2]
      rfl
    exact (slice_apply_apply t (normal w) y _).symm.trans h

variable [T2Space Y]

/-- A Whitney constant form on `Y` realizing a covector at `y`. -/
private def om_const (W : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (y : Y) {k : ℕ}
    (a : EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] ℝ) : DifferentialForm (𝓡 3) Y k :=
  DifferentialForm.pullback W.e W.smooth_e (DifferentialForm.constant (W.ι k y a))

omit [T2Space Y] in
private theorem om_const_apply (W : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (y : Y) {k : ℕ}
    (a : EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] ℝ) : om_const W y a y = a :=
  W.ρ_ι k y a

/-- **Every two-covector on the product collar is the value of a global two-form.** -/
theorem exists_twoForm_apply_eq (W : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y)
    (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3) (y : Y) (t : ℝ)
    (β : (EuclideanSpace ℝ (Fin 3) × ℝ) [⋀^Fin 2]→L[ℝ] ℝ) :
    ∃ w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2, w (y, t) = β := by
  let A := om_const W y (β.compContinuousLinearMap (ContinuousLinearMap.inl ℝ _ ℝ))
  let B := om_const W y ((β.curryLeft ((0 : EuclideanSpace ℝ (Fin 3)), (1 : ℝ))).compContinuousLinearMap
    (ContinuousLinearMap.inl ℝ _ ℝ))
  refine ⟨lift A + metricHodgeStarTwoForm (productMetric h) (timeFirstOrientation h oY)
    (lift (metricHodgeStar3One h oY B)), apply_eq_of_slices _ y t β ?_ ?_⟩
  · rw [slice_add, slice_lift, slice_hodgeStarTwoForm_product, slice_normal_lift, map_zero,
      add_zero]
    exact om_const_apply W y _
  · rw [normal_add, slice_add, slice_normal_lift, slice_normal_hodgeStarTwoForm_product,
      slice_lift, zero_add]
    change (metricHodgeStar3One h oY).symm ((metricHodgeStar3One h oY) B) y = _
    rw [LinearEquiv.symm_apply_apply]
    exact om_const_apply W y _

/-- **Every one-covector on the product collar is the value of a global one-form.** -/
theorem exists_oneForm_apply_eq (W : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y)
    (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3) (y : Y) (t : ℝ)
    (β : (EuclideanSpace ℝ (Fin 3) × ℝ) [⋀^Fin 1]→L[ℝ] ℝ) :
    ∃ w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1, w (y, t) = β := by
  let A := om_const W y (β.compContinuousLinearMap (ContinuousLinearMap.inl ℝ _ ℝ))
  let B := om_const W y ((β.curryLeft ((0 : EuclideanSpace ℝ (Fin 3)), (1 : ℝ))).compContinuousLinearMap
    (ContinuousLinearMap.inl ℝ _ ℝ))
  refine ⟨lift A + -metricHodgeStarThreeForm (productMetric h) (timeFirstOrientation h oY)
    (lift (metricHodgeStar3Zero h oY B)), apply_eq_of_slices _ y t β ?_ ?_⟩
  · rw [slice_add, slice_lift, slice_neg, slice_hodgeStarThreeForm_product, slice_normal_lift,
      map_zero, neg_zero, add_zero]
    exact om_const_apply W y _
  · rw [normal_add, slice_add, slice_normal_lift, normal_neg, slice_neg,
      slice_normal_hodgeStarThreeForm_product, slice_lift, zero_add, neg_neg]
    change (metricHodgeStar3Zero h oY).symm ((metricHodgeStar3Zero h oY) B) y = _
    rw [LinearEquiv.symm_apply_apply]
    exact om_const_apply W y _

/-- **Every three-covector on the product collar is the value of a global three-form.** -/
theorem exists_threeForm_apply_eq (W : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y)
    (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3) (y : Y) (t : ℝ)
    (β : (EuclideanSpace ℝ (Fin 3) × ℝ) [⋀^Fin 3]→L[ℝ] ℝ) :
    ∃ w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3, w (y, t) = β := by
  let A := om_const W y (β.compContinuousLinearMap (ContinuousLinearMap.inl ℝ _ ℝ))
  let B := om_const W y ((β.curryLeft ((0 : EuclideanSpace ℝ (Fin 3)), (1 : ℝ))).compContinuousLinearMap
    (ContinuousLinearMap.inl ℝ _ ℝ))
  refine ⟨lift A + -metricHodgeStarOneForm (productMetric h) (timeFirstOrientation h oY)
    (lift (metricHodgeStar3Two h oY B)), apply_eq_of_slices _ y t β ?_ ?_⟩
  · rw [slice_add, slice_lift, slice_neg, slice_hodgeStarOneForm_product, slice_normal_lift,
      map_zero, neg_zero, add_zero]
    exact om_const_apply W y _
  · rw [normal_add, slice_add, slice_normal_lift, normal_neg, slice_neg,
      slice_normal_hodgeStarOneForm_product, slice_lift, zero_add, neg_neg]
    change (metricHodgeStar3One h oY) ((metricHodgeStar3One h oY).symm B) y = _
    rw [LinearEquiv.apply_symm_apply]
    exact om_const_apply W y _

omit [T2Space Y] in
/-- **Every function value on the product collar is the value of a global function.** -/
theorem exists_zeroForm_apply_eq (W : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (y : Y) (t : ℝ)
    (β : (EuclideanSpace ℝ (Fin 3) × ℝ) [⋀^Fin 0]→L[ℝ] ℝ) :
    ∃ w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0, w (y, t) = β := by
  refine ⟨lift (om_const W y (β.compContinuousLinearMap (ContinuousLinearMap.inl ℝ _ ℝ))), ?_⟩
  ext v
  let X := om_const W y (β.compContinuousLinearMap (ContinuousLinearMap.inl ℝ
    (EuclideanSpace ℝ (Fin 3)) ℝ))
  have h : slice t (lift X) y (fun i => v i |>.1) = X y (fun i => v i |>.1) := by rw [slice_lift]
  have hv : v = fun i => ((v i).1, (0 : ℝ)) := funext fun i => i.elim0
  rw [hv]
  refine (slice_apply_apply t (lift X) y _).symm.trans (h.trans ?_)
  rw [om_const_apply]
  rfl

end Realize

end Collar

/-! ### The `Ω⁺` relations along an isometric neck (APS step A2.4(a))

Let `c` be an orientation-preserving isometry at `p = (y, t)` from the product collar
`(Y × ℝ, h + dt², dt ∧ vol_Y)` to `(M, g, o)` (only the differential `L = dc_p` enters). For
`φ = (φ₀, …, φ₄) ∈ Ω⁺(M)` write `βₖ = φₖ(c p) ∘ L`. Then the normal parts of the `βₖ` are fixed by
their tangential parts through the three-dimensional star:
* `ν β₁ = -⋆ (β₃|)`, `ν β₂ = ⋆ (β₂|)`, `ν β₃ = ⋆ (β₁|)`, `ν β₄ = -⋆ (β₀|)`,
(`ν β = ι_{∂t} β|`, `β| = β ∘ inl`). These are the sign rules of the collar embedding
`Emb⁺(x₀,x₁,x₂,x₃) = (x₀, x₁ + dt∧⋆x₃, x₂ + dt∧⋆x₂, -x₃ + dt∧⋆x₁, -dt∧⋆x₀)`. -/

namespace Collar

section OmegaPlus

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

theorem slice_apply_eq_comp {k : ℕ} (t : ℝ)
    (w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k) (y : Y) :
    slice t w y = (w (y, t)).compContinuousLinearMap
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 3)) ℝ) := by
  ext x
  rw [slice_apply_apply]
  rfl

theorem slice_normal_apply_eq_comp {k : ℕ} (t : ℝ)
    (w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) (k + 1)) (y : Y) :
    slice t (normal w) y = ((w (y, t)).curryLeft ((0 : EuclideanSpace ℝ (Fin 3)), (1 : ℝ))).compContinuousLinearMap
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 3)) ℝ) := by
  ext x
  rw [slice_apply_apply, normal_apply]
  rfl

variable [T2Space Y]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y)
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
  (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
  {y : Y} {t : ℝ} {x : M}
  (L : TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) ((y, t) : Y × ℝ) ≃L[ℝ] TangentSpace I x)

/-- The pullback of a covector at `x` along `L`. -/
def pullCov {k : ℕ} (α : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
    (EuclideanSpace ℝ (Fin 3) × ℝ) [⋀^Fin k]→L[ℝ] ℝ :=
  α.compContinuousLinearMap L.toContinuousLinearMap

/-- The tangential part `β ∘ inl` of a covector on `E × ℝ`. -/
def tanPart {k : ℕ} (β : (EuclideanSpace ℝ (Fin 3) × ℝ) [⋀^Fin k]→L[ℝ] ℝ) :
    EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] ℝ :=
  β.compContinuousLinearMap (ContinuousLinearMap.inl ℝ _ ℝ)

/-- The normal part `ι_{∂t} β ∘ inl` of a covector on `E × ℝ`. -/
def norPart {k : ℕ} (β : (EuclideanSpace ℝ (Fin 3) × ℝ) [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] ℝ :=
  (β.curryLeft ((0 : EuclideanSpace ℝ (Fin 3)), (1 : ℝ))).compContinuousLinearMap
    (ContinuousLinearMap.inl ℝ _ ℝ)

variable (hL : ∀ v w, g.inner x (L v) (L w) = (productMetric h).inner ((y, t) : Y × ℝ) v w)
  (ho : Orientation.map (Fin 4) L.toLinearEquiv
    ((timeFirstOrientation h oY).orientation ((y, t) : Y × ℝ)) = o.orientation x)

include WY hL ho in
/-- `ν β₂ = ⋆ (β₂|)` for the self-dual component of `φ ∈ Ω⁺`. -/
theorem norPart_two_of_plus {φ₂ : DifferentialForm I M 2}
    (hφ : metricHodgeStarTwoForm g o φ₂ = φ₂) :
    norPart (pullCov L (φ₂ x)) =
      metricHodgeStarAt (k := 2) (l := 1) rfl h oY y (tanPart (pullCov L (φ₂ x))) := by
  obtain ⟨w, hw⟩ := exists_twoForm_apply_eq WY h oY y t (pullCov L (φ₂ x))
  have hnat := metricHodgeStarTwoForm_naturalAt g (productMetric h) o (timeFirstOrientation h oY)
    L hL ho φ₂ w hw
  rw [hφ] at hnat
  have h1 : slice t (normal (metricHodgeStarTwoForm (productMetric h) (timeFirstOrientation h oY) w)) y =
      metricHodgeStar3Two h oY (slice t w) y := by rw [slice_normal_hodgeStarTwoForm_product]
  rw [slice_normal_apply_eq_comp, hnat, metricHodgeStar3Two_apply, slice_apply_eq_comp, hw] at h1
  exact h1

include WY hL ho in
/-- `ν β₃ = ⋆ (β₁|)` for `φ ∈ Ω⁺` (from `φ₃ = -⋆φ₁`). -/
theorem norPart_three_of_plus {φ₁ : DifferentialForm I M 1} {φ₃ : DifferentialForm I M 3}
    (hφ : -metricHodgeStarOneForm g o φ₁ = φ₃) :
    norPart (pullCov L (φ₃ x)) =
      metricHodgeStarAt (k := 1) (l := 2) rfl h oY y (tanPart (pullCov L (φ₁ x))) := by
  obtain ⟨w, hw⟩ := exists_oneForm_apply_eq WY h oY y t (pullCov L (φ₁ x))
  have hnat := metricHodgeStarOneForm_naturalAt g (productMetric h) o (timeFirstOrientation h oY)
    L hL ho φ₁ w hw
  have h1 : slice t (normal (metricHodgeStarOneForm (productMetric h) (timeFirstOrientation h oY) w)) y =
      (-metricHodgeStar3One h oY (slice t w)) y := by rw [slice_normal_hodgeStarOneForm_product]
  rw [slice_normal_apply_eq_comp, hnat, DifferentialForm.neg_apply, metricHodgeStar3One_apply,
    slice_apply_eq_comp, hw] at h1
  rw [← hφ]
  have hneg : pullCov L ((-metricHodgeStarOneForm g o φ₁) x) =
      -pullCov L (metricHodgeStarOneForm g o φ₁ x) := by
    ext v
    change (-1 : ℝ) * (metricHodgeStarOneForm g o φ₁ x) (fun i => L (v i)) = -((metricHodgeStarOneForm g o φ₁ x) (fun i => L (v i)))
    ring
  rw [hneg]
  have hn : ∀ β : (EuclideanSpace ℝ (Fin 3) × ℝ) [⋀^Fin 3]→L[ℝ] ℝ,
      norPart (-β) = -norPart β := fun β => by ext v; rfl
  rw [hn]
  ext v
  have hv : norPart (pullCov L (metricHodgeStarOneForm g o φ₁ x)) v = (-1 : ℝ) * (metricHodgeStarAt (k := 1) (l := 2) rfl h oY y (tanPart (pullCov L (φ₁ x)))) v :=
    DFunLike.congr_fun h1 v
  change -(norPart (pullCov L (metricHodgeStarOneForm g o φ₁ x)) v) = (metricHodgeStarAt (k := 1) (l := 2) rfl h oY y (tanPart (pullCov L (φ₁ x)))) v
  rw [hv]
  ring

include WY hL ho in
/-- `ν β₁ = -⋆ (β₃|)` for `φ ∈ Ω⁺` (from `φ₁ = ⋆φ₃`). -/
theorem norPart_one_of_plus {φ₁ : DifferentialForm I M 1} {φ₃ : DifferentialForm I M 3}
    (hφ : metricHodgeStarThreeForm g o φ₃ = φ₁) :
    norPart (pullCov L (φ₁ x)) =
      -(metricHodgeStarAt (k := 3) (l := 0) rfl h oY y (tanPart (pullCov L (φ₃ x))) :
        EuclideanSpace ℝ (Fin 3) [⋀^Fin 0]→L[ℝ] ℝ) := by
  obtain ⟨w, hw⟩ := exists_threeForm_apply_eq WY h oY y t (pullCov L (φ₃ x))
  have hnat := metricHodgeStarThreeForm_naturalAt g (productMetric h) o
    (timeFirstOrientation h oY) L hL ho φ₃ w hw
  rw [hφ] at hnat
  have h1 : slice t (normal (metricHodgeStarThreeForm (productMetric h) (timeFirstOrientation h oY) w)) y =
      (-metricHodgeStar3Three h oY (slice t w)) y := by rw [slice_normal_hodgeStarThreeForm_product]
  rw [slice_normal_apply_eq_comp, hnat, DifferentialForm.neg_apply, metricHodgeStar3Three_apply,
    slice_apply_eq_comp, hw] at h1
  ext v
  have hv : norPart (pullCov L (φ₁ x)) v = (-1 : ℝ) * (metricHodgeStarAt (k := 3) (l := 0) rfl h oY y (tanPart (pullCov L (φ₃ x)))) v := DFunLike.congr_fun h1 v
  change norPart (pullCov L (φ₁ x)) v = -((metricHodgeStarAt (k := 3) (l := 0) rfl h oY y (tanPart (pullCov L (φ₃ x)))) v)
  rw [hv]
  ring

include WY hL ho in
/-- `ν β₄ = -⋆ (β₀|)` for `φ ∈ Ω⁺` (from `φ₄ = -⋆φ₀`). -/
theorem norPart_four_of_plus {φ₀ : DifferentialForm I M 0} {φ₄ : DifferentialForm I M 4}
    (hφ : -metricHodgeStarZeroForm4 g o φ₀ = φ₄) :
    norPart (pullCov L (φ₄ x)) =
      -(metricHodgeStarAt (k := 0) (l := 3) rfl h oY y (tanPart (pullCov L (φ₀ x))) :
        EuclideanSpace ℝ (Fin 3) [⋀^Fin 3]→L[ℝ] ℝ) := by
  obtain ⟨w, hw⟩ := exists_zeroForm_apply_eq WY y t (pullCov L (φ₀ x))
  have hnat := metricHodgeStarZeroForm4_naturalAt g (productMetric h) o
    (timeFirstOrientation h oY) L hL ho φ₀ w hw
  have h1 : slice t (normal (metricHodgeStarZeroForm4 (productMetric h) (timeFirstOrientation h oY) w)) y =
      metricHodgeStar3Zero h oY (slice t w) y := by rw [slice_normal_hodgeStarZeroForm4_product]
  rw [slice_normal_apply_eq_comp, hnat, metricHodgeStar3Zero_apply, slice_apply_eq_comp, hw] at h1
  rw [← hφ]
  have hneg : pullCov L ((-metricHodgeStarZeroForm4 g o φ₀) x) =
      -pullCov L (metricHodgeStarZeroForm4 g o φ₀ x) := by
    ext v
    change (-1 : ℝ) * (metricHodgeStarZeroForm4 g o φ₀ x) (fun i => L (v i)) = -((metricHodgeStarZeroForm4 g o φ₀ x) (fun i => L (v i)))
    ring
  rw [hneg]
  have hn : ∀ β : (EuclideanSpace ℝ (Fin 3) × ℝ) [⋀^Fin 4]→L[ℝ] ℝ,
      norPart (-β) = -norPart β := fun β => by ext v; rfl
  rw [hn]
  ext v
  have hv : norPart (pullCov L (metricHodgeStarZeroForm4 g o φ₀ x)) v = (metricHodgeStarAt (k := 0) (l := 3) rfl h oY y (tanPart (pullCov L (φ₀ x)))) v :=
    DFunLike.congr_fun h1 v
  change -(norPart (pullCov L (metricHodgeStarZeroForm4 g o φ₀ x)) v) = -((metricHodgeStarAt (k := 0) (l := 3) rfl h oY y (tanPart (pullCov L (φ₀ x)))) v)
  rw [hv]

end OmegaPlus

end Collar

end IndexTheory

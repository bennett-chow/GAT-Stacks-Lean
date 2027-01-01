import IndexTheory.Geometry.SignatureComplex4
import IndexTheory.Geometry.CollarProductStarOdd

/-!
# The signature operator on a product collar

Product stars on functions and four-forms, slices of four-forms vanish, and the time derivative of
slices of functions. For `φ ∈ Ω⁺` on `Y × ℝ` with tangential slices `x`, `∂_t x = ν(Dφ) + B x` with
`B = B_ev ⊕ B_odd`, i.e. `D = σ(∂_t - B)`; elements of `Ω⁺` and `Ω⁻` are determined by their slices
and normal slices.
-/
noncomputable section
open Bundle Manifold DifferentialGeometry

namespace IndexTheory

section ProductStarZero4
open Set
open scoped Manifold ContDiff Topology

namespace Collar
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

private theorem s7_t0 (α : DifferentialForm (𝓡 3) Y 3) (y : Y) (s : ℝ)
    (v a c : TangentSpace (𝓡 3) y) :
    timeFirstForm α ((y, s) : Y × ℝ) ![timeVec y s, spaceVec s v, spaceVec s a, spaceVec s c] =
      α y ![v, a, c] := by
  rw [timeFirstForm_apply]
  simp [timeVec, spaceVec]

/-- The slice of a four-form on `Y × ℝ` vanishes (`Y` is three-dimensional). -/
theorem slice_eq_zero_of_four (w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4) (s : ℝ) :
    slice s w = 0 := by
  apply ContMDiffSection.ext
  intro y
  refine ContinuousAlternatingMap.ext fun u => ?_
  have hli : ¬ LinearIndependent ℝ u := by
    intro hl
    have h4 := hl.fintype_card_le_finrank
    change Fintype.card (Fin 4) ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) at h4
    simp at h4
  exact (slice s w y).toAlternatingMap.map_linearDependent u hli

/-- The slice of a function. -/
theorem slice_apply_empty (f : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0) (y : Y)
    (s : ℝ) : slice s f y ![] = f ((y, s) : Y × ℝ) ![] := by
  rw [slice_apply_apply]
  congr 1
  funext k
  exact Fin.elim0 k

/-- The slice of the normal part of a four-form, evaluated on a triple. -/
theorem slice_normal_apply_triple (w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4)
    (y : Y) (s : ℝ) (u₁ u₂ u₃ : TangentSpace (𝓡 3) y) :
    slice s (normal w) y ![u₁, u₂, u₃] =
      w ((y, s) : Y × ℝ) ![timeVec y s, spaceVec s u₁, spaceVec s u₂, spaceVec s u₃] := by
  rw [slice_apply_apply, normal_apply]
  erw [ContinuousAlternatingMap.curryLeft_apply_apply]
  congr 1
  funext k
  refine Fin.cases ?_ (fun k => ?_) k
  · rfl
  · fin_cases k <;> rfl

variable [T2Space Y]

/-- `(ι_{∂t} ⋆₀ f)|_s = ⋆₃ (f|_s)` on the product `h + dt²` with the time-first orientation. -/
theorem slice_normal_hodgeStarZeroForm4_product (h : SmoothRiemannianMetric (𝓡 3) Y)
    (o : ManifoldOrientation (𝓡 3) Y 3) (f : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0)
    (s : ℝ) :
    slice s (normal (metricHodgeStarZeroForm4 (productMetric h) (timeFirstOrientation h o) f)) =
      metricHodgeStar3Zero h o (slice s f) := by
  apply ContMDiffSection.ext
  intro y
  refine ContinuousAlternatingMap.ext fun u => ?_
  have hu : u = ![u 0, u 1, u 2] := by
    funext k
    fin_cases k <;> rfl
  rw [hu, slice_normal_apply_triple, metricHodgeStarZeroForm4_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, metricVolumeFormAt_productMetric, s7_t0,
    metricHodgeStar3Zero_apply_apply, slice_apply_empty, metricVolumeForm_apply, mul_comm]

/-- `(⋆₄ η)|_s = ⋆₃ ((ι_{∂t} η)|_s)` for four-forms. -/
theorem slice_hodgeStarFourForm_product (h : SmoothRiemannianMetric (𝓡 3) Y)
    (o : ManifoldOrientation (𝓡 3) Y 3) (η : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4)
    (s : ℝ) :
    slice s (metricHodgeStarFourForm (productMetric h) (timeFirstOrientation h o) η) =
      metricHodgeStar3Three h o (slice s (normal η)) := by
  conv_rhs => rw [← metricHodgeStarZeroForm4_fourForm (productMetric h) (timeFirstOrientation h o) η]
  rw [slice_normal_hodgeStarZeroForm4_product, metricHodgeStar3Three_zero]

end Collar

end ProductStarZero4

section CollarSignatureOperator
open Set
open scoped Manifold ContDiff Topology

namespace Collar
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

theorem slice_neg (t : ℝ) {k : ℕ} (w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k) :
    slice t (-w) = -slice t w := by
  apply ContMDiffSection.ext
  intro y
  refine ContinuousAlternatingMap.ext fun u => ?_
  simp only [DifferentialForm.neg_apply, ContinuousAlternatingMap.smul_apply, slice_apply_apply]
  rfl

theorem normal_neg {k : ℕ} (w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) (k + 1)) :
    normal (-w) = -normal w := by
  apply ContMDiffSection.ext
  intro p
  refine ContinuousAlternatingMap.ext fun u => ?_
  simp only [DifferentialForm.neg_apply, normal_apply, ContinuousAlternatingMap.curryLeft_smul,
    ContinuousAlternatingMap.smul_apply]
  rfl

theorem normal_add {k : ℕ} (w v : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) (k + 1)) :
    normal (w + v) = normal w + normal v := by
  apply ContMDiffSection.ext
  intro p
  refine ContinuousAlternatingMap.ext fun u => ?_
  simp only [DifferentialForm.add_apply, normal_apply, ContinuousAlternatingMap.curryLeft_add,
    ContinuousAlternatingMap.add_apply]
  rfl

private theorem s8_d_neg {k : ℕ} (w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k) :
    DifferentialForm.exteriorDerivative (-w) = -DifferentialForm.exteriorDerivative w :=
  (DifferentialForm.exteriorDerivativeLinearMap (IM := (𝓡 3).prod 𝓘(ℝ, ℝ)) (M := Y × ℝ) k).map_neg w

omit [IsManifold (𝓡 3) ∞ Y] in
private theorem s8_hasDerivAt_fun (F : Y × ℝ → ℝ)
    (hF : ContMDiff ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ F) (y : Y) (t : ℝ) :
    HasDerivAt (fun s => F (y, s))
      (mvfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) F ((y, t) : Y × ℝ) (timeVec y t)) t := by
  have hι : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 3).prod 𝓘(ℝ, ℝ)) ∞ (fun s : ℝ => ((y, s) : Y × ℝ)) :=
    contMDiff_const.prodMk contMDiff_id
  have hιd : MDifferentiableAt 𝓘(ℝ, ℝ) ((𝓡 3).prod 𝓘(ℝ, ℝ)) (fun s : ℝ => ((y, s) : Y × ℝ)) t :=
    hι.mdifferentiableAt (by simp)
  have hFd : MDifferentiableAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) F ((y, t) : Y × ℝ) :=
    hF.mdifferentiableAt (by simp)
  have hG : DifferentiableAt ℝ (fun s => F (y, s)) t :=
    mdifferentiableAt_iff_differentiableAt.mp ((hF.comp hι).mdifferentiableAt (by simp) (x := t))
  have hcomp := mvfderiv_comp_apply t hFd hιd (1 : ℝ)
  have hm : mfderiv 𝓘(ℝ, ℝ) ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Prod.mk y : ℝ → Y × ℝ) t 1 =
      timeVec y t := by
    have h := (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 3) y t).prodMk
      (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) t)
    rw [show (Prod.mk y : ℝ → Y × ℝ) = fun s => (y, id s) from rfl, h.mfderiv]
    rfl
  have h1 : deriv (fun s => F (y, s)) t = mvfderiv 𝓘(ℝ, ℝ) (F ∘ Prod.mk y) t 1 := by
    rw [mvfderiv_eq_fderiv]
    rfl
  exact hG.hasDerivAt.congr_deriv
    (h1.trans (hcomp.trans (congrArg (mvfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) F ((y, t) : Y × ℝ)) hm)))

/-- **Cartan's formula for functions on the collar**: `∂_t (f|_t) = (ι_{∂t} df)|_t`. -/
theorem hasDerivAt_slice_zero [BoundarylessManifold ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ)]
    (f : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0) (y : Y) (t : ℝ) :
    HasDerivAt (fun s => slice s f y ![])
      (slice t (normal (DifferentialForm.exteriorDerivative f)) y ![]) t := by
  set F := DifferentialForm.toFunction f with hFdef
  have hF := DifferentialForm.contMDiff_toFunction f
  have e1 : (fun s => slice s f y ![]) = fun s => F (y, s) := by
    funext s
    rw [slice_apply_empty]
    exact congrArg (f ((y, s) : Y × ℝ)).toFun (funext fun i => Fin.elim0 i)
  have e2 : slice t (normal (DifferentialForm.exteriorDerivative f)) y ![] =
      mvfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) F ((y, t) : Y × ℝ) (timeVec y t) := by
    rw [slice_normal_apply_empty]
    conv_lhs => rw [← DifferentialForm.ofFunction_toFunction f]
    refine (congrArg (DifferentialForm.exteriorDerivative
      (DifferentialForm.ofFunction F hF) ((y, t) : Y × ℝ)).toFun ?_).trans
      (DifferentialForm.exteriorDerivative_ofFunction_apply F hF ((y, t) : Y × ℝ) (timeVec y t))
    funext i
    fin_cases i
    rfl
  rw [e1, e2]
  exact s8_hasDerivAt_fun F hF y t

end Collar

end CollarSignatureOperator

section CollarDirac
open Set
open scoped Manifold ContDiff Topology

namespace Collar
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y]

/-- `D = σ(∂_t - B)` on `Ω⁺` of the product collar, degree-zero component:
`∂_t a₀ = (ι_{∂t} (Dφ)₁)|_t + (B_ev (a₀, a₂))₀`. -/
theorem collar_dirac_zero (h : SmoothRiemannianMetric (𝓡 3) Y) (o : ManifoldOrientation (𝓡 3) Y 3)
    {φ : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4}
    (hφ : φ ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h o)).plus)
    (y : Y) (t : ℝ) :
    HasDerivAt (fun s => slice s φ.1 y ![])
      (slice t (normal ((signatureComplex4 (productMetric h) (timeFirstOrientation h o)).dirac φ).2.1)
          y ![] +
        (evenSignatureOperator3 h o (slice t φ.1, slice t φ.2.2.1)).1 y ![]) t := by
  obtain ⟨a, b, c, e, f⟩ := φ
  obtain ⟨-, -, hC, -, -⟩ := (mem_signatureComplex4_plus _ _ a b c e f).mp hφ
  have key : slice t (normal ((signatureComplex4 (productMetric h)
        (timeFirstOrientation h o)).dirac (a, b, c, e, f)).2.1) +
      (evenSignatureOperator3 h o (slice t a, slice t c)).1 =
      slice t (normal (DifferentialForm.exteriorDerivative a)) := by
    rw [signatureComplex4_dirac_apply]
    dsimp only
    rw [normal_add, slice_add, metricCodifferentialTwoForm_apply, hC, normal_neg, slice_neg,
      slice_normal_hodgeStarThreeForm_product, slice_exteriorDerivative,
      evenSignatureOperator3_apply]
    dsimp only
    rw [neg_neg, add_neg_cancel_right]
  exact (hasDerivAt_slice_zero a y t).congr_deriv (congrArg (fun F => F y ![]) key).symm

/-- Degree-two component: `∂_t a₂ = (ι_{∂t} (Dφ)₃)|_t + (B_ev (a₀, a₂))₂`. -/
theorem collar_dirac_two (h : SmoothRiemannianMetric (𝓡 3) Y) (o : ManifoldOrientation (𝓡 3) Y 3)
    {φ : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4}
    (hφ : φ ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h o)).plus)
    (y : Y) (t : ℝ) (u : Fin 2 → TangentSpace (𝓡 3) y) :
    HasDerivAt (fun s => slice s φ.2.2.1 y u)
      (slice t (normal ((signatureComplex4 (productMetric h)
          (timeFirstOrientation h o)).dirac φ).2.2.2.1) y u +
        (evenSignatureOperator3 h o (slice t φ.1, slice t φ.2.2.1)).2 y u) t := by
  obtain ⟨a, b, c, e, f⟩ := φ
  obtain ⟨hA, -, hC, -, -⟩ := (mem_signatureComplex4_plus _ _ a b c e f).mp hφ
  have hA' : metricHodgeStarFourForm (productMetric h) (timeFirstOrientation h o) f = -a := by
    rw [← hA, neg_neg]
  have hn : slice t (normal c) = metricHodgeStar3Two h o (slice t c) := by
    conv_lhs => rw [← hC]
    exact slice_normal_hodgeStarTwoForm_product h o c t
  have key : slice t (normal ((signatureComplex4 (productMetric h)
        (timeFirstOrientation h o)).dirac (a, b, c, e, f)).2.2.2.1) +
      (evenSignatureOperator3 h o (slice t a, slice t c)).2 =
      slice t (normal (DifferentialForm.exteriorDerivative c)) +
        DifferentialForm.exteriorDerivative (slice t (normal c)) := by
    rw [signatureComplex4_dirac_apply]
    dsimp only
    rw [normal_add, slice_add, metricCodifferentialFourForm_apply, hA', s8_d_neg, map_neg,
      neg_neg, slice_normal_hodgeStarOneForm_product, slice_exteriorDerivative,
      evenSignatureOperator3_apply, hn]
    dsimp only
    abel
  exact (hasDerivAt_slice_apply c y t u).congr_deriv (congrArg (fun F => F y u) key).symm

/-- Degree-one component: `∂_t a₁ = (ι_{∂t} (Dφ)₂)|_t + (B_odd (a₁, -a₃))₁`. -/
theorem collar_dirac_one (h : SmoothRiemannianMetric (𝓡 3) Y) (o : ManifoldOrientation (𝓡 3) Y 3)
    {φ : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4}
    (hφ : φ ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h o)).plus)
    (y : Y) (t : ℝ) (u : Fin 1 → TangentSpace (𝓡 3) y) :
    HasDerivAt (fun s => slice s φ.2.1 y u)
      (slice t (normal ((signatureComplex4 (productMetric h)
          (timeFirstOrientation h o)).dirac φ).2.2.1) y u +
        (oddSignatureOperator3 h o (slice t φ.2.1, -slice t φ.2.2.2.1)).1 y u) t := by
  obtain ⟨a, b, c, e, f⟩ := φ
  obtain ⟨-, hB, -, hD, -⟩ := (mem_signatureComplex4_plus _ _ a b c e f).mp hφ
  have he : -slice t e = metricHodgeStar3Zero h o (slice t (normal b)) := by
    rw [← hD, slice_neg, neg_neg, slice_hodgeStarOneForm_product]
  have key : slice t (normal ((signatureComplex4 (productMetric h)
        (timeFirstOrientation h o)).dirac (a, b, c, e, f)).2.2.1) +
      (oddSignatureOperator3 h o (slice t b, -slice t e)).1 =
      slice t (normal (DifferentialForm.exteriorDerivative b)) +
        DifferentialForm.exteriorDerivative (slice t (normal b)) := by
    rw [signatureComplex4_dirac_apply]
    dsimp only
    rw [normal_add, slice_add, metricCodifferentialThreeForm_apply, hB, normal_neg, slice_neg,
      slice_normal_hodgeStarTwoForm_product, slice_exteriorDerivative,
      oddSignatureOperator3_apply, he, metricHodgeStar3Three_zero]
    dsimp only
    abel
  exact (hasDerivAt_slice_apply b y t u).congr_deriv (congrArg (fun F => F y u) key).symm

/-- Degree-three component: `∂_t (-a₃) = -(ι_{∂t} (Dφ)₄)|_t + (B_odd (a₁, -a₃))₃`. -/
theorem collar_dirac_three (h : SmoothRiemannianMetric (𝓡 3) Y)
    (o : ManifoldOrientation (𝓡 3) Y 3)
    {φ : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4}
    (hφ : φ ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h o)).plus)
    (y : Y) (t : ℝ) (u : Fin 3 → TangentSpace (𝓡 3) y) :
    HasDerivAt (fun s => (-slice s φ.2.2.2.1) y u)
      ((-slice t (normal ((signatureComplex4 (productMetric h)
          (timeFirstOrientation h o)).dirac φ).2.2.2.2)) y u +
        (oddSignatureOperator3 h o (slice t φ.2.1, -slice t φ.2.2.2.1)).2 y u) t := by
  obtain ⟨a, b, c, e, f⟩ := φ
  obtain ⟨-, -, -, hD, -⟩ := (mem_signatureComplex4_plus _ _ a b c e f).mp hφ
  have hn : slice t (normal e) = metricHodgeStar3One h o (slice t b) := by
    rw [← hD, normal_neg, slice_neg, slice_normal_hodgeStarOneForm_product, neg_neg]
  have key : -slice t (normal ((signatureComplex4 (productMetric h)
        (timeFirstOrientation h o)).dirac (a, b, c, e, f)).2.2.2.2) +
      (oddSignatureOperator3 h o (slice t b, -slice t e)).2 =
      -(slice t (normal (DifferentialForm.exteriorDerivative e)) +
        DifferentialForm.exteriorDerivative (slice t (normal e))) := by
    rw [signatureComplex4_dirac_apply, oddSignatureOperator3_apply, hn]
    dsimp only
    abel
  have hd := (hasDerivAt_slice_apply e y t u).neg
  have hfun : (fun s => (-slice s e) y u) = fun s => -(slice s e y u) := by
    funext s
    simp [DifferentialForm.neg_apply]
  rw [hfun]
  refine hd.congr_deriv ?_
  have hk := congrArg (fun F => F y u) key
  simp only [DifferentialForm.add_apply, DifferentialForm.neg_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, neg_one_smul] at hk
  simp only [DifferentialForm.neg_apply, ContinuousAlternatingMap.smul_apply, neg_one_smul]
  linarith

end Collar

end CollarDirac

section CollarIdentification
open Set
open scoped Manifold ContDiff Topology

namespace Collar
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

private theorem s9_slice_zero (t : ℝ) {k : ℕ} :
    slice t (0 : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k) = 0 := by
  apply ContMDiffSection.ext
  intro y
  refine ContinuousAlternatingMap.ext fun u => ?_
  rw [slice_apply_apply]
  rfl

private theorem s9_normal_zero {k : ℕ} :
    normal (0 : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) (k + 1)) = 0 := by
  apply ContMDiffSection.ext
  intro p
  refine ContinuousAlternatingMap.ext fun u => ?_
  rw [normal_apply]
  erw [ContinuousAlternatingMap.curryLeft_apply_apply]

/-- A function on the product is determined by its slices. -/
theorem eq_zero_of_slice_zero (f : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0)
    (hf : ∀ t, slice t f = 0) : f = 0 := by
  apply ContMDiffSection.ext
  rintro ⟨y, t⟩
  refine ContinuousAlternatingMap.ext fun v => ?_
  have hv : v = ![] := funext fun i => Fin.elim0 i
  have h := congrArg (fun F => F y ![]) (hf t)
  simp only [slice_apply_empty] at h
  rw [hv]
  exact h

private theorem s9_eq_zero {k : ℕ} (w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) (k + 1))
    (h1 : ∀ t, slice t w = 0) (h2 : ∀ t, slice t (normal w) = 0) : w = 0 :=
  eq_of_slice_normal w 0 (fun t => by rw [h1, s9_slice_zero])
    (fun t => by rw [h2, s9_normal_zero, s9_slice_zero])

variable [T2Space Y]

/-- **`Ω⁺` of the collar embeds in families in `Ω*(Y)`**: an element of `Ω⁺` whose tangential
slices `(a₀, a₁, a₂, a₃)` vanish for all `t` is zero. -/
theorem plus_eq_zero_of_slices (h : SmoothRiemannianMetric (𝓡 3) Y)
    (o : ManifoldOrientation (𝓡 3) Y 3)
    {φ : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4}
    (hφ : φ ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h o)).plus)
    (h0 : ∀ t, slice t φ.1 = 0) (h1 : ∀ t, slice t φ.2.1 = 0) (h2 : ∀ t, slice t φ.2.2.1 = 0)
    (h3 : ∀ t, slice t φ.2.2.2.1 = 0) : φ = 0 := by
  obtain ⟨a, b, c, e, f⟩ := φ
  obtain ⟨-, -, hC, hD, hE⟩ := (mem_signatureComplex4_plus _ _ a b c e f).mp hφ
  have ha : a = 0 := eq_zero_of_slice_zero a h0
  have hb : b = 0 := by
    refine s9_eq_zero b h1 fun t => ?_
    have he : -slice t e = metricHodgeStar3Zero h o (slice t (normal b)) := by
      rw [← hD, slice_neg, neg_neg, slice_hodgeStarOneForm_product]
    have := congrArg (metricHodgeStar3Three h o) he
    rw [metricHodgeStar3Three_zero, h3 t, neg_zero, map_zero] at this
    exact this.symm
  have hc : c = 0 := by
    refine s9_eq_zero c h2 fun t => ?_
    conv_lhs => rw [← hC]
    rw [slice_normal_hodgeStarTwoForm_product, h2 t, map_zero]
  have he : e = 0 := by
    refine s9_eq_zero e h3 fun t => ?_
    rw [← hD, normal_neg, slice_neg, slice_normal_hodgeStarOneForm_product, hb, s9_slice_zero,
      map_zero, neg_zero, neg_zero]
  have hf : f = 0 := by rw [← hE, ha, map_zero, neg_zero]
  simp only [ha, hb, hc, he, hf, Prod.mk_zero_zero]

/-- **`Ω⁻` of the collar embeds via normal parts**: an element of `Ω⁻` whose normal slices
`(n₀, n₁, n₂, n₃) = ((ι_{∂t} ψ₁)|_t, …, (ι_{∂t} ψ₄)|_t)` vanish for all `t` is zero. -/
theorem minus_eq_zero_of_normal_slices (h : SmoothRiemannianMetric (𝓡 3) Y)
    (o : ManifoldOrientation (𝓡 3) Y 3)
    {ψ : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4}
    (hψ : ψ ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h o)).minus)
    (h1 : ∀ t, slice t (normal ψ.2.1) = 0) (h2 : ∀ t, slice t (normal ψ.2.2.1) = 0)
    (h3 : ∀ t, slice t (normal ψ.2.2.2.1) = 0) (h4 : ∀ t, slice t (normal ψ.2.2.2.2) = 0) :
    ψ = 0 := by
  obtain ⟨a, b, c, e, f⟩ := ψ
  obtain ⟨hA, hB, hC, hD, -⟩ := (mem_signatureComplex4_minus _ _ a b c e f).mp hψ
  have hA' : a = metricHodgeStarFourForm (productMetric h) (timeFirstOrientation h o) f := by
    rw [← neg_neg a, ← hA, neg_neg]
  have hB' : b = -metricHodgeStarThreeForm (productMetric h) (timeFirstOrientation h o) e := by
    rw [hB, neg_neg]
  have hC' : c = -metricHodgeStarTwoForm (productMetric h) (timeFirstOrientation h o) c := by
    rw [hC, neg_neg]
  have hD' : e = metricHodgeStarOneForm (productMetric h) (timeFirstOrientation h o) b := by
    rw [← neg_neg e, ← hD, neg_neg]
  have ha : a = 0 := by
    refine eq_zero_of_slice_zero a fun t => ?_
    rw [hA', slice_hodgeStarFourForm_product, h4 t, map_zero]
  have hb : b = 0 := by
    refine s9_eq_zero b (fun t => ?_) h1
    rw [hB', slice_neg, slice_hodgeStarThreeForm_product, h3 t, map_zero, neg_zero]
  have hc : c = 0 := by
    refine s9_eq_zero c (fun t => ?_) h2
    rw [hC', slice_neg, slice_hodgeStarTwoForm_product, h2 t, map_zero, neg_zero]
  have he : e = 0 := by
    refine s9_eq_zero e (fun t => ?_) h3
    rw [hD', slice_hodgeStarOneForm_product, h1 t, map_zero]
  have hf : f = 0 := s9_eq_zero f (fun t => slice_eq_zero_of_four f t) h4
  simp only [ha, hb, hc, he, hf, Prod.mk_zero_zero]

end Collar

end CollarIdentification

end IndexTheory

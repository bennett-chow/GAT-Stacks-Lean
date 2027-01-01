import IndexTheory.Geometry.CollarSignatureOperator

/-!
# The square of the signature operator on collar modes

On a product collar, the signature operator maps the negative part of the signature complex to
the positive part, and on forms whose slices are `f(s) ξ` with `B ξ = λ ξ` its square acts by
`-f'' + λ² f`: the four-dimensional operator separates into `-∂_s² + B²` mode by mode.
-/
noncomputable section
open Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology

namespace IndexTheory

/-! ### `D` maps `Ω⁻` to `Ω⁺` -/

namespace StarComplex4.Data

variable {V₀ V₁ V₂ V₃ V₄ : Type*} [AddCommGroup V₀] [Module ℝ V₀] [AddCommGroup V₁] [Module ℝ V₁]
  [AddCommGroup V₂] [Module ℝ V₂] [AddCommGroup V₃] [Module ℝ V₃] [AddCommGroup V₄] [Module ℝ V₄]
  (C : Data V₀ V₁ V₂ V₃ V₄)

/-- The signature operator maps `Ω⁻` to `Ω⁺`. -/
theorem dirac_mem_plus {ψ : Total V₀ V₁ V₂ V₃ V₄} (h : ψ ∈ C.minus) : C.dirac ψ ∈ C.plus := by
  rw [mem_minus] at h
  rw [mem_plus]
  have := C.dirac_tau ψ
  rw [h, map_neg] at this
  exact (neg_inj.mp this).symm

end StarComplex4.Data

/-! ### The collar equation on `Ω⁻` (APS step A2.4, heat equation)

For `ψ ∈ Ω⁻` on the product collar, with slices `X = (a₀, a₁, a₂, -a₃)`, the analogue of
`collar_dirac_*` holds with the opposite sign of `B`: `∂_t X = ν(Dψ) - B X`. -/

namespace Collar

section CollarDiracMinus
open Set

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y]

omit [T2Space Y] in
private theorem pm_d_neg {k : ℕ} (w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k) :
    DifferentialForm.exteriorDerivative (-w) = -DifferentialForm.exteriorDerivative w :=
  (DifferentialForm.exteriorDerivativeLinearMap (IM := (𝓡 3).prod 𝓘(ℝ, ℝ)) (M := Y × ℝ) k).map_neg w

/-- `Ω⁻`, degree zero: `∂_t a₀ = (ι_{∂t} (Dψ)₁)|_t - (B_ev (a₀, a₂))₀`. -/
theorem collar_dirac_minus_zero (h : SmoothRiemannianMetric (𝓡 3) Y)
    (o : ManifoldOrientation (𝓡 3) Y 3)
    {ψ : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4}
    (hψ : ψ ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h o)).minus)
    (y : Y) (t : ℝ) :
    HasDerivAt (fun s => slice s ψ.1 y ![])
      (slice t (normal ((signatureComplex4 (productMetric h) (timeFirstOrientation h o)).dirac ψ).2.1)
          y ![] -
        (evenSignatureOperator3 h o (slice t ψ.1, slice t ψ.2.2.1)).1 y ![]) t := by
  obtain ⟨a, b, c, e, f⟩ := ψ
  obtain ⟨-, -, hC, -, -⟩ := (mem_signatureComplex4_minus _ _ a b c e f).mp hψ
  have key : slice t (normal ((signatureComplex4 (productMetric h)
        (timeFirstOrientation h o)).dirac (a, b, c, e, f)).2.1) -
      (evenSignatureOperator3 h o (slice t a, slice t c)).1 =
      slice t (normal (DifferentialForm.exteriorDerivative a)) := by
    rw [signatureComplex4_dirac_apply]
    dsimp only
    rw [normal_add, slice_add, metricCodifferentialTwoForm_apply, hC, pm_d_neg, map_neg, neg_neg,
      slice_normal_hodgeStarThreeForm_product, slice_exteriorDerivative,
      evenSignatureOperator3_apply]
    dsimp only
    rw [sub_neg_eq_add, neg_add_cancel_right]
  have hk := congrArg (fun F => F y ![]) key
  refine (hasDerivAt_slice_zero a y t).congr_deriv ?_
  rw [← hk]
  simp only [DifferentialForm.sub_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  ring

omit [T2Space Y] in
private theorem pm_dY_neg {k : ℕ} (w : DifferentialForm (𝓡 3) Y k) :
    DifferentialForm.exteriorDerivative (-w) = -DifferentialForm.exteriorDerivative w :=
  (DifferentialForm.exteriorDerivativeLinearMap (IM := 𝓡 3) (M := Y) k).map_neg w

/-- `Ω⁻`, degree two: `∂_t a₂ = (ι_{∂t} (Dψ)₃)|_t - (B_ev (a₀, a₂))₂`. -/
theorem collar_dirac_minus_two (h : SmoothRiemannianMetric (𝓡 3) Y)
    (o : ManifoldOrientation (𝓡 3) Y 3)
    {ψ : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4}
    (hψ : ψ ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h o)).minus)
    (y : Y) (t : ℝ) (u : Fin 2 → TangentSpace (𝓡 3) y) :
    HasDerivAt (fun s => slice s ψ.2.2.1 y u)
      (slice t (normal ((signatureComplex4 (productMetric h)
          (timeFirstOrientation h o)).dirac ψ).2.2.2.1) y u -
        (evenSignatureOperator3 h o (slice t ψ.1, slice t ψ.2.2.1)).2 y u) t := by
  obtain ⟨a, b, c, e, f⟩ := ψ
  obtain ⟨hA, -, hC, -, -⟩ := (mem_signatureComplex4_minus _ _ a b c e f).mp hψ
  have hA' : metricHodgeStarFourForm (productMetric h) (timeFirstOrientation h o) f = a :=
    neg_inj.mp hA
  have hn : slice t (normal c) = -metricHodgeStar3Two h o (slice t c) := by
    have hc : c = -metricHodgeStarTwoForm (productMetric h) (timeFirstOrientation h o) c := by
      rw [hC, neg_neg]
    conv_lhs => rw [hc]
    rw [normal_neg, slice_neg, slice_normal_hodgeStarTwoForm_product]
  have key : slice t (normal ((signatureComplex4 (productMetric h)
        (timeFirstOrientation h o)).dirac (a, b, c, e, f)).2.2.2.1) -
      (evenSignatureOperator3 h o (slice t a, slice t c)).2 =
      slice t (normal (DifferentialForm.exteriorDerivative c)) +
        DifferentialForm.exteriorDerivative (slice t (normal c)) := by
    rw [signatureComplex4_dirac_apply]
    dsimp only
    rw [normal_add, slice_add, metricCodifferentialFourForm_apply, hA', normal_neg, slice_neg,
      slice_normal_hodgeStarOneForm_product, slice_exteriorDerivative,
      evenSignatureOperator3_apply, hn, pm_dY_neg]
    dsimp only
    abel
  have hk := congrArg (fun F => F y u) key
  refine (hasDerivAt_slice_apply c y t u).congr_deriv ?_
  simp only [DifferentialForm.sub_apply, DifferentialForm.add_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul] at hk ⊢
  linarith

/-- `Ω⁻`, degree one: `∂_t a₁ = (ι_{∂t} (Dψ)₂)|_t - (B_odd (a₁, -a₃))₁`. -/
theorem collar_dirac_minus_one (h : SmoothRiemannianMetric (𝓡 3) Y)
    (o : ManifoldOrientation (𝓡 3) Y 3)
    {ψ : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4}
    (hψ : ψ ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h o)).minus)
    (y : Y) (t : ℝ) (u : Fin 1 → TangentSpace (𝓡 3) y) :
    HasDerivAt (fun s => slice s ψ.2.1 y u)
      (slice t (normal ((signatureComplex4 (productMetric h)
          (timeFirstOrientation h o)).dirac ψ).2.2.1) y u -
        (oddSignatureOperator3 h o (slice t ψ.2.1, -slice t ψ.2.2.2.1)).1 y u) t := by
  obtain ⟨a, b, c, e, f⟩ := ψ
  obtain ⟨-, hB, -, hD, -⟩ := (mem_signatureComplex4_minus _ _ a b c e f).mp hψ
  have hD' : metricHodgeStarOneForm (productMetric h) (timeFirstOrientation h o) b = e :=
    neg_inj.mp hD
  have he : -slice t e = -metricHodgeStar3Zero h o (slice t (normal b)) := by
    rw [← hD', slice_hodgeStarOneForm_product]
  have key : slice t (normal ((signatureComplex4 (productMetric h)
        (timeFirstOrientation h o)).dirac (a, b, c, e, f)).2.2.1) -
      (oddSignatureOperator3 h o (slice t b, -slice t e)).1 =
      slice t (normal (DifferentialForm.exteriorDerivative b)) +
        DifferentialForm.exteriorDerivative (slice t (normal b)) := by
    rw [signatureComplex4_dirac_apply]
    dsimp only
    rw [normal_add, slice_add, metricCodifferentialThreeForm_apply, hB, pm_d_neg, map_neg, neg_neg,
      slice_normal_hodgeStarTwoForm_product, slice_exteriorDerivative,
      oddSignatureOperator3_apply, he, map_neg, metricHodgeStar3Three_zero, pm_dY_neg]
    dsimp only
    abel
  have hk := congrArg (fun F => F y u) key
  refine (hasDerivAt_slice_apply b y t u).congr_deriv ?_
  simp only [DifferentialForm.sub_apply, DifferentialForm.add_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul] at hk ⊢
  linarith

/-- `Ω⁻`, degree three: `∂_t (-a₃) = -(ι_{∂t} (Dψ)₄)|_t - (B_odd (a₁, -a₃))₃`. -/
theorem collar_dirac_minus_three (h : SmoothRiemannianMetric (𝓡 3) Y)
    (o : ManifoldOrientation (𝓡 3) Y 3)
    {ψ : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4}
    (hψ : ψ ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h o)).minus)
    (y : Y) (t : ℝ) (u : Fin 3 → TangentSpace (𝓡 3) y) :
    HasDerivAt (fun s => (-slice s ψ.2.2.2.1) y u)
      ((-slice t (normal ((signatureComplex4 (productMetric h)
          (timeFirstOrientation h o)).dirac ψ).2.2.2.2)) y u -
        (oddSignatureOperator3 h o (slice t ψ.2.1, -slice t ψ.2.2.2.1)).2 y u) t := by
  obtain ⟨a, b, c, e, f⟩ := ψ
  obtain ⟨-, -, -, hD, -⟩ := (mem_signatureComplex4_minus _ _ a b c e f).mp hψ
  have hD' : metricHodgeStarOneForm (productMetric h) (timeFirstOrientation h o) b = e :=
    neg_inj.mp hD
  have hn : slice t (normal e) = -metricHodgeStar3One h o (slice t b) := by
    rw [← hD', slice_normal_hodgeStarOneForm_product]
  have key : -slice t (normal ((signatureComplex4 (productMetric h)
        (timeFirstOrientation h o)).dirac (a, b, c, e, f)).2.2.2.2) -
      (oddSignatureOperator3 h o (slice t b, -slice t e)).2 =
      -(slice t (normal (DifferentialForm.exteriorDerivative e)) +
        DifferentialForm.exteriorDerivative (slice t (normal e))) := by
    rw [signatureComplex4_dirac_apply, oddSignatureOperator3_apply, hn, pm_dY_neg]
    dsimp only
    abel
  have hd := (hasDerivAt_slice_apply e y t u).neg
  have hfun : (fun s => (-slice s e) y u) = fun s => -(slice s e y u) := by
    funext s
    simp [DifferentialForm.neg_apply]
  rw [hfun]
  refine hd.congr_deriv ?_
  have hk := congrArg (fun F => F y u) key
  simp only [DifferentialForm.add_apply, DifferentialForm.neg_apply, DifferentialForm.sub_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul] at hk
  simp only [DifferentialForm.neg_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  linarith

end CollarDiracMinus

end Collar

/-! ### `D²` on a collar mode (APS step A2.4, heat equation)

For a form tuple `φ ∈ Ω⁺` on the product collar whose tangential slices are `f(s) ξ` with `ξ` an
eigenform of `B = B_ev ⊕ B_odd` (eigenvalue `λ`), the slices of `D²φ` are `(-f'' + λ² f)(s) ξ`. -/

namespace Collar

section CollarDiracSquare
open Set

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y]

/-- The tangential slices `(a₀, a₁, a₂, -a₃)` of a form tuple on the collar are `f(s) ξ`. -/
def SlicesMode (φ : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4) (f : ℝ → ℝ)
    (ξ : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 1 × DifferentialForm (𝓡 3) Y 2 ×
      DifferentialForm (𝓡 3) Y 3) : Prop :=
  ∀ s, slice s φ.1 = f s • ξ.1 ∧ slice s φ.2.1 = f s • ξ.2.1 ∧ slice s φ.2.2.1 = f s • ξ.2.2.1 ∧
    -slice s φ.2.2.2.1 = f s • ξ.2.2.2

/-- The normal slices `(n₀, n₁, n₂, -n₃)`, `nₖ = (ι_{∂t} ψₖ₊₁)|_s`, of a form tuple are `g(s) η`. -/
def NormalsMode (ψ : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4) (g : ℝ → ℝ)
    (η : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 1 × DifferentialForm (𝓡 3) Y 2 ×
      DifferentialForm (𝓡 3) Y 3) : Prop :=
  ∀ s, slice s (normal ψ.2.1) = g s • η.1 ∧ slice s (normal ψ.2.2.1) = g s • η.2.1 ∧
    slice s (normal ψ.2.2.2.1) = g s • η.2.2.1 ∧ -slice s (normal ψ.2.2.2.2) = g s • η.2.2.2

/-- `ξ = (ξ₀, ξ₁, ξ₂, ξ₃)` is an eigenform of `B = B_ev ⊕ B_odd`, `B_ev (ξ₀, ξ₂) = λ (ξ₀, ξ₂)`,
`B_odd (ξ₁, ξ₃) = λ (ξ₁, ξ₃)`. -/
def IsBEigen (h : SmoothRiemannianMetric (𝓡 3) Y) (o : ManifoldOrientation (𝓡 3) Y 3)
    (ξ : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 1 × DifferentialForm (𝓡 3) Y 2 ×
      DifferentialForm (𝓡 3) Y 3) (lam : ℝ) : Prop :=
  evenSignatureOperator3 h o (ξ.1, ξ.2.2.1) = lam • (ξ.1, ξ.2.2.1) ∧
    oddSignatureOperator3 h o (ξ.2.1, ξ.2.2.2) = lam • (ξ.2.1, ξ.2.2.2)

/-- The degree-reversing star `(ξ₀, ξ₁, ξ₂, ξ₃) ↦ (⋆ξ₃, ⋆ξ₂, ⋆ξ₁, ⋆ξ₀)` on `Ω*(Y)`. -/
def starSwap (h : SmoothRiemannianMetric (𝓡 3) Y) (o : ManifoldOrientation (𝓡 3) Y 3)
    (ξ : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 1 × DifferentialForm (𝓡 3) Y 2 ×
      DifferentialForm (𝓡 3) Y 3) :
    DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 1 × DifferentialForm (𝓡 3) Y 2 ×
      DifferentialForm (𝓡 3) Y 3 :=
  (metricHodgeStar3Three h o ξ.2.2.2, metricHodgeStar3Two h o ξ.2.2.1, metricHodgeStar3One h o ξ.2.1,
    metricHodgeStar3Zero h o ξ.1)

omit [T2Space Y] in
theorem starSwap_starSwap (h : SmoothRiemannianMetric (𝓡 3) Y) (o : ManifoldOrientation (𝓡 3) Y 3)
    (ξ : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 1 × DifferentialForm (𝓡 3) Y 2 ×
      DifferentialForm (𝓡 3) Y 3) : starSwap h o (starSwap h o ξ) = ξ := by
  obtain ⟨a, b, c, e⟩ := ξ
  simp only [starSwap, metricHodgeStar3Three_zero, metricHodgeStar3Two_one, metricHodgeStar3One_two,
    metricHodgeStar3Zero_three]

omit [T2Space Y] in
/-- `starSwap` preserves eigenforms of `B` (it is `S⁻¹ ⊕ S` with `S` the even–odd star). -/
theorem isBEigen_starSwap {h : SmoothRiemannianMetric (𝓡 3) Y} {o : ManifoldOrientation (𝓡 3) Y 3}
    {ξ : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 1 × DifferentialForm (𝓡 3) Y 2 ×
      DifferentialForm (𝓡 3) Y 3} {lam : ℝ} (hξ : IsBEigen h o ξ lam) :
    IsBEigen h o (starSwap h o ξ) lam := by
  obtain ⟨a, b, c, e⟩ := ξ
  obtain ⟨hev, hodd⟩ := hξ
  refine ⟨?_, ?_⟩
  · have hs : ((starSwap h o (a, b, c, e)).1, (starSwap h o (a, b, c, e)).2.2.1) =
        (evenOddStar h o).symm (b, e) := by
      rw [evenOddStar_symm_apply]; rfl
    have key := oddSignatureOperator3_evenOddStar h o ((evenOddStar h o).symm (b, e))
    rw [LinearEquiv.apply_symm_apply] at key
    rw [hs, (evenOddStar h o).eq_symm_apply.mpr key.symm]
    change (evenOddStar h o).symm (oddSignatureOperator3 h o (b, e)) = _
    rw [hodd, map_smul]
  · have hs : ((starSwap h o (a, b, c, e)).2.1, (starSwap h o (a, b, c, e)).2.2.2) =
        evenOddStar h o (a, c) := by
      rw [evenOddStar_apply]; rfl
    rw [hs, oddSignatureOperator3_evenOddStar]
    change evenOddStar h o (evenSignatureOperator3 h o (a, c)) = _
    rw [hev, map_smul]

omit [T2Space Y] in
private theorem mode_deriv_add {k : ℕ} {G : ℝ → DifferentialForm (𝓡 3) Y k}
    {ξ N R : DifferentialForm (𝓡 3) Y k} {g : ℝ → ℝ} {g' r t : ℝ} (hG : ∀ s, G s = g s • ξ)
    (hg : HasDerivAt g g' t) (hR : R = r • ξ)
    (hd : ∀ y u, HasDerivAt (fun s => G s y u) (N y u + R y u) t) : N = (g' - r) • ξ := by
  apply ContMDiffSection.ext
  intro y
  refine ContinuousAlternatingMap.ext fun u => ?_
  have h1 : HasDerivAt (fun s => G s y u) (g' * ξ y u) t := by
    have e : (fun s => G s y u) = fun s => g s * ξ y u := by
      funext s
      rw [hG]
      rfl
    rw [e]
    exact hg.mul_const _
  have h2 := (hd y u).unique h1
  rw [hR] at h2
  change N y u = (g' - r) * ξ y u
  change N y u + r * ξ y u = g' * ξ y u at h2
  linarith

omit [T2Space Y] in
private theorem mode_deriv_sub {k : ℕ} {G : ℝ → DifferentialForm (𝓡 3) Y k}
    {ξ N R : DifferentialForm (𝓡 3) Y k} {g : ℝ → ℝ} {g' r t : ℝ} (hG : ∀ s, G s = g s • ξ)
    (hg : HasDerivAt g g' t) (hR : R = r • ξ)
    (hd : ∀ y u, HasDerivAt (fun s => G s y u) (N y u - R y u) t) : N = (g' + r) • ξ := by
  have := mode_deriv_add (N := N) (R := -R) (r := -r) hG hg (by rw [hR, neg_smul]) fun y u => by
    have e : N y u + (-R) y u = N y u - R y u := by
      simp only [DifferentialForm.neg_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      ring
    rw [e]
    exact hd y u
  rw [this, sub_neg_eq_add]

/-- **Collar equation on a mode, `Ω⁺`**: if `φ ∈ Ω⁺` has slices `f(s) ξ` with `Bξ = λξ`, then
`Dφ` has normal slices `(f' - λ f)(s) ξ`. -/
theorem normalsMode_dirac_plus (h : SmoothRiemannianMetric (𝓡 3) Y)
    (o : ManifoldOrientation (𝓡 3) Y 3)
    {φ : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4}
    (hφ : φ ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h o)).plus)
    {ξ : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 1 × DifferentialForm (𝓡 3) Y 2 ×
      DifferentialForm (𝓡 3) Y 3} {lam : ℝ} (hξ : IsBEigen h o ξ lam) {f f' : ℝ → ℝ}
    (hf : ∀ s, HasDerivAt f (f' s) s) (hφf : SlicesMode φ f ξ) :
    NormalsMode ((signatureComplex4 (productMetric h) (timeFirstOrientation h o)).dirac φ)
      (fun s => f' s - lam * f s) ξ := by
  intro t
  obtain ⟨h0, h1, h2, h3⟩ := hφf t
  have hBe : evenSignatureOperator3 h o (slice t φ.1, slice t φ.2.2.1) =
      (lam * f t) • (ξ.1, ξ.2.2.1) := by
    rw [h0, h2, ← Prod.smul_mk, map_smul, hξ.1, smul_smul, mul_comm]
  have hBo : oddSignatureOperator3 h o (slice t φ.2.1, -slice t φ.2.2.2.1) =
      (lam * f t) • (ξ.2.1, ξ.2.2.2) := by
    rw [h1, h3, ← Prod.smul_mk, map_smul, hξ.2, smul_smul, mul_comm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine mode_deriv_add (G := fun s => slice s φ.1)
      (R := (evenSignatureOperator3 h o (slice t φ.1, slice t φ.2.2.1)).1) (fun s => (hφf s).1) (hf t)
      (by rw [hBe]; rfl) fun y u => ?_
    obtain rfl : u = ![] := Subsingleton.elim _ _
    exact collar_dirac_zero h o hφ y t
  · exact mode_deriv_add (G := fun s => slice s φ.2.1) (fun s => (hφf s).2.1) (hf t)
      (by rw [hBo]; rfl) fun y u => collar_dirac_one h o hφ y t u
  · exact mode_deriv_add (G := fun s => slice s φ.2.2.1) (fun s => (hφf s).2.2.1) (hf t)
      (by rw [hBe]; rfl) fun y u => collar_dirac_two h o hφ y t u
  · exact mode_deriv_add (G := fun s => -slice s φ.2.2.2.1) (fun s => (hφf s).2.2.2) (hf t)
      (by rw [hBo]; rfl) fun y u => collar_dirac_three h o hφ y t u

/-- **Collar equation on a mode, `Ω⁻`**: if `ψ ∈ Ω⁻` has slices `g(s) η` with `Bη = λη`, then
`Dψ` has normal slices `(g' + λ g)(s) η`. -/
theorem normalsMode_dirac_minus (h : SmoothRiemannianMetric (𝓡 3) Y)
    (o : ManifoldOrientation (𝓡 3) Y 3)
    {ψ : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4}
    (hψ : ψ ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h o)).minus)
    {η : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 1 × DifferentialForm (𝓡 3) Y 2 ×
      DifferentialForm (𝓡 3) Y 3} {lam : ℝ} (hη : IsBEigen h o η lam) {g g' : ℝ → ℝ}
    (hg : ∀ s, HasDerivAt g (g' s) s) (hψg : SlicesMode ψ g η) :
    NormalsMode ((signatureComplex4 (productMetric h) (timeFirstOrientation h o)).dirac ψ)
      (fun s => g' s + lam * g s) η := by
  intro t
  obtain ⟨h0, h1, h2, h3⟩ := hψg t
  have hBe : evenSignatureOperator3 h o (slice t ψ.1, slice t ψ.2.2.1) =
      (lam * g t) • (η.1, η.2.2.1) := by
    rw [h0, h2, ← Prod.smul_mk, map_smul, hη.1, smul_smul, mul_comm]
  have hBo : oddSignatureOperator3 h o (slice t ψ.2.1, -slice t ψ.2.2.2.1) =
      (lam * g t) • (η.2.1, η.2.2.2) := by
    rw [h1, h3, ← Prod.smul_mk, map_smul, hη.2, smul_smul, mul_comm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine mode_deriv_sub (G := fun s => slice s ψ.1)
      (R := (evenSignatureOperator3 h o (slice t ψ.1, slice t ψ.2.2.1)).1) (fun s => (hψg s).1) (hg t)
      (by rw [hBe]; rfl) fun y u => ?_
    obtain rfl : u = ![] := Subsingleton.elim _ _
    exact collar_dirac_minus_zero h o hψ y t
  · exact mode_deriv_sub (G := fun s => slice s ψ.2.1) (fun s => (hψg s).2.1) (hg t)
      (by rw [hBo]; rfl) fun y u => collar_dirac_minus_one h o hψ y t u
  · exact mode_deriv_sub (G := fun s => slice s ψ.2.2.1) (fun s => (hψg s).2.2.1) (hg t)
      (by rw [hBe]; rfl) fun y u => collar_dirac_minus_two h o hψ y t u
  · exact mode_deriv_sub (G := fun s => -slice s ψ.2.2.2.1) (fun s => (hψg s).2.2.2) (hg t)
      (by rw [hBo]; rfl) fun y u => collar_dirac_minus_three h o hψ y t u

end CollarDiracSquare

end Collar

namespace Collar

section CollarDiracSquare2
open Set

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y]

/-- On `Ω⁻` of the product collar the slices are the degree-reversed stars of the normal slices:
normal slices `g(s) η` give slices `-g(s) ⋆η`. -/
theorem slicesMode_of_minus (h : SmoothRiemannianMetric (𝓡 3) Y)
    (o : ManifoldOrientation (𝓡 3) Y 3)
    {ψ : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4}
    (hψ : ψ ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h o)).minus)
    {η : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 1 × DifferentialForm (𝓡 3) Y 2 ×
      DifferentialForm (𝓡 3) Y 3} {g : ℝ → ℝ} (hg : NormalsMode ψ g η) :
    SlicesMode ψ (fun s => -g s) (starSwap h o η) := by
  obtain ⟨a, b, c, e, f⟩ := ψ
  obtain ⟨hA, hB, hC, hD, -⟩ := (mem_signatureComplex4_minus _ _ a b c e f).mp hψ
  intro s
  obtain ⟨n0, n1, n2, n3⟩ := hg s
  refine ⟨?_, ?_, ?_, ?_⟩
  · show slice s a = (-g s) • metricHodgeStar3Three h o η.2.2.2
    have hA' : a = metricHodgeStarFourForm (productMetric h) (timeFirstOrientation h o) f := by
      rw [← neg_neg a, ← hA, neg_neg]
    have hn : slice s (normal f) = -(g s • η.2.2.2) := by
      rw [← n3, neg_neg]
    rw [hA', slice_hodgeStarFourForm_product, hn, map_neg, map_smul, neg_smul]
  · show slice s b = (-g s) • metricHodgeStar3Two h o η.2.2.1
    have hB' : b = -metricHodgeStarThreeForm (productMetric h) (timeFirstOrientation h o) e := by
      rw [hB, neg_neg]
    rw [hB', slice_neg, slice_hodgeStarThreeForm_product, n2, map_smul, neg_smul]
  · show slice s c = (-g s) • metricHodgeStar3One h o η.2.1
    have hC' : c = -metricHodgeStarTwoForm (productMetric h) (timeFirstOrientation h o) c := by
      rw [hC, neg_neg]
    rw [hC', slice_neg, slice_hodgeStarTwoForm_product, n1, map_smul, neg_smul]
  · show -slice s e = (-g s) • metricHodgeStar3Zero h o η.1
    have hD' : e = metricHodgeStarOneForm (productMetric h) (timeFirstOrientation h o) b := by
      rw [← neg_neg e, ← hD, neg_neg]
    rw [hD', slice_hodgeStarOneForm_product, n0, map_smul, neg_smul]

/-- On `Ω⁺` of the product collar the slices are the degree-reversed stars of the normal slices:
normal slices `g(s) η` give slices `g(s) ⋆η`. -/
theorem slicesMode_of_plus (h : SmoothRiemannianMetric (𝓡 3) Y)
    (o : ManifoldOrientation (𝓡 3) Y 3)
    {φ : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4}
    (hφ : φ ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h o)).plus)
    {η : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 1 × DifferentialForm (𝓡 3) Y 2 ×
      DifferentialForm (𝓡 3) Y 3} {g : ℝ → ℝ} (hg : NormalsMode φ g η) :
    SlicesMode φ g (starSwap h o η) := by
  obtain ⟨a, b, c, e, f⟩ := φ
  obtain ⟨hA, hB, hC, hD, -⟩ := (mem_signatureComplex4_plus _ _ a b c e f).mp hφ
  intro s
  obtain ⟨n0, n1, n2, n3⟩ := hg s
  refine ⟨?_, ?_, ?_, ?_⟩
  · show slice s a = g s • metricHodgeStar3Three h o η.2.2.2
    have hn : slice s (normal f) = -(g s • η.2.2.2) := by
      rw [← n3, neg_neg]
    rw [← hA, slice_neg, slice_hodgeStarFourForm_product, hn, map_neg, neg_neg, map_smul]
  · show slice s b = g s • metricHodgeStar3Two h o η.2.2.1
    rw [← hB, slice_hodgeStarThreeForm_product, n2, map_smul]
  · show slice s c = g s • metricHodgeStar3One h o η.2.1
    rw [← hC, slice_hodgeStarTwoForm_product, n1, map_smul]
  · show -slice s e = g s • metricHodgeStar3Zero h o η.1
    rw [← hD, slice_neg, neg_neg, slice_hodgeStarOneForm_product, n0, map_smul]

/-- **`D² = -∂_s² + B²` on a collar mode.** If `φ ∈ Ω⁺` on the product collar has tangential
slices `f(s) ξ` with `Bξ = λξ` (`B = B_ev ⊕ B_odd`) and `f` is twice differentiable, then `D²φ`
has tangential slices `(-f'' + λ² f)(s) ξ`. -/
theorem slicesMode_dirac_dirac (h : SmoothRiemannianMetric (𝓡 3) Y)
    (o : ManifoldOrientation (𝓡 3) Y 3)
    {φ : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4}
    (hφ : φ ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h o)).plus)
    {ξ : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 1 × DifferentialForm (𝓡 3) Y 2 ×
      DifferentialForm (𝓡 3) Y 3} {lam : ℝ} (hξ : IsBEigen h o ξ lam) {f f' f'' : ℝ → ℝ}
    (hf : ∀ s, HasDerivAt f (f' s) s) (hf' : ∀ s, HasDerivAt f' (f'' s) s)
    (hφf : SlicesMode φ f ξ) :
    SlicesMode ((signatureComplex4 (productMetric h) (timeFirstOrientation h o)).dirac
      ((signatureComplex4 (productMetric h) (timeFirstOrientation h o)).dirac φ))
      (fun s => -f'' s + lam ^ 2 * f s) ξ := by
  set C := signatureComplex4 (productMetric h) (timeFirstOrientation h o)
  have hψ : C.dirac φ ∈ C.minus := C.dirac_mem_minus hφ
  have n1 := normalsMode_dirac_plus h o hφ hξ hf hφf
  have s1 := slicesMode_of_minus h o hψ n1
  have hg : ∀ s, HasDerivAt (fun s => -(f' s - lam * f s)) (-(f'' s - lam * f' s)) s :=
    fun s => (((hf' s).sub ((hf s).const_mul lam))).neg
  have n2 := normalsMode_dirac_minus h o hψ (isBEigen_starSwap hξ) hg s1
  have s2 := slicesMode_of_plus h o (C.dirac_mem_plus hψ) n2
  rw [starSwap_starSwap] at s2
  intro s
  have e : -(f'' s - lam * f' s) + lam * -(f' s - lam * f s) = -f'' s + lam ^ 2 * f s := by ring
  have := s2 s
  simp only [e] at this
  exact this

/-- Elements of `Ω⁺` of the product collar with the same mode slices `g(s) ξ` coincide. -/
theorem eq_of_slicesMode (h : SmoothRiemannianMetric (𝓡 3) Y)
    (o : ManifoldOrientation (𝓡 3) Y 3)
    {φ₁ φ₂ : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4}
    (h₁ : φ₁ ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h o)).plus)
    (h₂ : φ₂ ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h o)).plus)
    {ξ : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 1 × DifferentialForm (𝓡 3) Y 2 ×
      DifferentialForm (𝓡 3) Y 3} {g : ℝ → ℝ} (hg₁ : SlicesMode φ₁ g ξ)
    (hg₂ : SlicesMode φ₂ g ξ) : φ₁ = φ₂ := by
  have hsub : ∀ s {k : ℕ} (w v : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k),
      slice s (w - v) = slice s w - slice s v := fun s k w v => by
    rw [sub_eq_add_neg, slice_add, slice_neg, ← sub_eq_add_neg]
  rw [← sub_eq_zero]
  refine plus_eq_zero_of_slices h o (Submodule.sub_mem _ h₁ h₂) (fun s => ?_) (fun s => ?_)
    (fun s => ?_) (fun s => ?_)
  · show slice s (φ₁.1 - φ₂.1) = 0
    rw [hsub, (hg₁ s).1, (hg₂ s).1, sub_self]
  · show slice s (φ₁.2.1 - φ₂.2.1) = 0
    rw [hsub, (hg₁ s).2.1, (hg₂ s).2.1, sub_self]
  · show slice s (φ₁.2.2.1 - φ₂.2.2.1) = 0
    rw [hsub, (hg₁ s).2.2.1, (hg₂ s).2.2.1, sub_self]
  · show slice s (φ₁.2.2.2.1 - φ₂.2.2.2.1) = 0
    rw [hsub, ← neg_eq_zero, neg_sub, ← neg_sub_neg, (hg₁ s).2.2.2, (hg₂ s).2.2.2, sub_self]

end CollarDiracSquare2

end Collar

end IndexTheory

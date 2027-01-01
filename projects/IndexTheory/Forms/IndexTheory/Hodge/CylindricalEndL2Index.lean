import IndexTheory.Hodge.CylindricalEndL2Layer
import IndexTheory.Geometry.SignatureComplex4
import IndexTheory.Integration.FormalAdjointTwoForm
import IndexTheory.Algebra.OneThreeWedge
import IndexTheory.Geometry.OddSignatureOperator3

/-!
# The `L²` index of the signature operator on a manifold with a cylindrical end (T1, Hodge half)

* Pointwise algebra: `wedge_one_one_apply` and friends; `metricExteriorInnerAt_wedge_one_one_le`
  (Lagrange: `|ξ ∧ η|² ≤ |ξ|² |η|²` in dimension four).
* `metricFormL2Inner_d_zero_of_isCompact`, `metricFormL2Inner_d_one_of_isCompact`: Green's formula
  `⟨dα, β⟩ = ⟨α, δβ⟩` for compactly supported `α` (functions, one-forms); Leibniz rules for a
  function times a form.
* Cut-off estimates on a cylindrical end (`ψ_T = endCutoff T`, `|dψ_T| ≤ M`, `norm_d_endCutoff_le`):
  `integral_cutoff_sq_d_zero_le`, `integral_cutoff_sq_d_one_le`, `eq_zero_of_cutoff_bound`; hence
  (Gaffney) `d_eq_zero_of_codiff_d_zero`, `d_eq_zero_of_codiff_d_one`: an `L²` function (one-form)
  with `δd = 0` is closed.
* `CylindricalEnd.dirac_eq_zero_iff`: for smooth forms with `L²` components of degree `0, 1, 4`,
  `Dφ = 0` (`D = d + δ`, `signatureComplex4`) iff every component is closed and coclosed.
* `l2DiracKernelPlus`, `l2DiracKernelMinus` (`L²` kernels of `D` on `Ω^±`);
  `l2DiracKernelPlusEquiv`/`MinusEquiv`: `ker_{L²} D^± ≅ (L² harmonic functions × L² harmonic
  one-forms) × L² harmonic (anti-)self-dual two-forms`; `l2DiracIndex_eq`: the `L²` index is the
  signature of the `L²` wedge pairing.
* `CylindricalEnd.boundarySig_eq_l2DiracIndex`: on `int K`, `boundarySignature = L²` index of `D⁺`,
  given `WeakHarmonicTwoFormsSmooth` and finite-dimensionality of `L²` harmonic functions and
  one-forms (both stated as hypotheses).
-/

noncomputable section

open Set Function Filter Manifold DifferentialGeometry MeasureTheory
open scoped Manifold ContDiff Topology BigOperators

namespace IndexTheory

section WedgeAlgebra

open ContinuousAlternatingMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem t1_sum_perm_succ {n : ℕ} (f : Equiv.Perm (Fin (n + 1)) → ℝ) :
    ∑ σ, f σ = ∑ i : Fin (n + 1), ∑ τ : Equiv.Perm (Fin n),
      f (Equiv.Perm.decomposeFin.symm (i, τ)) := by
  rw [Finset.univ_perm_fin_succ, Finset.sum_map, Fintype.sum_prod_type]
  rfl

private theorem t1_tensorProduct_one_one
    (α β : V [⋀^Fin 1]→L[ℝ] ℝ) (v : Fin 2 → V) :
    tensorProductMap α β (ContinuousLinearMap.mul ℝ ℝ) v = α ![v 0] * β ![v 1] := by
  rw [tensorProductMap_apply, ContinuousLinearMap.mul_apply']
  congr 1
  · congr 1
    funext i
    fin_cases i
    rfl
  · congr 1
    funext i
    fin_cases i
    rfl

/-- The coordinate formula for the wedge of two one-forms. -/
theorem wedge_one_one_apply (α β : V [⋀^Fin 1]→L[ℝ] ℝ) (e : Fin 2 → V) :
    wedgeProduct α β (ContinuousLinearMap.mul ℝ ℝ) e =
      α ![e 0] * β ![e 1] - α ![e 1] * β ![e 0] := by
  rw [wedge_product_eq_alternatization, MultilinearMap.alternatization_apply]
  simp_rw [MultilinearMap.domDomCongr_apply, ContinuousMultilinearMap.coe_coe,
    t1_tensorProduct_one_one]
  simp only [t1_sum_perm_succ]
  simp [Fin.sum_univ_succ, Equiv.Perm.decomposeFin.symm_sign,
    Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.swap_apply_def]
  ring

private theorem t1_tensorProduct_zero_zero
    (α : V [⋀^Fin 0]→L[ℝ] ℝ) (β : V [⋀^Fin 0]→L[ℝ] ℝ) (v : Fin 0 → V) :
    tensorProductMap α β (ContinuousLinearMap.mul ℝ ℝ) v = α ![] * β v := by
  rw [tensorProductMap_apply, ContinuousLinearMap.mul_apply']
  congr 1
  · congr 1
    funext i
    exact Fin.elim0 i
  · congr 1
    funext i
    exact Fin.elim0 i

private theorem t1_tensorProduct_zero_one
    (α : V [⋀^Fin 0]→L[ℝ] ℝ) (β : V [⋀^Fin 1]→L[ℝ] ℝ) (v : Fin 1 → V) :
    tensorProductMap α β (ContinuousLinearMap.mul ℝ ℝ) v = α ![] * β v := by
  rw [tensorProductMap_apply, ContinuousLinearMap.mul_apply']
  congr 1
  · congr 1
    funext i
    exact Fin.elim0 i
  · congr 1
    funext i
    fin_cases i
    rfl

private theorem t1_tensorProduct_zero_two
    (α : V [⋀^Fin 0]→L[ℝ] ℝ) (β : V [⋀^Fin 2]→L[ℝ] ℝ) (v : Fin 2 → V) :
    tensorProductMap α β (ContinuousLinearMap.mul ℝ ℝ) v = α ![] * β v := by
  rw [tensorProductMap_apply, ContinuousLinearMap.mul_apply']
  congr 1
  · congr 1
    funext i
    exact Fin.elim0 i
  · congr 1
    funext i
    fin_cases i <;> rfl

/-- A zero-form (a scalar) wedged with a one-form is scalar multiplication. -/
theorem wedge_zero_one_apply (α : V [⋀^Fin 0]→L[ℝ] ℝ)
    (β : V [⋀^Fin 1]→L[ℝ] ℝ) (e : Fin 1 → V) :
    wedgeProduct α β (ContinuousLinearMap.mul ℝ ℝ) e = α ![] * β e := by
  rw [wedge_product_eq_alternatization, MultilinearMap.alternatization_apply]
  simp_rw [MultilinearMap.domDomCongr_apply, ContinuousMultilinearMap.coe_coe,
    t1_tensorProduct_zero_one]
  have hσ (σ : Equiv.Perm (Fin 1)) :
      Equiv.Perm.sign σ • (α ![] * β (fun i => e (σ i))) = α ![] * β e := by
    have hp : β (fun i => e (σ i)) = Equiv.Perm.sign σ • β e :=
      β.toAlternatingMap.map_perm e σ
    rw [hp, mul_smul_comm, smul_smul, Int.units_mul_self, one_smul]
  simp only [hσ, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  norm_num

/-- A zero-form (a scalar) wedged with a two-form is scalar multiplication. -/
theorem wedge_zero_two_apply (α : V [⋀^Fin 0]→L[ℝ] ℝ)
    (β : V [⋀^Fin 2]→L[ℝ] ℝ) (e : Fin 2 → V) :
    wedgeProduct α β (ContinuousLinearMap.mul ℝ ℝ) e = α ![] * β e := by
  rw [wedge_product_eq_alternatization, MultilinearMap.alternatization_apply]
  simp_rw [MultilinearMap.domDomCongr_apply, ContinuousMultilinearMap.coe_coe,
    t1_tensorProduct_zero_two]
  have hσ (σ : Equiv.Perm (Fin 2)) :
      Equiv.Perm.sign σ • (α ![] * β (fun i => e (σ i))) = α ![] * β e := by
    have hp : β (fun i => e (σ i)) = Equiv.Perm.sign σ • β e :=
      β.toAlternatingMap.map_perm e σ
    rw [hp, mul_smul_comm, smul_smul, Int.units_mul_self, one_smul]
  simp only [hσ, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  norm_num
  ring

/-- A zero-form wedged with a zero-form is the product. -/
theorem wedge_zero_zero_apply (α β : V [⋀^Fin 0]→L[ℝ] ℝ) (e : Fin 0 → V) :
    wedgeProduct α β (ContinuousLinearMap.mul ℝ ℝ) e = α ![] * β e := by
  rw [wedge_product_eq_alternatization, MultilinearMap.alternatization_apply]
  simp_rw [MultilinearMap.domDomCongr_apply, ContinuousMultilinearMap.coe_coe,
    t1_tensorProduct_zero_zero]
  have hσ (σ : Equiv.Perm (Fin 0)) :
      Equiv.Perm.sign σ • (α ![] * β (fun i => e (σ i))) = α ![] * β e := by
    have hp : β (fun i => e (σ i)) = Equiv.Perm.sign σ • β e :=
      β.toAlternatingMap.map_perm e σ
    rw [hp, mul_smul_comm, smul_smul, Int.units_mul_self, one_smul]
  simp only [hσ, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  norm_num

private theorem t1_tensorProduct_one_zero
    (α : V [⋀^Fin 1]→L[ℝ] ℝ) (β : V [⋀^Fin 0]→L[ℝ] ℝ) (v : Fin 1 → V) :
    tensorProductMap α β (ContinuousLinearMap.mul ℝ ℝ) v = α v * β ![] := by
  rw [tensorProductMap_apply, ContinuousLinearMap.mul_apply']
  congr 1
  all_goals (congr 1; funext i; exact Fin.elim0 i)

/-- A one-form wedged with a zero-form (a scalar) is scalar multiplication. -/
theorem wedge_one_zero_apply (α : V [⋀^Fin 1]→L[ℝ] ℝ)
    (β : V [⋀^Fin 0]→L[ℝ] ℝ) (e : Fin 1 → V) :
    wedgeProduct α β (ContinuousLinearMap.mul ℝ ℝ) e = α e * β ![] := by
  rw [wedge_product_eq_alternatization, MultilinearMap.alternatization_apply]
  simp_rw [MultilinearMap.domDomCongr_apply, ContinuousMultilinearMap.coe_coe,
    t1_tensorProduct_one_zero]
  have hσ (σ : Equiv.Perm (Fin 1)) :
      Equiv.Perm.sign σ • (α (fun i => e (σ i)) * β ![]) = α e * β ![] := by
    have hp : α (fun i => e (σ i)) = Equiv.Perm.sign σ • α e :=
      α.toAlternatingMap.map_perm e σ
    rw [hp, smul_mul_assoc, smul_smul, Int.units_mul_self, one_smul]
  simp only [hσ, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  norm_num

end WedgeAlgebra

section Lagrange

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Lagrange's inequality** `|ξ ∧ η|² ≤ |ξ|² |η|²` for one-forms, in dimension four. -/
theorem metricExteriorInnerAt_wedge_one_one_le (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (x : M) (ξ η : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :
    metricExteriorInnerAt g x
        (ContinuousAlternatingMap.wedgeProduct ξ η (ContinuousLinearMap.mul ℝ ℝ))
        (ContinuousAlternatingMap.wedgeProduct ξ η (ContinuousLinearMap.mul ℝ ℝ)) ≤
      metricExteriorInnerAt g x ξ ξ * metricExteriorInnerAt g x η η := by
  obtain ⟨b, hb, -⟩ := exists_pos_metricOrthonormalBasis g o x (by norm_num)
  have h2 := factorial_mul_metricExteriorInnerAt g x b hb
    (ContinuousAlternatingMap.wedgeProduct ξ η (ContinuousLinearMap.mul ℝ ℝ))
    (ContinuousAlternatingMap.wedgeProduct ξ η (ContinuousLinearMap.mul ℝ ℝ))
  have h1ξ := factorial_mul_metricExteriorInnerAt g x b hb ξ ξ
  have h1η := factorial_mul_metricExteriorInnerAt g x b hb η η
  have hone : ∀ (θ : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ),
      (∑ j : Fin 1 → Fin 4, θ (fun i => b (j i)) * θ (fun i => b (j i))) =
        ∑ a : Fin 4, θ ![b a] * θ ![b a] := by
    intro θ
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 4)) _ _ fun j => ?_
    have hj : (fun i => b (j i)) = ![b (j 0)] := by
      funext i
      fin_cases i
      rfl
    rw [hj]
    rfl
  have htwo : (∑ j : Fin 2 → Fin 4,
      ContinuousAlternatingMap.wedgeProduct ξ η (ContinuousLinearMap.mul ℝ ℝ) (fun i => b (j i)) *
        ContinuousAlternatingMap.wedgeProduct ξ η (ContinuousLinearMap.mul ℝ ℝ)
          (fun i => b (j i))) =
      ∑ p : Fin 4 × Fin 4, (ξ ![b p.1] * η ![b p.2] - ξ ![b p.2] * η ![b p.1]) *
        (ξ ![b p.1] * η ![b p.2] - ξ ![b p.2] * η ![b p.1]) := by
    refine Fintype.sum_equiv (piFinTwoEquiv fun _ => Fin 4) _ _ fun j => ?_
    rw [wedge_one_one_apply]
    rfl
  rw [hone] at h1ξ h1η
  rw [htwo, Fintype.sum_prod_type] at h2
  simp only [Fin.sum_univ_four, Nat.factorial] at h1ξ h1η h2
  norm_num at h1ξ h1η h2
  rw [h1ξ, h1η]
  have key : 2 * metricExteriorInnerAt g x
      (ContinuousAlternatingMap.wedgeProduct ξ η (ContinuousLinearMap.mul ℝ ℝ))
      (ContinuousAlternatingMap.wedgeProduct ξ η (ContinuousLinearMap.mul ℝ ℝ)) =
      2 * ((ξ ![b 0] * ξ ![b 0] + ξ ![b 1] * ξ ![b 1] + ξ ![b 2] * ξ ![b 2] +
        ξ ![b 3] * ξ ![b 3]) *
        (η ![b 0] * η ![b 0] + η ![b 1] * η ![b 1] + η ![b 2] * η ![b 2] + η ![b 3] * η ![b 3])) -
      2 * (ξ ![b 0] * η ![b 0] + ξ ![b 1] * η ![b 1] + ξ ![b 2] * η ![b 2] +
        ξ ![b 3] * η ![b 3]) ^ 2 := by
    rw [h2]
    ring
  nlinarith [sq_nonneg (ξ ![b 0] * η ![b 0] + ξ ![b 1] * η ![b 1] + ξ ![b 2] * η ![b 2] +
    ξ ![b 3] * η ![b 3])]

end Lagrange

end IndexTheory

namespace IndexTheory

open DifferentialGeometry.Integral.Measure

section FormCalculus

variable {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ U] [T2Space U] [SigmaCompactSpace U]

private local instance : MeasurableSpace U := borel U
private local instance : BorelSpace U := ⟨rfl⟩

variable (g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U)
  (o : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4)

local notation "Ω" k => DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U k

omit [T2Space U] [SigmaCompactSpace U] in
/-- A wedge product vanishes where its left factor does. -/
theorem wedge_apply_eq_zero_of_left {k l : ℕ} (α : Ω k) (β : Ω l) {x : U} (hx : α x = 0) :
    DifferentialForm.wedge α β x = 0 := by
  have h0 := ContinuousAlternatingMap.smul_wedge (0 : ℝ) (α x) (β x) (ContinuousLinearMap.mul ℝ ℝ)
  rw [zero_smul, zero_smul] at h0
  change ContinuousAlternatingMap.wedgeProduct (α x) (β x) (ContinuousLinearMap.mul ℝ ℝ) = 0
  rw [hx]
  exact h0

omit [T2Space U] [SigmaCompactSpace U] in
theorem ofFunction_wedge_zero_apply (ψ : U → ℝ)
    (hψ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, ℝ) ∞ ψ) (φ : Ω 0) (x : U) :
    DifferentialForm.wedge (k := 0) (l := 0) (DifferentialForm.ofFunction ψ hψ) φ x =
      ψ x • φ x := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  change ContinuousAlternatingMap.wedgeProduct (m := 0) (n := 0) _ _ _ v = _
  rw [wedge_zero_zero_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  rfl

omit [T2Space U] [SigmaCompactSpace U] in
theorem ofFunction_wedge_one_apply (ψ : U → ℝ)
    (hψ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, ℝ) ∞ ψ) (φ : Ω 1) (x : U) :
    DifferentialForm.wedge (k := 0) (l := 1) (DifferentialForm.ofFunction ψ hψ) φ x =
      ψ x • φ x := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  change ContinuousAlternatingMap.wedgeProduct (m := 0) (n := 1) _ _ _ v = _
  rw [wedge_zero_one_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  rfl

omit [T2Space U] [SigmaCompactSpace U] in
theorem ofFunction_wedge_two_apply (ψ : U → ℝ)
    (hψ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, ℝ) ∞ ψ) (φ : Ω 2) (x : U) :
    DifferentialForm.wedge (k := 0) (l := 2) (DifferentialForm.ofFunction ψ hψ) φ x =
      ψ x • φ x := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  change ContinuousAlternatingMap.wedgeProduct (m := 0) (n := 2) _ _ _ v = _
  rw [wedge_zero_two_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  rfl

omit [T2Space U] [SigmaCompactSpace U] in
/-- Leibniz rule for a function times a function. -/
theorem exteriorDerivative_wedge_zero_zero (f φ : Ω 0) :
    DifferentialForm.exteriorDerivative (DifferentialForm.wedge (k := 0) (l := 0) f φ) =
      DifferentialForm.wedge (k := 1) (l := 0) (DifferentialForm.exteriorDerivative f) φ +
        DifferentialForm.wedge (k := 0) (l := 1) f (DifferentialForm.exteriorDerivative φ) := by
  have hd := DifferentialForm.exteriorDerivative_wedge f φ
  have h₁ : finCongr (Nat.add_assoc 0 0 1) = Equiv.refl (Fin 1) := by ext i; rfl
  have h₂ : Fin.finAddFlipAssoc (m := 0) (p := 1) (n := 0) = Equiv.refl (Fin 1) := by
    ext i; rfl
  simp only [h₁, h₂, DifferentialForm.reindex_refl, pow_zero, one_smul] at hd
  exact hd

omit [T2Space U] [SigmaCompactSpace U] in
/-- Leibniz rule for a function times a one-form. -/
theorem exteriorDerivative_wedge_zero_one (f : Ω 0) (φ : Ω 1) :
    DifferentialForm.exteriorDerivative (DifferentialForm.wedge (k := 0) (l := 1) f φ) =
      DifferentialForm.wedge (k := 1) (l := 1) (DifferentialForm.exteriorDerivative f) φ +
        DifferentialForm.wedge (k := 0) (l := 2) f (DifferentialForm.exteriorDerivative φ) := by
  have hd := DifferentialForm.exteriorDerivative_wedge f φ
  have h₁ : finCongr (Nat.add_assoc 0 1 1) = Equiv.refl (Fin 2) := by ext i; rfl
  have h₂ : Fin.finAddFlipAssoc (m := 0) (p := 1) (n := 1) = Equiv.refl (Fin 2) := by
    ext i; rfl
  simp only [h₁, h₂, DifferentialForm.reindex_refl, pow_zero, one_smul] at hd
  exact hd

/-- `∫ α ∧ ⋆₀γ = ⟨α, γ⟩_{L²}` for functions. -/
theorem integralTopForm_wedge_hodgeStarZeroForm4 (α γ : Ω 0) :
    integralTopForm g o (DifferentialForm.wedge (k := 0) (l := 4) α
      (metricHodgeStarZeroForm4 g o γ)) = metricFormL2Inner g α γ := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  show topFormDensity g o _ x = metricExteriorInnerAt g x (α x) (γ x)
  rw [metricExteriorInnerAt_zeroForm g o (by norm_num) x]
  refine topFormDensity_eq_of_eq_smul g o _ x _ ?_
  refine ContinuousAlternatingMap.ext fun v => ?_
  change ContinuousAlternatingMap.wedgeProduct (m := 0) (n := 4) _ _ _ v = _
  rw [wedge_zero_four_apply, metricHodgeStarZeroForm4_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

omit [T2Space U] [SigmaCompactSpace U] in
/-- `δ₁ δ₂ = 0`. -/
theorem metricCodifferentialOneForm_twoForm (β : Ω 2) :
    metricCodifferentialOneForm g o (metricCodifferentialTwoForm g o β) = 0 := by
  rw [metricCodifferentialOneForm_apply, metricHodgeStarOneForm_codifferential,
    DifferentialForm.exteriorDerivative_sq, map_zero, neg_zero]

/-- **Green's formula on functions** (compact support): `⟨dα, β⟩ = ⟨α, δ₁β⟩`. -/
theorem metricFormL2Inner_d_zero_of_isCompact {α : Ω 0}
    (hα : IsCompact (closure {x | α x ≠ 0}))
    (hdα : IsCompact (closure {x | DifferentialForm.exteriorDerivative α x ≠ 0})) (β : Ω 1) :
    metricFormL2Inner g (DifferentialForm.exteriorDerivative α) β =
      metricFormL2Inner g α (metricCodifferentialOneForm g o β) := by
  have : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := U) g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hc : IsCompact (closure {x | DifferentialForm.wedge (k := 0) (l := 3) α
      (metricHodgeStarOneForm g o β) x ≠ 0}) :=
    hα.of_isClosed_subset isClosed_closure (closure_mono fun x hx h0 =>
      hx (wedge_apply_eq_zero_of_left α _ h0))
  have hst := integralTopForm_d_eq_zero_of_isCompact (n := 3) g o _ hc
  have hd := DifferentialForm.exteriorDerivative_wedge α (metricHodgeStarOneForm g o β)
  have h₁ : finCongr (Nat.add_assoc 0 3 1) = Equiv.refl (Fin 4) := by ext i; rfl
  have h₂ : Fin.finAddFlipAssoc (m := 0) (p := 1) (n := 3) = Equiv.refl (Fin 4) := by
    ext i; rfl
  simp only [h₁, h₂, DifferentialForm.reindex_refl, pow_zero, one_smul] at hd
  have hI1 : Integrable (topFormDensity g o (DifferentialForm.wedge (k := 1) (l := 3)
      (DifferentialForm.exteriorDerivative α) (metricHodgeStarOneForm g o β)))
      (riemannianVolumeMeasure (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := U) g) := by
    refine (topFormDensity g o _).contMDiff.continuous.integrable_of_hasCompactSupport ?_
    refine hdα.of_isClosed_subset isClosed_closure (closure_mono fun x hx h0 => hx ?_)
    exact topFormDensity_eq_of_eq_smul g o _ x 0
      (by rw [zero_smul, wedge_apply_eq_zero_of_left _ _ h0])
  have hI2 : Integrable (topFormDensity g o (DifferentialForm.wedge (k := 0) (l := 4) α
      (DifferentialForm.exteriorDerivative (metricHodgeStarOneForm g o β))))
      (riemannianVolumeMeasure (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := U) g) := by
    refine (topFormDensity g o _).contMDiff.continuous.integrable_of_hasCompactSupport ?_
    refine hα.of_isClosed_subset isClosed_closure (closure_mono fun x hx h0 => hx ?_)
    exact topFormDensity_eq_of_eq_smul g o _ x 0
      (by rw [zero_smul, wedge_apply_eq_zero_of_left _ _ h0])
  rw [hd, integralTopForm_add g o _ _ hI1 hI2] at hst
  have e1 : integralTopForm g o (DifferentialForm.wedge (k := 1) (l := 3)
      (DifferentialForm.exteriorDerivative α) (metricHodgeStarOneForm g o β)) =
      metricFormL2Inner g (DifferentialForm.exteriorDerivative α) β :=
    integralTopForm_wedge_metricHodgeStarOneForm g o _ β
  have hstar : DifferentialForm.exteriorDerivative (metricHodgeStarOneForm g o β) =
      (-1 : ℝ) • metricHodgeStarZeroForm4 g o (metricCodifferentialOneForm g o β) := by
    rw [metricCodifferentialOneForm_apply, map_neg, metricHodgeStarZeroForm4_fourForm,
      neg_one_smul, neg_neg]
  have e2 : integralTopForm g o (DifferentialForm.wedge (k := 0) (l := 4) α
      (DifferentialForm.exteriorDerivative (metricHodgeStarOneForm g o β))) =
      -metricFormL2Inner g α (metricCodifferentialOneForm g o β) := by
    rw [hstar, DifferentialForm.wedge_smul, integralTopForm_smul,
      integralTopForm_wedge_hodgeStarZeroForm4]
    ring
  rw [e1, e2] at hst
  linarith

/-- **Green's formula on one-forms** (compact support): `⟨dα, β⟩ = ⟨α, δ₂β⟩`. -/
theorem metricFormL2Inner_d_one_of_isCompact {α : Ω 1}
    (hα : IsCompact (closure {x | α x ≠ 0}))
    (hdα : IsCompact (closure {x | DifferentialForm.exteriorDerivative α x ≠ 0})) (β : Ω 2) :
    metricFormL2Inner g (DifferentialForm.exteriorDerivative α) β =
      metricFormL2Inner g α (metricCodifferentialTwoForm g o β) := by
  have : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := U) g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hc : IsCompact (closure {x | DifferentialForm.wedge (k := 1) (l := 2) α
      (metricHodgeStarTwoForm g o β) x ≠ 0}) :=
    hα.of_isClosed_subset isClosed_closure (closure_mono fun x hx h0 =>
      hx (wedge_apply_eq_zero_of_left α _ h0))
  have hst := integralTopForm_d_eq_zero_of_isCompact (n := 3) g o _ hc
  have hd := DifferentialForm.exteriorDerivative_wedge α (metricHodgeStarTwoForm g o β)
  have h₁ : finCongr (Nat.add_assoc 1 2 1) = Equiv.refl (Fin 4) := by ext i; rfl
  have h₂ : Fin.finAddFlipAssoc (m := 1) (p := 1) (n := 2) = Equiv.refl (Fin 4) := by
    ext i; rfl
  simp only [h₁, h₂, DifferentialForm.reindex_refl, pow_one] at hd
  have hI1 : Integrable (topFormDensity g o (DifferentialForm.wedge (k := 2) (l := 2)
      (DifferentialForm.exteriorDerivative α) (metricHodgeStarTwoForm g o β)))
      (riemannianVolumeMeasure (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := U) g) := by
    refine (topFormDensity g o _).contMDiff.continuous.integrable_of_hasCompactSupport ?_
    refine hdα.of_isClosed_subset isClosed_closure (closure_mono fun x hx h0 => hx ?_)
    exact topFormDensity_eq_of_eq_smul g o _ x 0
      (by rw [zero_smul, wedge_apply_eq_zero_of_left _ _ h0])
  have hI2 : Integrable (topFormDensity g o ((-1 : ℝ) • DifferentialForm.wedge (k := 1) (l := 3) α
      (DifferentialForm.exteriorDerivative (metricHodgeStarTwoForm g o β))))
      (riemannianVolumeMeasure (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := U) g) := by
    refine (topFormDensity g o _).contMDiff.continuous.integrable_of_hasCompactSupport ?_
    refine hα.of_isClosed_subset isClosed_closure (closure_mono fun x hx h0 => hx ?_)
    exact topFormDensity_eq_of_eq_smul g o _ x 0
      (by rw [zero_smul, DifferentialForm.smul_apply, wedge_apply_eq_zero_of_left _ _ h0,
        smul_zero])
  rw [hd, integralTopForm_add g o _ _ hI1 hI2, integralTopForm_smul] at hst
  have e1 : integralTopForm g o (DifferentialForm.wedge (k := 2) (l := 2)
      (DifferentialForm.exteriorDerivative α) (metricHodgeStarTwoForm g o β)) =
      metricFormL2Inner g (DifferentialForm.exteriorDerivative α) β :=
    integralTopForm_wedge_metricHodgeStarTwoForm g o _ β
  have e2 : integralTopForm g o (DifferentialForm.wedge (k := 1) (l := 3) α
      (DifferentialForm.exteriorDerivative (metricHodgeStarTwoForm g o β))) =
      metricFormL2Inner g α (metricCodifferentialTwoForm g o β) := by
    rw [← metricHodgeStarOneForm_codifferential]
    exact integralTopForm_wedge_metricHodgeStarOneForm g o α _
  rw [e1, e2] at hst
  linarith

omit [T2Space U] [SigmaCompactSpace U] in
theorem wedge_zero_zero_form_apply (f φ : Ω 0) (x : U) :
    DifferentialForm.wedge (k := 0) (l := 0) f φ x = f x ![] • φ x := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  change ContinuousAlternatingMap.wedgeProduct (m := 0) (n := 0) _ _ _ v = _
  rw [wedge_zero_zero_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]

omit [T2Space U] [SigmaCompactSpace U] in
theorem wedge_zero_one_form_apply (f : Ω 0) (φ : Ω 1) (x : U) :
    DifferentialForm.wedge (k := 0) (l := 1) f φ x = f x ![] • φ x := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  change ContinuousAlternatingMap.wedgeProduct (m := 0) (n := 1) _ _ _ v = _
  rw [wedge_zero_one_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]

omit [T2Space U] [SigmaCompactSpace U] in
theorem wedge_zero_two_form_apply (f : Ω 0) (φ : Ω 2) (x : U) :
    DifferentialForm.wedge (k := 0) (l := 2) f φ x = f x ![] • φ x := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  change ContinuousAlternatingMap.wedgeProduct (m := 0) (n := 2) _ _ _ v = _
  rw [wedge_zero_two_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]

omit [T2Space U] [SigmaCompactSpace U] in
theorem wedge_one_zero_form_apply (ξ : Ω 1) (f : Ω 0) (x : U) :
    DifferentialForm.wedge (k := 1) (l := 0) ξ f x = f x ![] • ξ x := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  change ContinuousAlternatingMap.wedgeProduct (m := 1) (n := 0) _ _ _ v = _
  rw [wedge_one_zero_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul, mul_comm]

end FormCalculus

end IndexTheory

namespace IndexTheory

open DifferentialGeometry.Integral.Measure

section CutoffBounds

variable {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ U]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
  {g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U}
  {o : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4}
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}

theorem endRamp_antitone : Antitone endRamp := fun _ _ hab =>
  sub_le_sub_left (Real.smoothTransition.monotone hab) 1

namespace CylindricalEnd

/-- The cut-offs increase with `T`. -/
theorem endCutoff_mono (C : CylindricalEnd U Y g o h oY) {T T' : ℝ} (hTT : T ≤ T') (x : U) :
    C.endCutoff T x ≤ C.endCutoff T' x := by
  by_cases hr : x ∈ Set.range C.toFun
  · obtain ⟨p, rfl⟩ := hr
    rw [C.endCutoff_comp, C.endCutoff_comp]
    exact endRamp_antitone (by linarith)
  · rw [C.endCutoff_of_not_mem_range T hr, C.endCutoff_of_not_mem_range T' hr]

/-- **The cut-off has bounded differential**: `|dψ_T|² ≤ M²` when `|endRamp'| ≤ M`. -/
theorem norm_d_endCutoff_le (C : CylindricalEnd U Y g o h oY) {T : ℝ}
    (hT : 0 < T) {M : ℝ} (hM : ∀ s, |_root_.deriv endRamp s| ≤ M) (x : U) :
    metricExteriorInnerAt g x
        (DifferentialForm.exteriorDerivative
          (DifferentialForm.ofFunction (C.endCutoff T) (C.contMDiff_endCutoff T)) x)
        (DifferentialForm.exteriorDerivative
          (DifferentialForm.ofFunction (C.endCutoff T) (C.contMDiff_endCutoff T)) x) ≤ M ^ 2 := by
  by_cases hx : x ∈ C.toFun '' ((Set.univ : Set Y) ×ˢ Set.Icc T (T + 1))
  · obtain ⟨p, ⟨-, hp⟩, rfl⟩ := hx
    have hp0 : 0 ≤ p.2 := le_trans hT.le hp.1
    have hR : ContDiff ℝ ∞ (fun t : ℝ => endRamp (t - T)) :=
      contDiff_endRamp.comp (contDiff_id.sub contDiff_const)
    set dχ := DifferentialForm.exteriorDerivative
      (DifferentialForm.ofFunction (C.endCutoff T) (C.contMDiff_endCutoff T)) with hdχ
    have hpb := metricExteriorInnerAt_pullback (n := 4) (by norm_num) (Collar.productMetric h) g
      (timeFirstOrientation h oY) C.toFun C.contMDiff p (C.deriv p) (C.deriv_apply p)
      (C.isometry p hp0) dχ dχ
    rw [← hpb]
    have hpull : DifferentialForm.pullback C.toFun C.contMDiff dχ =
        DifferentialForm.exteriorDerivative (DifferentialForm.ofFunction
          (fun q : Y × ℝ => endRamp (q.2 - T)) (hR.contMDiff.comp contMDiff_snd)) := by
      rw [hdχ, DifferentialForm.exteriorDerivative_pullback, pullback_ofFunction]
      congr 1
      exact ofFunction_congr' (funext fun q => C.endCutoff_comp T q) _ _
    rw [hpull]
    obtain ⟨b, hb, -⟩ := exists_pos_metricOrthonormalBasis h oY p.1 (by norm_num)
    have hf := factorial_mul_metricExteriorInnerAt (Collar.productMetric h) (p.1, p.2)
      (Collar.productFrame b p.2) (Collar.productFrame_orthonormal h b hb p.2)
      (DifferentialForm.exteriorDerivative (DifferentialForm.ofFunction
        (fun q : Y × ℝ => endRamp (q.2 - T)) (hR.contMDiff.comp contMDiff_snd)) p)
      (DifferentialForm.exteriorDerivative (DifferentialForm.ofFunction
        (fun q : Y × ℝ => endRamp (q.2 - T)) (hR.contMDiff.comp contMDiff_snd)) p)
    have heval : ∀ j : Fin 1 → Fin 4,
        DifferentialForm.exteriorDerivative (DifferentialForm.ofFunction
          (fun q : Y × ℝ => endRamp (q.2 - T)) (hR.contMDiff.comp contMDiff_snd)) p
          (fun i => Collar.productFrame b p.2 (j i)) =
        _root_.deriv (fun t => endRamp (t - T)) p.2 * (Collar.productFrame b p.2 (j 0)).2 := by
      intro j
      have hj : (fun i => Collar.productFrame b p.2 (j i)) = ![Collar.productFrame b p.2 (j 0)] := by
        funext i
        fin_cases i
        rfl
      rw [hj]
      exact exteriorDerivative_timeFunction_apply (fun t => endRamp (t - T)) hR p _
    simp only [heval] at hf
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 4))
      (fun j : Fin 1 → Fin 4 => _root_.deriv (fun t => endRamp (t - T)) p.2 *
        (Collar.productFrame b p.2 (j 0)).2 *
        (_root_.deriv (fun t => endRamp (t - T)) p.2 * (Collar.productFrame b p.2 (j 0)).2))
      (fun a => _root_.deriv (fun t => endRamp (t - T)) p.2 * (Collar.productFrame b p.2 a).2 *
        (_root_.deriv (fun t => endRamp (t - T)) p.2 * (Collar.productFrame b p.2 a).2))
      (fun j => rfl)] at hf
    have hf0 : (Collar.productFrame b p.2 0).2 = 1 := by rw [Collar.productFrame_zero]
    have hfs : ∀ i : Fin 3, (Collar.productFrame b p.2 i.succ).2 = 0 := by
      intro i
      rw [Collar.productFrame_eq_cons]
      rfl
    simp only [Fin.sum_univ_succ, hf0, hfs, Finset.univ_eq_empty, Finset.sum_empty, Nat.factorial,
      Nat.cast_one, one_mul, mul_zero, add_zero, mul_one] at hf
    rw [show (p.1, p.2) = p from rfl] at hf
    rw [hf, deriv_comp_sub_const]
    have h1 := hM (p.2 - T)
    have h2 : (_root_.deriv endRamp (p.2 - T)) ^ 2 ≤ M ^ 2 :=
      sq_le_sq' (neg_le_of_abs_le h1) (le_of_abs_le h1)
    nlinarith [h2]
  · rw [C.d_endCutoff_eq_zero T hx, metricExteriorInnerAt_zero_left]
    exact sq_nonneg M

end CylindricalEnd

end CutoffBounds

end IndexTheory

namespace IndexTheory

open DifferentialGeometry.Integral.Measure

section Gaffney

variable {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ U] [T2Space U] [SigmaCompactSpace U]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U}
  {o : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4}
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}

private local instance : MeasurableSpace U := borel U
private local instance : BorelSpace U := ⟨rfl⟩

local notation "Ω" k => DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U k
local notation "μU" => riemannianVolumeMeasure (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := U) g

namespace CylindricalEnd

omit [T2Space U] [SigmaCompactSpace U] in
/-- The square of the cut-off, as a zero-form, and its basic properties. -/
theorem cutoffSq_facts (C : CylindricalEnd U Y g o h oY) (T : ℝ) :
    let Fz := DifferentialForm.ofFunction (C.endCutoff T) (C.contMDiff_endCutoff T)
    let F := DifferentialForm.wedge (k := 0) (l := 0) Fz Fz
    (∀ x, F x ![] = C.endCutoff T x ^ 2) ∧
    (∀ x, DifferentialForm.exteriorDerivative F x =
      (2 * C.endCutoff T x) • DifferentialForm.exteriorDerivative Fz x) ∧
    IsCompact (closure {x | F x ≠ 0}) := by
  intro Fz F
  have hFz : ∀ x, Fz x ![] = C.endCutoff T x := fun x => rfl
  have hF : ∀ x, F x = C.endCutoff T x • Fz x := fun x =>
    ofFunction_wedge_zero_apply _ _ Fz x
  refine ⟨fun x => ?_, fun x => ?_, ?_⟩
  · rw [hF, ContinuousAlternatingMap.smul_apply, hFz, smul_eq_mul, sq]
  · rw [exteriorDerivative_wedge_zero_zero, DifferentialForm.add_apply,
      wedge_one_zero_form_apply, ofFunction_wedge_one_apply, hFz, ← add_smul]
    ring_nf
  · have hK := C.isCompact_compl_image_Ioi (T + 1)
    refine hK.of_isClosed_subset isClosed_closure (closure_minimal ?_
      (C.isOpenEmbedding.isOpenMap _ (isOpen_lt continuous_const continuous_snd)).isClosed_compl)
    intro x hx hxe
    apply hx
    obtain ⟨p, hp, rfl⟩ := hxe
    rw [hF, C.endCutoff_eq_zero T (le_of_lt hp), zero_smul]

/-- **The cut-off estimate for functions.** If `f` is square integrable and `δ df = 0`, then
`∫ ψ_T² |df|² ≤ 4 M² ∫_{strip} |f|²` (`|endRamp'| ≤ M`). -/
theorem integral_cutoff_sq_d_zero_le (C : CylindricalEnd U Y g o h oY) {T : ℝ} (hT : 0 < T)
    {M : ℝ} (hM : ∀ s, |_root_.deriv endRamp s| ≤ M) {f : Ω 0}
    (hf : Integrable (fun x => metricExteriorInnerAt g x (f x) (f x)) μU)
    (hδ : metricCodifferentialOneForm g o (DifferentialForm.exteriorDerivative f) = 0) :
    ∫ x, C.endCutoff T x ^ 2 * metricExteriorInnerAt g x
        (DifferentialForm.exteriorDerivative f x) (DifferentialForm.exteriorDerivative f x) ∂μU ≤
      4 * M ^ 2 * ∫ x in C.toFun '' ((Set.univ : Set Y) ×ˢ Set.Icc T (T + 1)),
        metricExteriorInnerAt g x (f x) (f x) ∂μU := by
  obtain ⟨hFval, hdF, hFc⟩ := C.cutoffSq_facts T
  set Fz := DifferentialForm.ofFunction (C.endCutoff T) (C.contMDiff_endCutoff T) with hFzdef
  set F := DifferentialForm.wedge (k := 0) (l := 0) Fz Fz with hFdef
  set χ := C.endCutoff T with hχdef
  set ψ := DifferentialForm.exteriorDerivative f with hψdef
  set dz := DifferentialForm.exteriorDerivative Fz with hdzdef
  set S := C.toFun '' ((Set.univ : Set Y) ×ˢ Set.Icc T (T + 1)) with hSdef
  have : IsFiniteMeasureOnCompacts μU := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hSc : IsCompact S := (isCompact_univ.prod isCompact_Icc).image C.contMDiff.continuous
  have hdz0 : ∀ x, x ∉ S → dz x = 0 := fun x hx => C.d_endCutoff_eq_zero T hx
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hdzle := fun x => C.norm_d_endCutoff_le hT hM x
  -- the compactly supported test function `F f`
  set α := DifferentialForm.wedge (k := 0) (l := 0) F f with hαdef
  have hαc : IsCompact (closure {x | α x ≠ 0}) :=
    hFc.of_isClosed_subset isClosed_closure (closure_mono fun x hx h0 =>
      hx (wedge_apply_eq_zero_of_left F f h0))
  have hdα : DifferentialForm.exteriorDerivative α =
      DifferentialForm.wedge (k := 1) (l := 0) (DifferentialForm.exteriorDerivative F) f +
        DifferentialForm.wedge (k := 0) (l := 1) F ψ :=
    exteriorDerivative_wedge_zero_zero F f
  have hdαc : IsCompact (closure {x | DifferentialForm.exteriorDerivative α x ≠ 0}) := by
    refine (hSc.union hFc).of_isClosed_subset isClosed_closure (closure_minimal ?_
      (hSc.isClosed.union isClosed_closure))
    intro x hx
    by_contra hn
    simp only [Set.mem_union, not_or] at hn
    apply hx
    have hF0 : F x = 0 := by
      by_contra h1
      exact hn.2 (subset_closure h1)
    have e1 : DifferentialForm.wedge (k := 1) (l := 0) (DifferentialForm.exteriorDerivative F) f x
        = 0 := by
      rw [wedge_one_zero_form_apply, hdF, hdz0 x hn.1, smul_zero, smul_zero]
    have e2 := wedge_apply_eq_zero_of_left F ψ hF0
    rw [hdα, DifferentialForm.add_apply, e1]
    exact (zero_add _).trans e2
  -- Green's formula kills the exact part
  have hG := metricFormL2Inner_d_zero_of_isCompact g o hαc hdαc ψ
  rw [hδ, metricFormL2Inner_zero_right] at hG
  -- pointwise identities
  have hpt : ∀ x, C.endCutoff T x ^ 2 * metricExteriorInnerAt g x (ψ x) (ψ x) =
      metricExteriorInnerAt g x (DifferentialForm.exteriorDerivative α x) (ψ x) -
        metricExteriorInnerAt g x
          (DifferentialForm.wedge (k := 1) (l := 0) (DifferentialForm.exteriorDerivative F) f x)
          (ψ x) := by
    intro x
    rw [hdα, DifferentialForm.add_apply, metricExteriorInnerAt_add_left,
      wedge_zero_one_form_apply, metricExteriorInnerAt_smul_left, hFval]
    ring
  have hcont : ∀ (a b : Ω 1), Continuous fun x => metricExteriorInnerAt g x (a x) (b x) :=
    fun a b => (contMDiff_metricExteriorInnerAt g a b).continuous
  have hint1 : Integrable (fun x => metricExteriorInnerAt g x
      (DifferentialForm.exteriorDerivative α x) (ψ x)) μU := by
    refine (hcont _ _).integrable_of_hasCompactSupport ?_
    refine hdαc.of_isClosed_subset isClosed_closure (closure_mono fun x hx h0 => hx ?_)
    show metricExteriorInnerAt g x (DifferentialForm.exteriorDerivative α x) (ψ x) = 0
    rw [h0, metricExteriorInnerAt_zero_left]
  have hβ0 : ∀ x, x ∉ S →
      DifferentialForm.wedge (k := 1) (l := 0) (DifferentialForm.exteriorDerivative F) f x = 0 := by
    intro x hx
    rw [wedge_one_zero_form_apply, hdF, hdz0 x hx, smul_zero, smul_zero]
  have hint2 : Integrable (fun x => metricExteriorInnerAt g x
      (DifferentialForm.wedge (k := 1) (l := 0) (DifferentialForm.exteriorDerivative F) f x)
      (ψ x)) μU := by
    refine (hcont _ _).integrable_of_hasCompactSupport ?_
    refine hSc.of_isClosed_subset isClosed_closure (closure_minimal (fun x hx => ?_)
      hSc.isClosed)
    by_contra hn
    apply hx
    show metricExteriorInnerAt g x _ (ψ x) = 0
    rw [hβ0 x hn, metricExteriorInnerAt_zero_left]
  have hI : ∫ x, C.endCutoff T x ^ 2 * metricExteriorInnerAt g x (ψ x) (ψ x) ∂μU =
      -∫ x, metricExteriorInnerAt g x
        (DifferentialForm.wedge (k := 1) (l := 0) (DifferentialForm.exteriorDerivative F) f x)
        (ψ x) ∂μU := by
    rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt),
      integral_sub hint1 hint2]
    have h0 : ∫ x, metricExteriorInnerAt g x (DifferentialForm.exteriorDerivative α x) (ψ x) ∂μU
        = 0 := hG
    rw [h0, zero_sub]
  -- the pointwise bound
  have hbd : ∀ x, -metricExteriorInnerAt g x
      (DifferentialForm.wedge (k := 1) (l := 0) (DifferentialForm.exteriorDerivative F) f x)
      (ψ x) ≤ (1 / 2) * (C.endCutoff T x ^ 2 * metricExteriorInnerAt g x (ψ x) (ψ x)) +
        2 * M ^ 2 * S.indicator (fun y => metricExteriorInnerAt g y (f y) (f y)) x := by
    intro x
    have hP := metricExteriorInnerAt_self_nonneg g x (ψ x)
    have hf2 : metricExteriorInnerAt g x (f x) (f x) = f x ![] ^ 2 := by
      rw [metricExteriorInnerAt_zeroForm g o (by norm_num) x, sq]
    by_cases hxS : x ∈ S
    · rw [Set.indicator_of_mem hxS, hf2, wedge_one_zero_form_apply, hdF, smul_smul,
        metricExteriorInnerAt_smul_left]
      set a := metricExteriorInnerAt g x (dz x) (ψ x)
      have ha : a ^ 2 ≤ M ^ 2 * metricExteriorInnerAt g x (ψ x) (ψ x) := by
        refine (metricExteriorInnerAt_sq_le g x (dz x) (ψ x)).trans ?_
        exact mul_le_mul_of_nonneg_right (hdzle x) hP
      set u := (1 / 2) * (C.endCutoff T x ^ 2 * metricExteriorInnerAt g x (ψ x) (ψ x))
      set v := 2 * M ^ 2 * f x ![] ^ 2
      have hu : 0 ≤ u := by positivity
      have hv : 0 ≤ v := by positivity
      have hsq : (f x ![] * (2 * C.endCutoff T x) * a) ^ 2 ≤ (u + v) ^ 2 := by
        have h1 : (f x ![] * (2 * C.endCutoff T x) * a) ^ 2 ≤
            4 * (f x ![] ^ 2 * C.endCutoff T x ^ 2) *
              (M ^ 2 * metricExteriorInnerAt g x (ψ x) (ψ x)) := by
          have h2 : (f x ![] * (2 * C.endCutoff T x) * a) ^ 2 =
              4 * (f x ![] ^ 2 * C.endCutoff T x ^ 2) * a ^ 2 := by ring
          rw [h2]
          exact mul_le_mul_of_nonneg_left ha (by positivity)
        refine h1.trans ?_
        have h3 : 4 * (f x ![] ^ 2 * C.endCutoff T x ^ 2) *
            (M ^ 2 * metricExteriorInnerAt g x (ψ x) (ψ x)) = 4 * u * v := by
          simp only [u, v]
          ring
        rw [h3]
        nlinarith [sq_nonneg (u - v)]
      have := abs_le_of_sq_le_sq hsq (add_nonneg hu hv)
      exact (neg_le_abs _).trans this
    · rw [Set.indicator_of_notMem hxS, hβ0 x hxS, metricExteriorInnerAt_zero_left, neg_zero,
        mul_zero, add_zero]
      positivity
  -- integrate
  have hint3 : Integrable (fun x => C.endCutoff T x ^ 2 *
      metricExteriorInnerAt g x (ψ x) (ψ x)) μU := by
    refine ((C.contMDiff_endCutoff T).continuous.pow 2 |>.mul (hcont ψ ψ)).integrable_of_hasCompactSupport ?_
    refine hFc.of_isClosed_subset isClosed_closure (closure_mono fun x hx h0 => hx ?_)
    show C.endCutoff T x ^ 2 * _ = 0
    have : F x ![] = 0 := by rw [h0]; rfl
    rw [← hFval, this, zero_mul]
  have hint4 : Integrable (S.indicator fun y => metricExteriorInnerAt g y (f y) (f y)) μU :=
    hf.indicator hSc.isClosed.measurableSet
  have hmono := MeasureTheory.integral_mono hint2.neg ((hint3.const_mul (1 / 2)).add
    (hint4.const_mul (2 * M ^ 2))) hbd
  simp only [Pi.neg_apply, Pi.add_apply] at hmono
  rw [integral_neg, ← hI, integral_add (hint3.const_mul (1 / 2)) (hint4.const_mul (2 * M ^ 2)),
    integral_const_mul, integral_const_mul, integral_indicator hSc.isClosed.measurableSet] at hmono
  linarith

/-- **The cut-off estimate for one-forms.** If `φ` is square integrable and `δ dφ = 0`, then
`∫ ψ_T² |dφ|² ≤ 4 M² ∫_{strip} |φ|²`. -/
theorem integral_cutoff_sq_d_one_le (C : CylindricalEnd U Y g o h oY) {T : ℝ} (hT : 0 < T)
    {M : ℝ} (hM : ∀ s, |_root_.deriv endRamp s| ≤ M) {φ : Ω 1}
    (hφ : Integrable (fun x => metricExteriorInnerAt g x (φ x) (φ x)) μU)
    (hδ : metricCodifferentialTwoForm g o (DifferentialForm.exteriorDerivative φ) = 0) :
    ∫ x, C.endCutoff T x ^ 2 * metricExteriorInnerAt g x
        (DifferentialForm.exteriorDerivative φ x) (DifferentialForm.exteriorDerivative φ x) ∂μU ≤
      4 * M ^ 2 * ∫ x in C.toFun '' ((Set.univ : Set Y) ×ˢ Set.Icc T (T + 1)),
        metricExteriorInnerAt g x (φ x) (φ x) ∂μU := by
  obtain ⟨hFval, hdF, hFc⟩ := C.cutoffSq_facts T
  set Fz := DifferentialForm.ofFunction (C.endCutoff T) (C.contMDiff_endCutoff T) with hFzdef
  set F := DifferentialForm.wedge (k := 0) (l := 0) Fz Fz with hFdef
  set ψ := DifferentialForm.exteriorDerivative φ with hψdef
  set dz := DifferentialForm.exteriorDerivative Fz with hdzdef
  set S := C.toFun '' ((Set.univ : Set Y) ×ˢ Set.Icc T (T + 1)) with hSdef
  have : IsFiniteMeasureOnCompacts μU := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hSc : IsCompact S := (isCompact_univ.prod isCompact_Icc).image C.contMDiff.continuous
  have hdz0 : ∀ x, x ∉ S → dz x = 0 := fun x hx => C.d_endCutoff_eq_zero T hx
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hdzle := fun x => C.norm_d_endCutoff_le hT hM x
  have hdFφ : ∀ x, DifferentialForm.wedge (k := 1) (l := 1)
      (DifferentialForm.exteriorDerivative F) φ x =
      (2 * C.endCutoff T x) • DifferentialForm.wedge (k := 1) (l := 1) dz φ x := by
    intro x
    change ContinuousAlternatingMap.wedgeProduct (DifferentialForm.exteriorDerivative F x) (φ x)
      (ContinuousLinearMap.mul ℝ ℝ) = (2 * C.endCutoff T x) •
      ContinuousAlternatingMap.wedgeProduct (dz x) (φ x) (ContinuousLinearMap.mul ℝ ℝ)
    rw [hdF]
    exact ContinuousAlternatingMap.smul_wedge _ _ _ _
  set α := DifferentialForm.wedge (k := 0) (l := 1) F φ with hαdef
  have hαc : IsCompact (closure {x | α x ≠ 0}) :=
    hFc.of_isClosed_subset isClosed_closure (closure_mono fun x hx h0 =>
      hx (wedge_apply_eq_zero_of_left F φ h0))
  have hdα : DifferentialForm.exteriorDerivative α =
      DifferentialForm.wedge (k := 1) (l := 1) (DifferentialForm.exteriorDerivative F) φ +
        DifferentialForm.wedge (k := 0) (l := 2) F ψ :=
    exteriorDerivative_wedge_zero_one F φ
  have hβ0 : ∀ x, x ∉ S → DifferentialForm.wedge (k := 1) (l := 1)
      (DifferentialForm.exteriorDerivative F) φ x = 0 := by
    intro x hx
    rw [hdFφ, wedge_apply_eq_zero_of_left dz φ (hdz0 x hx), smul_zero]
  have hdαc : IsCompact (closure {x | DifferentialForm.exteriorDerivative α x ≠ 0}) := by
    refine (hSc.union hFc).of_isClosed_subset isClosed_closure (closure_minimal ?_
      (hSc.isClosed.union isClosed_closure))
    intro x hx
    by_contra hn
    simp only [Set.mem_union, not_or] at hn
    apply hx
    have hF0 : F x = 0 := by
      by_contra h1
      exact hn.2 (subset_closure h1)
    have e2 := wedge_apply_eq_zero_of_left F ψ hF0
    rw [hdα, DifferentialForm.add_apply, hβ0 x hn.1]
    exact (zero_add _).trans e2
  have hG := metricFormL2Inner_d_one_of_isCompact g o hαc hdαc ψ
  rw [hδ, metricFormL2Inner_zero_right] at hG
  have hpt : ∀ x, C.endCutoff T x ^ 2 * metricExteriorInnerAt g x (ψ x) (ψ x) =
      metricExteriorInnerAt g x (DifferentialForm.exteriorDerivative α x) (ψ x) -
        metricExteriorInnerAt g x (DifferentialForm.wedge (k := 1) (l := 1)
          (DifferentialForm.exteriorDerivative F) φ x) (ψ x) := by
    intro x
    rw [hdα, DifferentialForm.add_apply, metricExteriorInnerAt_add_left,
      wedge_zero_two_form_apply, metricExteriorInnerAt_smul_left, hFval]
    ring
  have hcont : ∀ (a b : Ω 2), Continuous fun x => metricExteriorInnerAt g x (a x) (b x) :=
    fun a b => (contMDiff_metricExteriorInnerAt g a b).continuous
  have hint1 : Integrable (fun x => metricExteriorInnerAt g x
      (DifferentialForm.exteriorDerivative α x) (ψ x)) μU := by
    refine (hcont _ _).integrable_of_hasCompactSupport ?_
    refine hdαc.of_isClosed_subset isClosed_closure (closure_mono fun x hx h0 => hx ?_)
    show metricExteriorInnerAt g x (DifferentialForm.exteriorDerivative α x) (ψ x) = 0
    rw [h0, metricExteriorInnerAt_zero_left]
  have hint2 : Integrable (fun x => metricExteriorInnerAt g x (DifferentialForm.wedge (k := 1)
      (l := 1) (DifferentialForm.exteriorDerivative F) φ x) (ψ x)) μU := by
    refine (hcont _ _).integrable_of_hasCompactSupport ?_
    refine hSc.of_isClosed_subset isClosed_closure (closure_minimal (fun x hx => ?_)
      hSc.isClosed)
    by_contra hn
    apply hx
    show metricExteriorInnerAt g x _ (ψ x) = 0
    rw [hβ0 x hn, metricExteriorInnerAt_zero_left]
  have hI : ∫ x, C.endCutoff T x ^ 2 * metricExteriorInnerAt g x (ψ x) (ψ x) ∂μU =
      -∫ x, metricExteriorInnerAt g x (DifferentialForm.wedge (k := 1) (l := 1)
        (DifferentialForm.exteriorDerivative F) φ x) (ψ x) ∂μU := by
    rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt),
      integral_sub hint1 hint2]
    have h0 : ∫ x, metricExteriorInnerAt g x (DifferentialForm.exteriorDerivative α x) (ψ x) ∂μU
        = 0 := hG
    rw [h0, zero_sub]
  have hbd : ∀ x, -metricExteriorInnerAt g x (DifferentialForm.wedge (k := 1) (l := 1)
      (DifferentialForm.exteriorDerivative F) φ x) (ψ x) ≤
      (1 / 2) * (C.endCutoff T x ^ 2 * metricExteriorInnerAt g x (ψ x) (ψ x)) +
        2 * M ^ 2 * S.indicator (fun y => metricExteriorInnerAt g y (φ y) (φ y)) x := by
    intro x
    have hP := metricExteriorInnerAt_self_nonneg g x (ψ x)
    have hQ := metricExteriorInnerAt_self_nonneg g x (φ x)
    by_cases hxS : x ∈ S
    · rw [Set.indicator_of_mem hxS, hdFφ, metricExteriorInnerAt_smul_left]
      set W := DifferentialForm.wedge (k := 1) (l := 1) dz φ x
      set a := metricExteriorInnerAt g x W (ψ x)
      have hW : metricExteriorInnerAt g x W W ≤ M ^ 2 * metricExteriorInnerAt g x (φ x) (φ x) := by
        refine (metricExteriorInnerAt_wedge_one_one_le g o x (dz x) (φ x)).trans ?_
        exact mul_le_mul_of_nonneg_right (hdzle x) hQ
      have ha : a ^ 2 ≤ M ^ 2 * metricExteriorInnerAt g x (φ x) (φ x) *
          metricExteriorInnerAt g x (ψ x) (ψ x) := by
        refine (metricExteriorInnerAt_sq_le g x W (ψ x)).trans ?_
        exact mul_le_mul_of_nonneg_right hW hP
      set u := (1 / 2) * (C.endCutoff T x ^ 2 * metricExteriorInnerAt g x (ψ x) (ψ x))
      set v := 2 * M ^ 2 * metricExteriorInnerAt g x (φ x) (φ x)
      have hu : 0 ≤ u := by positivity
      have hv : 0 ≤ v := by positivity
      have hsq : ((2 * C.endCutoff T x) * a) ^ 2 ≤ (u + v) ^ 2 := by
        have h1 : ((2 * C.endCutoff T x) * a) ^ 2 ≤
            4 * C.endCutoff T x ^ 2 * (M ^ 2 * metricExteriorInnerAt g x (φ x) (φ x) *
              metricExteriorInnerAt g x (ψ x) (ψ x)) := by
          have h2 : ((2 * C.endCutoff T x) * a) ^ 2 = 4 * C.endCutoff T x ^ 2 * a ^ 2 := by ring
          rw [h2]
          exact mul_le_mul_of_nonneg_left ha (by positivity)
        refine h1.trans ?_
        have h3 : 4 * C.endCutoff T x ^ 2 * (M ^ 2 * metricExteriorInnerAt g x (φ x) (φ x) *
            metricExteriorInnerAt g x (ψ x) (ψ x)) = 4 * u * v := by
          simp only [u, v]
          ring
        rw [h3]
        nlinarith [sq_nonneg (u - v)]
      have := abs_le_of_sq_le_sq hsq (add_nonneg hu hv)
      exact (neg_le_abs _).trans this
    · rw [Set.indicator_of_notMem hxS, hβ0 x hxS, metricExteriorInnerAt_zero_left, neg_zero,
        mul_zero, add_zero]
      positivity
  have hint3 : Integrable (fun x => C.endCutoff T x ^ 2 *
      metricExteriorInnerAt g x (ψ x) (ψ x)) μU := by
    refine ((C.contMDiff_endCutoff T).continuous.pow 2 |>.mul (hcont ψ ψ)).integrable_of_hasCompactSupport ?_
    refine hFc.of_isClosed_subset isClosed_closure (closure_mono fun x hx h0 => hx ?_)
    show C.endCutoff T x ^ 2 * _ = 0
    have : F x ![] = 0 := by rw [h0]; rfl
    rw [← hFval, this, zero_mul]
  have hint4 : Integrable (S.indicator fun y => metricExteriorInnerAt g y (φ y) (φ y)) μU :=
    hφ.indicator hSc.isClosed.measurableSet
  have hmono := MeasureTheory.integral_mono hint2.neg ((hint3.const_mul (1 / 2)).add
    (hint4.const_mul (2 * M ^ 2))) hbd
  simp only [Pi.neg_apply, Pi.add_apply] at hmono
  rw [integral_neg, ← hI, integral_add (hint3.const_mul (1 / 2)) (hint4.const_mul (2 * M ^ 2)),
    integral_const_mul, integral_const_mul, integral_indicator hSc.isClosed.measurableSet] at hmono
  linarith

/-- **From the cut-off bound to vanishing.** If `∫ ψ_T² P ≤ 4M² ∫_{strip} Q` for all `T > 0`,
with `P ≥ 0` continuous and `Q ≥ 0` integrable, then `P = 0`. -/
theorem eq_zero_of_cutoff_bound (C : CylindricalEnd U Y g o h oY) {P Q : U → ℝ}
    (hPc : Continuous P) (hP0 : ∀ x, 0 ≤ P x) (hQ : Integrable Q μU) (hQ0 : ∀ x, 0 ≤ Q x)
    (M : ℝ) (hint : ∀ T : ℝ, Integrable (fun x => C.endCutoff T x ^ 2 * P x) μU)
    (hbd : ∀ T : ℝ, 0 < T → ∫ x, C.endCutoff T x ^ 2 * P x ∂μU ≤
      4 * M ^ 2 * ∫ x in C.toFun '' ((Set.univ : Set Y) ×ˢ Set.Icc T (T + 1)), Q x ∂μU)
    (x : U) : P x = 0 := by
  obtain ⟨T₀, hx₀, hT₀⟩ := ((C.eventually_not_mem_image_Ici x).and
    (Filter.eventually_gt_atTop 0)).exists
  have hχ₀ : C.endCutoff T₀ x = 1 := C.endCutoff_eq_one T₀ hx₀
  -- the tails of `Q`
  have htail : Filter.Tendsto (fun n : ℕ => ∫ y, (C.toFun '' {p | (n : ℝ) ≤ p.2}).indicator Q y ∂μU)
      Filter.atTop (nhds 0) := by
    have hpt : ∀ y, Filter.Tendsto (fun n : ℕ => (C.toFun '' {p | (n : ℝ) ≤ p.2}).indicator Q y)
        Filter.atTop (nhds 0) := by
      intro y
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (C.eventually_not_mem_image_Ici y)]
        with n hn
      rw [Set.indicator_of_notMem hn]
    have h := MeasureTheory.tendsto_integral_of_dominated_convergence
      (F := fun n : ℕ => (C.toFun '' {p | (n : ℝ) ≤ p.2}).indicator Q) (f := fun _ => (0 : ℝ))
      (fun y => ‖Q y‖)
      (fun n => (hQ.indicator (C.isClosed_image_Ici n).measurableSet).aestronglyMeasurable)
      hQ.norm (fun n => Filter.Eventually.of_forall fun y => norm_indicator_le_norm_self _ _)
      (Filter.Eventually.of_forall hpt)
    simpa using h
  set J₀ := ∫ y, C.endCutoff T₀ y ^ 2 * P y ∂μU with hJ₀
  have hJle : ∀ᶠ n : ℕ in Filter.atTop, J₀ ≤
      4 * M ^ 2 * ∫ y, (C.toFun '' {p | (n : ℝ) ≤ p.2}).indicator Q y ∂μU := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop T₀)]
      with n hn
    have hn0 : (0 : ℝ) < n := lt_of_lt_of_le hT₀ hn
    have h1 : J₀ ≤ ∫ y, C.endCutoff n y ^ 2 * P y ∂μU := by
      refine MeasureTheory.integral_mono (hint T₀) (hint n) fun y => ?_
      have ha := C.endCutoff_mem_Icc T₀ y
      have hb := C.endCutoff_mono hn y
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.1 hb 2) (hP0 y)
    refine h1.trans ((hbd n hn0).trans ?_)
    have hM2 : 0 ≤ 4 * M ^ 2 := by positivity
    refine mul_le_mul_of_nonneg_left ?_ hM2
    rw [← integral_indicator ((isCompact_univ.prod isCompact_Icc).image
      C.contMDiff.continuous).isClosed.measurableSet]
    refine MeasureTheory.integral_mono (hQ.indicator ((isCompact_univ.prod
      isCompact_Icc).image C.contMDiff.continuous).isClosed.measurableSet)
      (hQ.indicator (C.isClosed_image_Ici n).measurableSet) fun y => ?_
    refine Set.indicator_le_indicator_of_subset ?_ (fun y => hQ0 y) y
    rintro _ ⟨p, ⟨-, hp⟩, rfl⟩
    exact ⟨p, hp.1, rfl⟩
  have hJ0 : J₀ ≤ 0 := by
    have h := htail.const_mul (4 * M ^ 2)
    rw [mul_zero] at h
    exact ge_of_tendsto h hJle
  have hJnn : 0 ≤ J₀ := MeasureTheory.integral_nonneg fun y => mul_nonneg (sq_nonneg _) (hP0 y)
  have hJ : J₀ = 0 := le_antisymm hJ0 hJnn
  let _ := riemannianVolumeMeasure_isOpenPosMeasure (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
    (M := U) g
  have hae := (MeasureTheory.integral_eq_zero_iff_of_nonneg
    (fun y => mul_nonneg (sq_nonneg (C.endCutoff T₀ y)) (hP0 y)) (hint T₀)).mp hJ
  have he := (((C.contMDiff_endCutoff T₀).continuous.pow 2).mul hPc).ae_eq_iff_eq μU
    continuous_const |>.mp hae
  have hx : C.endCutoff T₀ x ^ 2 * P x = 0 := congrFun he x
  rw [hχ₀, one_pow, one_mul] at hx
  exact hx

/-- **Gaffney on the cylindrical end, functions.** A square-integrable function `f` with
`δ df = 0` is locally constant: `df = 0`. -/
theorem d_eq_zero_of_codiff_d_zero (C : CylindricalEnd U Y g o h oY) {f : Ω 0}
    (hf : Integrable (fun x => metricExteriorInnerAt g x (f x) (f x)) μU)
    (hδ : metricCodifferentialOneForm g o (DifferentialForm.exteriorDerivative f) = 0) :
    DifferentialForm.exteriorDerivative f = 0 := by
  obtain ⟨M, hM⟩ := exists_abs_deriv_endRamp_le
  have hP := fun x => C.eq_zero_of_cutoff_bound
    (contMDiff_metricExteriorInnerAt g (DifferentialForm.exteriorDerivative f)
      (DifferentialForm.exteriorDerivative f)).continuous
    (fun x => metricExteriorInnerAt_self_nonneg g x _) hf
    (fun x => metricExteriorInnerAt_self_nonneg g x _) M
    (fun T => ?_) (fun T hT => C.integral_cutoff_sq_d_zero_le hT hM hf hδ) x
  · apply ContMDiffSection.ext
    intro x
    exact (metricExteriorInnerAt_self_eq_zero g x _).mp (hP x)
  · obtain ⟨-, -, hFc⟩ := C.cutoffSq_facts T
    obtain ⟨hFval, -, -⟩ := C.cutoffSq_facts T
    have : IsFiniteMeasureOnCompacts μU := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
    refine (((C.contMDiff_endCutoff T).continuous.pow 2).mul (contMDiff_metricExteriorInnerAt g
      (DifferentialForm.exteriorDerivative f)
      (DifferentialForm.exteriorDerivative f)).continuous).integrable_of_hasCompactSupport ?_
    refine hFc.of_isClosed_subset isClosed_closure (closure_mono fun y hy h0 => hy ?_)
    show C.endCutoff T y ^ 2 * _ = 0
    rw [← hFval y, h0]
    simp

/-- **Gaffney on the cylindrical end, one-forms.** A square-integrable one-form `φ` with
`δ dφ = 0` is closed. -/
theorem d_eq_zero_of_codiff_d_one (C : CylindricalEnd U Y g o h oY) {φ : Ω 1}
    (hφ : Integrable (fun x => metricExteriorInnerAt g x (φ x) (φ x)) μU)
    (hδ : metricCodifferentialTwoForm g o (DifferentialForm.exteriorDerivative φ) = 0) :
    DifferentialForm.exteriorDerivative φ = 0 := by
  obtain ⟨M, hM⟩ := exists_abs_deriv_endRamp_le
  have hP := fun x => C.eq_zero_of_cutoff_bound
    (contMDiff_metricExteriorInnerAt g (DifferentialForm.exteriorDerivative φ)
      (DifferentialForm.exteriorDerivative φ)).continuous
    (fun x => metricExteriorInnerAt_self_nonneg g x _) hφ
    (fun x => metricExteriorInnerAt_self_nonneg g x _) M
    (fun T => ?_) (fun T hT => C.integral_cutoff_sq_d_one_le hT hM hφ hδ) x
  · apply ContMDiffSection.ext
    intro x
    exact (metricExteriorInnerAt_self_eq_zero g x _).mp (hP x)
  · obtain ⟨hFval, -, hFc⟩ := C.cutoffSq_facts T
    have : IsFiniteMeasureOnCompacts μU := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
    refine (((C.contMDiff_endCutoff T).continuous.pow 2).mul (contMDiff_metricExteriorInnerAt g
      (DifferentialForm.exteriorDerivative φ)
      (DifferentialForm.exteriorDerivative φ)).continuous).integrable_of_hasCompactSupport ?_
    refine hFc.of_isClosed_subset isClosed_closure (closure_mono fun y hy h0 => hy ?_)
    show C.endCutoff T y ^ 2 * _ = 0
    rw [← hFval y, h0]
    simp

/-- **The `L²` kernel of the signature operator on a manifold with a cylindrical end.** For a
smooth form `φ = (φ₀, …, φ₄)` with `φ₀, φ₁, φ₄` square integrable, `Dφ = 0` iff every component is
closed and coclosed. -/
theorem dirac_eq_zero_iff (C : CylindricalEnd U Y g o h oY)
    (φ : (Ω 0) × (Ω 1) × (Ω 2) × (Ω 3) × (Ω 4))
    (h0 : Integrable (fun x => metricExteriorInnerAt g x (φ.1 x) (φ.1 x)) μU)
    (h1 : Integrable (fun x => metricExteriorInnerAt g x (φ.2.1 x) (φ.2.1 x)) μU)
    (h4 : Integrable (fun x => metricExteriorInnerAt g x (φ.2.2.2.2 x) (φ.2.2.2.2 x)) μU) :
    (signatureComplex4 g o).dirac φ = 0 ↔
      (DifferentialForm.exteriorDerivative φ.1 = 0 ∧
        DifferentialForm.exteriorDerivative φ.2.1 = 0 ∧
        DifferentialForm.exteriorDerivative φ.2.2.1 = 0 ∧
        DifferentialForm.exteriorDerivative φ.2.2.2.1 = 0) ∧
      (metricCodifferentialOneForm g o φ.2.1 = 0 ∧ metricCodifferentialTwoForm g o φ.2.2.1 = 0 ∧
        metricCodifferentialThreeForm g o φ.2.2.2.1 = 0 ∧
        metricCodifferentialFourForm g o φ.2.2.2.2 = 0) := by
  obtain ⟨φ₀, φ₁, φ₂, φ₃, φ₄⟩ := φ
  simp only at h0 h1 h4 ⊢
  rw [signatureComplex4_dirac_apply]
  simp only [Prod.mk_eq_zero]
  constructor
  · rintro ⟨c0, c1, c2, c3, c4⟩
    -- degree one
    have hδ0 : metricCodifferentialOneForm g o (DifferentialForm.exteriorDerivative φ₀) = 0 := by
      rw [eq_neg_of_add_eq_zero_left c1, map_neg, metricCodifferentialOneForm_twoForm, neg_zero]
    have e0 := C.d_eq_zero_of_codiff_d_zero h0 hδ0
    have e2 : metricCodifferentialTwoForm g o φ₂ = 0 := by
      rw [e0] at c1
      exact (zero_add _).symm.trans c1
    -- degree two
    have hδ1 : metricCodifferentialTwoForm g o (DifferentialForm.exteriorDerivative φ₁) = 0 := by
      rw [eq_neg_of_add_eq_zero_left c2, map_neg, metricCodifferentialTwoForm_threeForm, neg_zero]
    have e1 := C.d_eq_zero_of_codiff_d_one h1 hδ1
    have e3 : metricCodifferentialThreeForm g o φ₃ = 0 := by
      rw [e1] at c2
      exact (zero_add _).symm.trans c2
    -- degree three, through the star
    set f := metricHodgeStarFourForm g o φ₄ with hfdef
    have hf : Integrable (fun x => metricExteriorInnerAt g x (f x) (f x)) μU :=
      h4.congr (Filter.Eventually.of_forall fun x =>
        (metricExteriorInnerAt_hodgeStarFourForm g o φ₄ φ₄ x).symm)
    have h4' : metricCodifferentialFourForm g o φ₄ = -DifferentialForm.exteriorDerivative φ₂ :=
      eq_neg_of_add_eq_zero_right c3
    have hdf : DifferentialForm.exteriorDerivative f =
        -metricHodgeStarThreeForm g o (DifferentialForm.exteriorDerivative φ₂) := by
      have h5 : metricHodgeStarOneForm g o (DifferentialForm.exteriorDerivative f) =
          DifferentialForm.exteriorDerivative φ₂ := by
        have h6 := h4'
        rw [metricCodifferentialFourForm_apply] at h6
        exact neg_inj.mp h6
      have h7 := congrArg (metricHodgeStarThreeForm g o) h5
      rw [metricHodgeStarThreeForm_oneForm] at h7
      rw [← h7, neg_neg]
    have hδf : metricCodifferentialOneForm g o (DifferentialForm.exteriorDerivative f) = 0 := by
      rw [hdf, metricCodifferentialOneForm_apply, map_neg, metricHodgeStarOneForm_threeForm,
        neg_neg, DifferentialForm.exteriorDerivative_sq, map_zero, neg_zero]
    have ef := C.d_eq_zero_of_codiff_d_zero hf hδf
    have hs : metricHodgeStarThreeForm g o (DifferentialForm.exteriorDerivative φ₂) = 0 := by
      rw [ef] at hdf
      exact neg_eq_zero.mp hdf.symm
    have e2' : DifferentialForm.exteriorDerivative φ₂ = 0 := by
      have h8 := metricHodgeStarOneForm_threeForm g o (DifferentialForm.exteriorDerivative φ₂)
      rw [hs, map_zero] at h8
      exact neg_eq_zero.mp h8.symm
    have e4 : metricCodifferentialFourForm g o φ₄ = 0 := by
      rw [h4', e2', neg_zero]
    exact ⟨⟨e0, e1, e2', c4⟩, ⟨c0, e2, e3, e4⟩⟩
  · rintro ⟨⟨d0, d1, d2, d3⟩, ⟨e1, e2, e3, e4⟩⟩
    refine ⟨e1, ?_, ?_, ?_, d3⟩
    · rw [d0, e2]
      exact add_zero _
    · rw [d1, e3]
      exact add_zero _
    · rw [d2, e4]
      exact add_zero _

end CylindricalEnd

end Gaffney

end IndexTheory

namespace IndexTheory

open DifferentialGeometry.Integral.Measure Module.End

section L2Index

variable {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ U] [T2Space U] [SigmaCompactSpace U]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]

private local instance : MeasurableSpace U := borel U
private local instance : BorelSpace U := ⟨rfl⟩

local notation "Ω" k => DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U k

variable (g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U)
  (o : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4)

/-- Smooth square-integrable `k`-forms. -/
def l2Forms (k : ℕ) : Submodule ℝ (Ω k) where
  carrier := {w | Integrable (fun x => metricExteriorInnerAt g x (w x) (w x))
    (riemannianVolumeMeasure (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := U) g)}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, ContMDiffSection.coe_zero, Pi.zero_apply,
      metricExteriorInnerAt_zero_left]
    exact integrable_zero _ _ _
  add_mem' {α β} hα hβ := by
    have hab := integrable_metricExteriorInnerAt_of_sq g hα hβ
    have hba := integrable_metricExteriorInnerAt_of_sq g hβ hα
    refine (((Integrable.add hα hab).add hba).add hβ).congr
      (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, DifferentialForm.add_apply]
    rw [metricExteriorInnerAt_add_self]
  smul_mem' c α hα := by
    refine (Integrable.const_mul hα (c * c)).congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [DifferentialForm.smul_apply, metricExteriorInnerAt_smul_left]
    rw [metricExteriorInnerAt_symm g x (α x) (c • α x), metricExteriorInnerAt_smul_left,
      metricExteriorInnerAt_symm g x (α x)]
    ring

/-- Square-integrable closed functions (the `L²` harmonic functions). -/
def l2ClosedFunctions : Submodule ℝ (Ω 0) :=
  l2Forms g 0 ⊓ LinearMap.ker (DifferentialForm.exteriorDerivativeLinearMap
    (IM := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := U) 0)

/-- Square-integrable closed and coclosed one-forms. -/
def l2HarmonicOneForms : Submodule ℝ (Ω 1) :=
  l2Forms g 1 ⊓ LinearMap.ker (DifferentialForm.exteriorDerivativeLinearMap
    (IM := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := U) 1) ⊓
    LinearMap.ker (metricCodifferentialOneForm g o)

/-- **The `L²` kernel of the signature operator** `D = d + δ` on all forms. -/
def l2DiracKernel : Submodule ℝ ((Ω 0) × (Ω 1) × (Ω 2) × (Ω 3) × (Ω 4)) where
  carrier := {φ | φ.1 ∈ l2Forms g 0 ∧ φ.2.1 ∈ l2Forms g 1 ∧ φ.2.2.1 ∈ l2Forms g 2 ∧
    φ.2.2.2.1 ∈ l2Forms g 3 ∧ φ.2.2.2.2 ∈ l2Forms g 4 ∧ (signatureComplex4 g o).dirac φ = 0}
  zero_mem' := ⟨zero_mem _, zero_mem _, zero_mem _, zero_mem _, zero_mem _, map_zero _⟩
  add_mem' {a b} ha hb := ⟨add_mem ha.1 hb.1, add_mem ha.2.1 hb.2.1, add_mem ha.2.2.1 hb.2.2.1,
    add_mem ha.2.2.2.1 hb.2.2.2.1, add_mem ha.2.2.2.2.1 hb.2.2.2.2.1,
    by rw [map_add, ha.2.2.2.2.2, hb.2.2.2.2.2, add_zero]⟩
  smul_mem' c a ha := ⟨Submodule.smul_mem _ c ha.1, Submodule.smul_mem _ c ha.2.1,
    Submodule.smul_mem _ c ha.2.2.1, Submodule.smul_mem _ c ha.2.2.2.1,
    Submodule.smul_mem _ c ha.2.2.2.2.1, by rw [map_smul, ha.2.2.2.2.2, smul_zero]⟩

/-- The `L²` kernel of `D⁺` (`τ = +1`). -/
def l2DiracKernelPlus : Submodule ℝ ((Ω 0) × (Ω 1) × (Ω 2) × (Ω 3) × (Ω 4)) :=
  l2DiracKernel g o ⊓ (signatureComplex4 g o).plus

theorem mem_l2DiracKernel {φ : (Ω 0) × (Ω 1) × (Ω 2) × (Ω 3) × (Ω 4)} :
    φ ∈ l2DiracKernel g o ↔ φ.1 ∈ l2Forms g 0 ∧ φ.2.1 ∈ l2Forms g 1 ∧ φ.2.2.1 ∈ l2Forms g 2 ∧
      φ.2.2.2.1 ∈ l2Forms g 3 ∧ φ.2.2.2.2 ∈ l2Forms g 4 ∧ (signatureComplex4 g o).dirac φ = 0 :=
  Iff.rfl

/-- The `L²` kernel of `D⁻` (`τ = -1`). -/
def l2DiracKernelMinus : Submodule ℝ ((Ω 0) × (Ω 1) × (Ω 2) × (Ω 3) × (Ω 4)) :=
  l2DiracKernel g o ⊓ (signatureComplex4 g o).minus

variable {g o}

theorem star_one_mem_l2Forms {β : Ω 1} (hβ : β ∈ l2Forms g 1) :
    metricHodgeStarOneForm g o β ∈ l2Forms g 3 :=
  Integrable.congr hβ (Filter.Eventually.of_forall fun x =>
    (metricExteriorInnerAt_hodgeStarOneForm g o β β x).symm)

theorem star_zero_mem_l2Forms {f : Ω 0} (hf : f ∈ l2Forms g 0) :
    metricHodgeStarZeroForm4 g o f ∈ l2Forms g 4 :=
  Integrable.congr hf (Filter.Eventually.of_forall fun x =>
    (metricExteriorInnerAt_hodgeStarZeroForm4 g o f f x).symm)

namespace CylindricalEnd

variable {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}

/-- The components of an element of the `L²` kernel of `D⁺`. -/
theorem l2DiracKernelPlus_comp (C : CylindricalEnd U Y g o h oY)
    {φ : (Ω 0) × (Ω 1) × (Ω 2) × (Ω 3) × (Ω 4)} (hφ : φ ∈ l2DiracKernelPlus g o) :
    φ.1 ∈ l2ClosedFunctions g ∧ φ.2.1 ∈ l2HarmonicOneForms g o ∧
      φ.2.2.1 ∈ l2HarmonicTwoForms g o ∧ metricHodgeStarTwoForm g o φ.2.2.1 = φ.2.2.1 ∧
      φ.2.2.2.1 = -metricHodgeStarOneForm g o φ.2.1 ∧
      φ.2.2.2.2 = -metricHodgeStarZeroForm4 g o φ.1 := by
  obtain ⟨hk, hp⟩ := Submodule.mem_inf.mp hφ
  obtain ⟨φ₀, φ₁, φ₂, φ₃, φ₄⟩ := φ
  obtain ⟨⟨d0, d1, d2, -⟩, ⟨e1, -, -, -⟩⟩ :=
    (C.dirac_eq_zero_iff _ hk.1 hk.2.1 hk.2.2.2.2.1).mp hk.2.2.2.2.2
  obtain ⟨-, -, hsd, h3, h4⟩ := (mem_signatureComplex4_plus g o φ₀ φ₁ φ₂ φ₃ φ₄).mp hp
  refine ⟨⟨hk.1, d0⟩, ⟨⟨hk.2.1, d1⟩, e1⟩, ⟨d2, ?_, hk.2.2.1⟩, hsd, h3.symm, h4.symm⟩
  show DifferentialForm.exteriorDerivative (metricHodgeStarTwoForm g o φ₂) = 0
  rw [hsd]
  exact d2

/-- The components of an element of the `L²` kernel of `D⁻`. -/
theorem l2DiracKernelMinus_comp (C : CylindricalEnd U Y g o h oY)
    {φ : (Ω 0) × (Ω 1) × (Ω 2) × (Ω 3) × (Ω 4)} (hφ : φ ∈ l2DiracKernelMinus g o) :
    φ.1 ∈ l2ClosedFunctions g ∧ φ.2.1 ∈ l2HarmonicOneForms g o ∧
      φ.2.2.1 ∈ l2HarmonicTwoForms g o ∧ metricHodgeStarTwoForm g o φ.2.2.1 = -φ.2.2.1 ∧
      φ.2.2.2.1 = metricHodgeStarOneForm g o φ.2.1 ∧
      φ.2.2.2.2 = metricHodgeStarZeroForm4 g o φ.1 := by
  obtain ⟨hk, hp⟩ := Submodule.mem_inf.mp hφ
  obtain ⟨φ₀, φ₁, φ₂, φ₃, φ₄⟩ := φ
  obtain ⟨⟨d0, d1, d2, -⟩, ⟨e1, -, -, -⟩⟩ :=
    (C.dirac_eq_zero_iff _ hk.1 hk.2.1 hk.2.2.2.2.1).mp hk.2.2.2.2.2
  obtain ⟨-, -, hsd, h3, h4⟩ := (mem_signatureComplex4_minus g o φ₀ φ₁ φ₂ φ₃ φ₄).mp hp
  refine ⟨⟨hk.1, d0⟩, ⟨⟨hk.2.1, d1⟩, e1⟩, ⟨d2, ?_, hk.2.2.1⟩, hsd, (neg_inj.mp h3).symm,
    (neg_inj.mp h4).symm⟩
  have d2' : DifferentialForm.exteriorDerivative φ₂ = 0 := d2
  show DifferentialForm.exteriorDerivative (metricHodgeStarTwoForm g o φ₂) = 0
  rw [hsd]
  show DifferentialForm.exteriorDerivativeLinearMap (IM := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := U)
    2 (-φ₂) = 0
  rw [map_neg]
  show -DifferentialForm.exteriorDerivative φ₂ = 0
  rw [d2', neg_zero]

/-- Closed and coclosed components assemble to an element of the `L²` kernel of `D`. -/
theorem mem_l2DiracKernel_of (C : CylindricalEnd U Y g o h oY) {f : Ω 0} {β : Ω 1}
    {w : Ω 2} (c : ℝ) (hf : f ∈ l2ClosedFunctions g) (hβ : β ∈ l2HarmonicOneForms g o)
    (hw : w ∈ l2HarmonicTwoForms g o) :
    (f, β, w, c • metricHodgeStarOneForm g o β, c • metricHodgeStarZeroForm4 g o f) ∈
      l2DiracKernel g o := by
  obtain ⟨hfL, hfd⟩ := Submodule.mem_inf.mp hf
  obtain ⟨hβ', hβδ⟩ := Submodule.mem_inf.mp hβ
  obtain ⟨hβL, hβd⟩ := Submodule.mem_inf.mp hβ'
  have hfd' : DifferentialForm.exteriorDerivative f = 0 := hfd
  have hβd' : DifferentialForm.exteriorDerivative β = 0 := hβd
  have hβδ' : metricCodifferentialOneForm g o β = 0 := hβδ
  have h3 : c • metricHodgeStarOneForm g o β ∈ l2Forms g 3 :=
    Submodule.smul_mem _ c (star_one_mem_l2Forms (o := o) hβL)
  have h4 : c • metricHodgeStarZeroForm4 g o f ∈ l2Forms g 4 :=
    Submodule.smul_mem _ c (star_zero_mem_l2Forms (o := o) hfL)
  have hw2 : w ∈ l2Forms g 2 := hw.2.2
  refine (mem_l2DiracKernel g o).mpr ⟨hfL, hβL, hw2, h3, h4, ?_⟩
  refine (C.dirac_eq_zero_iff
    (f, β, w, c • metricHodgeStarOneForm g o β, c • metricHodgeStarZeroForm4 g o f)
    hfL hβL h4).mpr ⟨⟨hfd', hβd', hw.1, ?_⟩, ⟨hβδ', ?_, ?_, ?_⟩⟩
  · -- `d ⋆β = 0` from `δβ = 0`
    have h5 : metricHodgeStarFourForm g o
        (DifferentialForm.exteriorDerivative (metricHodgeStarOneForm g o β)) = 0 := by
      have := hβδ'
      rw [metricCodifferentialOneForm_apply] at this
      exact neg_eq_zero.mp this
    have h6 := metricHodgeStarZeroForm4_fourForm g o
      (DifferentialForm.exteriorDerivative (metricHodgeStarOneForm g o β))
    rw [h5, map_zero] at h6
    show DifferentialForm.exteriorDerivative (c • metricHodgeStarOneForm g o β) = 0
    rw [DifferentialForm.exteriorDerivative_smul, ← h6, smul_zero]
  · show metricCodifferentialTwoForm g o w = 0
    rw [metricCodifferentialTwoForm_apply, hw.2.1, map_zero, neg_zero]
  · show metricCodifferentialThreeForm g o (c • metricHodgeStarOneForm g o β) = 0
    rw [map_smul, metricCodifferentialThreeForm_hodgeStar, hβd', map_zero, smul_zero]
  · show metricCodifferentialFourForm g o (c • metricHodgeStarZeroForm4 g o f) = 0
    rw [map_smul, metricCodifferentialFourForm_apply, metricHodgeStarFourForm_zeroForm4, hfd',
      map_zero, neg_zero, smul_zero]

theorem mem_eigenspace_star {w : Ω 2} (hw : w ∈ l2HarmonicTwoForms g o) (c : ℝ)
    (hsd : metricHodgeStarTwoForm g o w = c • w) :
    (⟨w, hw⟩ : l2HarmonicTwoForms g o) ∈ eigenspace (l2HarmonicStar g o) c :=
  mem_eigenspace_iff.mpr (Subtype.ext hsd)

theorem star_eq_of_mem_eigenspace {c : ℝ} (x : eigenspace (l2HarmonicStar g o) c) :
    metricHodgeStarTwoForm g o (x.1 : Ω 2) = c • (x.1 : Ω 2) :=
  congrArg Subtype.val (mem_eigenspace_iff.mp x.2)

theorem mem_l2DiracKernelPlus_of (C : CylindricalEnd U Y g o h oY) {f : Ω 0} {β : Ω 1}
    {w : Ω 2} (hf : f ∈ l2ClosedFunctions g) (hβ : β ∈ l2HarmonicOneForms g o)
    (hw : w ∈ l2HarmonicTwoForms g o) (hsd : metricHodgeStarTwoForm g o w = (1 : ℝ) • w) :
    (f, β, w, (-1 : ℝ) • metricHodgeStarOneForm g o β,
      (-1 : ℝ) • metricHodgeStarZeroForm4 g o f) ∈ l2DiracKernelPlus g o := by
  refine Submodule.mem_inf.mpr ⟨C.mem_l2DiracKernel_of (-1) hf hβ hw, ?_⟩
  refine (mem_signatureComplex4_plus g o _ _ _ _ _).mpr ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [map_smul, metricHodgeStarFourForm_zeroForm4, neg_one_smul, neg_neg]
  · rw [map_smul, metricHodgeStarThreeForm_oneForm, neg_one_smul, neg_neg]
  · rw [hsd, one_smul]
  · rw [neg_one_smul]
  · rw [neg_one_smul]

theorem mem_l2DiracKernelMinus_of (C : CylindricalEnd U Y g o h oY) {f : Ω 0} {β : Ω 1}
    {w : Ω 2} (hf : f ∈ l2ClosedFunctions g) (hβ : β ∈ l2HarmonicOneForms g o)
    (hw : w ∈ l2HarmonicTwoForms g o) (hsd : metricHodgeStarTwoForm g o w = (-1 : ℝ) • w) :
    (f, β, w, (1 : ℝ) • metricHodgeStarOneForm g o β,
      (1 : ℝ) • metricHodgeStarZeroForm4 g o f) ∈ l2DiracKernelMinus g o := by
  refine Submodule.mem_inf.mpr ⟨C.mem_l2DiracKernel_of 1 hf hβ hw, ?_⟩
  refine (mem_signatureComplex4_minus g o _ _ _ _ _).mpr ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [map_smul, metricHodgeStarFourForm_zeroForm4, one_smul]
  · rw [map_smul, metricHodgeStarThreeForm_oneForm, one_smul]
  · rw [hsd, neg_one_smul]
  · rw [one_smul]
  · rw [one_smul]

/-- **`ker_{L²} D⁺ ≅ (L² harmonic functions × L² harmonic one-forms) × L²-harmonic self-dual
two-forms`.** -/
def l2DiracKernelPlusEquiv (C : CylindricalEnd U Y g o h oY) :
    l2DiracKernelPlus g o ≃ₗ[ℝ]
      (l2ClosedFunctions g × l2HarmonicOneForms g o) × eigenspace (l2HarmonicStar g o) 1 where
  toFun φ :=
    ((⟨φ.1.1, (C.l2DiracKernelPlus_comp φ.2).1⟩,
      ⟨φ.1.2.1, (C.l2DiracKernelPlus_comp φ.2).2.1⟩),
      ⟨⟨φ.1.2.2.1, (C.l2DiracKernelPlus_comp φ.2).2.2.1⟩,
        mem_eigenspace_star _ 1
          (by rw [one_smul]; exact (C.l2DiracKernelPlus_comp φ.2).2.2.2.1)⟩)
  map_add' _ _ := Prod.ext (Prod.ext (Subtype.ext rfl) (Subtype.ext rfl))
    (Subtype.ext (Subtype.ext rfl))
  map_smul' _ _ := Prod.ext (Prod.ext (Subtype.ext rfl) (Subtype.ext rfl))
    (Subtype.ext (Subtype.ext rfl))
  invFun x := ⟨_, C.mem_l2DiracKernelPlus_of x.1.1.2 x.1.2.2 x.2.1.2
    (star_eq_of_mem_eigenspace x.2)⟩
  left_inv φ := by
    obtain ⟨-, -, -, -, h3, h4⟩ := C.l2DiracKernelPlus_comp φ.2
    apply Subtype.ext
    obtain ⟨⟨φ₀, φ₁, φ₂, φ₃, φ₄⟩, hφ⟩ := φ
    simp only at h3 h4 ⊢
    rw [neg_one_smul, neg_one_smul, h3, h4]
  right_inv _ := Prod.ext (Prod.ext (Subtype.ext rfl) (Subtype.ext rfl))
    (Subtype.ext (Subtype.ext rfl))

/-- **`ker_{L²} D⁻ ≅ (L² harmonic functions × L² harmonic one-forms) × L²-harmonic
anti-self-dual two-forms`.** -/
def l2DiracKernelMinusEquiv (C : CylindricalEnd U Y g o h oY) :
    l2DiracKernelMinus g o ≃ₗ[ℝ]
      (l2ClosedFunctions g × l2HarmonicOneForms g o) × eigenspace (l2HarmonicStar g o) (-1) where
  toFun φ :=
    ((⟨φ.1.1, (C.l2DiracKernelMinus_comp φ.2).1⟩,
      ⟨φ.1.2.1, (C.l2DiracKernelMinus_comp φ.2).2.1⟩),
      ⟨⟨φ.1.2.2.1, (C.l2DiracKernelMinus_comp φ.2).2.2.1⟩,
        mem_eigenspace_star _ (-1)
          (by rw [neg_one_smul]; exact (C.l2DiracKernelMinus_comp φ.2).2.2.2.1)⟩)
  map_add' _ _ := Prod.ext (Prod.ext (Subtype.ext rfl) (Subtype.ext rfl))
    (Subtype.ext (Subtype.ext rfl))
  map_smul' _ _ := Prod.ext (Prod.ext (Subtype.ext rfl) (Subtype.ext rfl))
    (Subtype.ext (Subtype.ext rfl))
  invFun x := ⟨_, C.mem_l2DiracKernelMinus_of x.1.1.2 x.1.2.2 x.2.1.2
    (star_eq_of_mem_eigenspace x.2)⟩
  left_inv φ := by
    obtain ⟨-, -, -, -, h3, h4⟩ := C.l2DiracKernelMinus_comp φ.2
    apply Subtype.ext
    obtain ⟨⟨φ₀, φ₁, φ₂, φ₃, φ₄⟩, hφ⟩ := φ
    simp only at h3 h4 ⊢
    rw [one_smul, one_smul, h3, h4]
  right_inv _ := Prod.ext (Prod.ext (Subtype.ext rfl) (Subtype.ext rfl))
    (Subtype.ext (Subtype.ext rfl))

/-- **The `L²` index of the signature operator is the `L²` signature.** If the spaces of `L²`
harmonic functions, one-forms and two-forms are finite-dimensional, then
`dim ker_{L²} D⁺ - dim ker_{L²} D⁻` equals the signature of the `L²` wedge pairing. -/
theorem l2DiracIndex_eq (C : CylindricalEnd U Y g o h oY)
    [FiniteDimensional ℝ (l2ClosedFunctions g)] [FiniteDimensional ℝ (l2HarmonicOneForms g o)]
    [FiniteDimensional ℝ (l2HarmonicTwoForms g o)] :
    (Module.finrank ℝ (l2DiracKernelPlus g o) : ℤ) - Module.finrank ℝ (l2DiracKernelMinus g o) =
      (sigPos (LinearMap.BilinMap.toQuadraticMap (l2HarmonicWedgePairing g o)) : ℤ) -
        sigNeg (LinearMap.BilinMap.toQuadraticMap (l2HarmonicWedgePairing g o)) := by
  rw [C.l2DiracKernelPlusEquiv.finrank_eq, C.l2DiracKernelMinusEquiv.finrank_eq,
    sigPos_l2HarmonicWedgePairing g o, sigNeg_l2HarmonicWedgePairing g o]
  simp only [Module.finrank_prod]
  push_cast
  ring

end CylindricalEnd

end L2Index

end IndexTheory

namespace IndexTheory

section IndexSignature

open DeRham IndexTheory.Topology

attribute [local instance] interiorOpensChartedSpace DeRham.interiorOpens_isManifoldSig
  DeRham.interiorOpens_sigmaCompactSig

variable {K : Type} [TopologicalSpace K] [ChartedSpace (EuclideanHalfSpace 4) K]
  [IsManifold (𝓡∂ 4) ∞ K] [T2Space K] [CompactSpace K]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (interiorOpens (n := 3) (M := K))}
  {o : ManifoldOrientation (𝓡∂ 4) K 4}
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}

/-- **T1, Hodge half: the boundary signature is the `L²` index of the signature operator** on
`int K` with a cylindrical end, given the regularity hypothesis (Weyl's lemma) and
finite-dimensionality of the `L²` harmonic functions and one-forms. -/
theorem CylindricalEnd.boundarySig_eq_l2DiracIndex
    (C : CylindricalEnd (interiorOpens (n := 3) (M := K)) Y g (interiorOrientation o) h oY)
    (hreg : WeakHarmonicTwoFormsSmooth g (interiorOrientation o))
    [FiniteDimensional ℝ (l2ClosedFunctions g)]
    [FiniteDimensional ℝ (l2HarmonicOneForms g (interiorOrientation o))] :
    boundarySignature o =
      (Module.finrank ℝ (l2DiracKernelPlus g (interiorOrientation o)) : ℤ) -
        Module.finrank ℝ (l2DiracKernelMinus g (interiorOrientation o)) := by
  have := C.finiteDimensional_l2Harmonic
  rw [C.l2DiracIndex_eq, C.boundarySig_eq_of_regular hreg]

end IndexSignature

end IndexTheory

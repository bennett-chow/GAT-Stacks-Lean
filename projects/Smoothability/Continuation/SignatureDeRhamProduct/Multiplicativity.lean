import Continuation.SignatureDeRhamProduct.Homotopy

/-! Integration of closed differential forms carries wedge to cup on cohomology. -/
noncomputable section
open Manifold DifferentialGeometry MeasureTheory
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

/-! ### Multiplicativity of the de Rham homomorphism -/

section Multiplicative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem wedge_zero_left_form {p q : ℕ} (β : DifferentialForm I M q) :
    DifferentialForm.wedge (0 : DifferentialForm I M p) β = 0 := by
  apply ContMDiffSection.ext
  intro x
  have zero_wedge (B : E [⋀^Fin q]→L[ℝ] ℝ) :
      ((0 : E [⋀^Fin p]→L[ℝ] ℝ) ∧[ℝ] B) = 0 := by
    rw [ContinuousAlternatingMap.wedgeProduct_eq_pairedWedge]
    exact ContinuousAlternatingMap.pairedWedge_zero_left _ _ _
  exact zero_wedge (β x)

theorem wedge_zero_right_form {p q : ℕ} (α : DifferentialForm I M p) :
    DifferentialForm.wedge α (0 : DifferentialForm I M q) = 0 := by
  apply ContMDiffSection.ext
  intro x
  have wedge_zero (A : E [⋀^Fin p]→L[ℝ] ℝ) :
      (A ∧[ℝ] (0 : E [⋀^Fin q]→L[ℝ] ℝ)) = 0 := by
    rw [ContinuousAlternatingMap.wedgeProduct_eq_pairedWedge]
    exact ContinuousAlternatingMap.pairedWedge_zero_right _ _ _
  exact wedge_zero (α x)

variable [BoundarylessManifold I M]

/-- The wedge product of closed forms is closed. -/
theorem exteriorDerivative_wedge_eq_zero {p q : ℕ} {α : DifferentialForm I M p}
    {β : DifferentialForm I M q} (hα : DifferentialForm.exteriorDerivative α = 0)
    (hβ : DifferentialForm.exteriorDerivative β = 0) :
    DifferentialForm.exteriorDerivative (DifferentialForm.wedge α β) = 0 := by
  apply ContMDiffSection.ext
  intro x
  ext v
  rw [DifferentialForm.exteriorDerivative_wedge_apply, hα, hβ, wedge_zero_left_form,
    wedge_zero_right_form]
  simp

/-- For closed forms, `I(α ∧ β)` and `I(α) ∪ I(β)` are cohomologous cocycles. -/
theorem smoothCocycleClass_wedgeForm_eq {n p q : ℕ} (h : p + q = n)
    {α : DifferentialForm I M p} {β : DifferentialForm I M q}
    (hα : DifferentialForm.exteriorDerivative α = 0)
    (hβ : DifferentialForm.exteriorDerivative β = 0)
    (x y : (smoothCoboundary (I := I) (M := M) n).ker)
    (hx : (x : SmoothCochain I M n) = deRhamCochainMap n (wedgeForm h α β))
    (hy : (y : SmoothCochain I M n) =
      cupTo n h (deRhamCochainMap p α) (deRhamCochainMap q β)) :
    smoothCocycleClass n x = smoothCocycleClass n y := by
  cases n with
  | zero =>
    congr 1
    apply Subtype.ext
    have e := deRhamCochainMap_wedgeForm_sub_cupTo_zero h α β
    rw [hα, hβ, homotopyCochain_zero_left, homotopyCochain_zero_right, smul_zero,
      add_zero] at e
    rw [hx, hy]
    exact sub_eq_zero.1 e
  | succ N =>
    refine (smoothCocycleClass_eq_iff N x y).2 ⟨homotopyCochain N p q h α β, ?_⟩
    have e := deRhamCochainMap_wedgeForm_sub_cupTo_succ h α β
    rw [hα, hβ, homotopyCochain_zero_left, homotopyCochain_zero_right, smul_zero,
      add_zero, add_zero] at e
    rw [hx, hy]
    exact e.symm

/-- **Multiplicativity of the de Rham homomorphism**: for closed forms `α ∈ Ω^p(M)` and
`β ∈ Ω^q(M)`, the de Rham homomorphism sends the class of `α ∧ β` to the cup product of the
classes of `α` and `β`. -/
theorem deRhamHom_wedge {p q : ℕ} (α : DifferentialForm I M p) (β : DifferentialForm I M q)
    (hα : DifferentialForm.exteriorDerivative α = 0)
    (hβ : DifferentialForm.exteriorDerivative β = 0) :
    deRhamHom (p + q) (DifferentialForm.closedFormToDeRham (p + q)
        ⟨DifferentialForm.wedge α β,
          LinearMap.mem_ker.2 (exteriorDerivative_wedge_eq_zero hα hβ)⟩) =
      smoothCohomologyCup p q (p + q) rfl
        (deRhamHom p (DifferentialForm.closedFormToDeRham p ⟨α, LinearMap.mem_ker.2 hα⟩))
        (deRhamHom q (DifferentialForm.closedFormToDeRham q ⟨β, LinearMap.mem_ker.2 hβ⟩)) := by
  rw [deRhamHom_mk _ _ (exteriorDerivative_wedge_eq_zero hα hβ), deRhamHom_mk _ _ hα,
    deRhamHom_mk _ _ hβ, smoothCohomologyCup_smoothCocycleClass]
  exact smoothCocycleClass_wedgeForm_eq rfl hα hβ _ _ (by rw [wedgeForm_rfl]) rfl

end Multiplicative

section TwoTwo

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]

/-- The case `p = q = 2`: the de Rham homomorphism carries the wedge product of closed
`2`-forms to the cup product `H² × H² → H⁴`. -/
theorem deRhamHom_wedge_two_two (α β : DifferentialForm I M 2)
    (hα : DifferentialForm.exteriorDerivative α = 0)
    (hβ : DifferentialForm.exteriorDerivative β = 0) :
    deRhamHom 4 (DifferentialForm.closedFormToDeRham 4
        ⟨DifferentialForm.wedge α β,
          LinearMap.mem_ker.2 (exteriorDerivative_wedge_eq_zero hα hβ)⟩) =
      smoothCohomologyCupTwoTwo (I := I) (M := M)
        (deRhamHom 2 (DifferentialForm.closedFormToDeRham 2 ⟨α, LinearMap.mem_ker.2 hα⟩))
        (deRhamHom 2 (DifferentialForm.closedFormToDeRham 2 ⟨β, LinearMap.mem_ker.2 hβ⟩)) :=
  deRhamHom_wedge α β hα hβ

end TwoTwo

end IndexTheory.DeRham

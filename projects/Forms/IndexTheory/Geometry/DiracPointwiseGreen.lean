import IndexTheory.Hodge.CylindricalEndL2Index

/-!
# Pointwise Green identity for the signature operator

On an oriented Riemannian four-manifold, `⟨Dα, β⟩ - ⟨α, Dβ⟩` is pointwise the density of
`dω(α, β)` for an explicit boundary three-form `ω`.
-/
noncomputable section

open Set Function Filter Manifold DifferentialGeometry MeasureTheory
open scoped Manifold ContDiff Topology BigOperators

namespace IndexTheory

/-! ### Pointwise Green identities for `d + δ` in dimension four (APS step A2.4, H4)

`⟨dα, β⟩ - ⟨α, δβ⟩` is the density of an exact four-form, in every degree; hence
`⟪Dα, β⟫ - ⟪α, Dβ⟫ = density (d ω(α, β))` for form tuples. -/

section PointwiseGreen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)

omit [BoundarylessManifold I M] in
private theorem pg_dens_wedge_star_zero (α γ : DifferentialForm I M 0) (x : M) :
    topFormDensity g o (DifferentialForm.wedge (k := 0) (l := 4) α
      (metricHodgeStarZeroForm4 g o γ)) x = metricExteriorInnerAt g x (α x) (γ x) := by
  rw [metricExteriorInnerAt_zeroForm g o (by norm_num) x]
  refine topFormDensity_eq_of_eq_smul g o _ x _ ?_
  refine ContinuousAlternatingMap.ext fun v => ?_
  change ContinuousAlternatingMap.wedgeProduct (m := 0) (n := 4) _ _ _ v = _
  rw [wedge_zero_four_apply, metricHodgeStarZeroForm4_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

omit [BoundarylessManifold I M] in
private theorem pg_dens_wedge_star_one (α γ : DifferentialForm I M 1) (x : M) :
    topFormDensity g o (DifferentialForm.wedge (k := 1) (l := 3) α
      (metricHodgeStarOneForm g o γ)) x = metricExteriorInnerAt g x (α x) (γ x) :=
  topFormDensity_eq_of_eq_smul g o _ x _ (wedge_metricHodgeStarOneForm_apply g o α γ x)

omit [BoundarylessManifold I M] in
private theorem pg_dens_wedge_star_two (α γ : DifferentialForm I M 2) (x : M) :
    topFormDensity g o (DifferentialForm.wedge (k := 2) (l := 2) α
      (metricHodgeStarTwoForm g o γ)) x = metricExteriorInnerAt g x (α x) (γ x) :=
  topFormDensity_eq_of_eq_smul g o _ x _ (wedge_metricHodgeStarTwoForm_apply g o α γ x)

omit [BoundarylessManifold I M] in
private theorem pg_dens_wedge_star_three (α γ : DifferentialForm I M 3) (x : M) :
    topFormDensity g o (DifferentialForm.wedge (k := 3) (l := 1) α
      (metricHodgeStarThreeForm g o γ)) x = metricExteriorInnerAt g x (α x) (γ x) :=
  topFormDensity_eq_of_eq_smul g o _ x _ (wedge_metricHodgeStarThreeForm_apply g o α γ x)

/-- Pointwise Green identity, functions: `⟨dα, β⟩ - ⟨α, δ₁β⟩ = dens d(α ∧ ⋆β)`. -/
theorem density_d_wedge_star_zero (α : DifferentialForm I M 0) (β : DifferentialForm I M 1)
    (x : M) :
    topFormDensity g o (DifferentialForm.exteriorDerivative
      (DifferentialForm.wedge (k := 0) (l := 3) α (metricHodgeStarOneForm g o β))) x =
      metricExteriorInnerAt g x (DifferentialForm.exteriorDerivative α x) (β x) -
        metricExteriorInnerAt g x (α x) (metricCodifferentialOneForm g o β x) := by
  have hd := DifferentialForm.exteriorDerivative_wedge α (metricHodgeStarOneForm g o β)
  have h₁ : finCongr (Nat.add_assoc 0 3 1) = Equiv.refl (Fin 4) := by ext i; rfl
  have h₂ : Fin.finAddFlipAssoc (m := 0) (p := 1) (n := 3) = Equiv.refl (Fin 4) := by
    ext i; rfl
  simp only [h₁, h₂, DifferentialForm.reindex_refl, pow_zero, one_smul] at hd
  have hstar : DifferentialForm.exteriorDerivative (metricHodgeStarOneForm g o β) =
      (-1 : ℝ) • metricHodgeStarZeroForm4 g o (metricCodifferentialOneForm g o β) := by
    rw [metricCodifferentialOneForm_apply, map_neg, metricHodgeStarZeroForm4_fourForm,
      neg_one_smul, neg_neg]
  rw [hd, topFormDensity_add, hstar, DifferentialForm.wedge_smul, topFormDensity_smul,
    pg_dens_wedge_star_one, pg_dens_wedge_star_zero]
  ring

/-- Pointwise Green identity, one-forms: `⟨dα, β⟩ - ⟨α, δ₂β⟩ = dens d(α ∧ ⋆β)`. -/
theorem density_d_wedge_star_one (α : DifferentialForm I M 1) (β : DifferentialForm I M 2)
    (x : M) :
    topFormDensity g o (DifferentialForm.exteriorDerivative
      (DifferentialForm.wedge (k := 1) (l := 2) α (metricHodgeStarTwoForm g o β))) x =
      metricExteriorInnerAt g x (DifferentialForm.exteriorDerivative α x) (β x) -
        metricExteriorInnerAt g x (α x) (metricCodifferentialTwoForm g o β x) := by
  have hd := DifferentialForm.exteriorDerivative_wedge α (metricHodgeStarTwoForm g o β)
  have h₁ : finCongr (Nat.add_assoc 1 2 1) = Equiv.refl (Fin 4) := by ext i; rfl
  have h₂ : Fin.finAddFlipAssoc (m := 1) (p := 1) (n := 2) = Equiv.refl (Fin 4) := by
    ext i; rfl
  simp only [h₁, h₂, DifferentialForm.reindex_refl, pow_one] at hd
  rw [hd, topFormDensity_add, topFormDensity_smul, ← metricHodgeStarOneForm_codifferential,
    pg_dens_wedge_star_two, pg_dens_wedge_star_one]
  ring

/-- Pointwise Green identity, two-forms: `⟨dα, β⟩ - ⟨α, δ₃β⟩ = dens d(α ∧ ⋆β)`. -/
theorem density_d_wedge_star_two (α : DifferentialForm I M 2) (β : DifferentialForm I M 3)
    (x : M) :
    topFormDensity g o (DifferentialForm.exteriorDerivative
      (DifferentialForm.wedge (k := 2) (l := 1) α (metricHodgeStarThreeForm g o β))) x =
      metricExteriorInnerAt g x (DifferentialForm.exteriorDerivative α x) (β x) -
        metricExteriorInnerAt g x (α x) (metricCodifferentialThreeForm g o β x) := by
  have hd := DifferentialForm.exteriorDerivative_wedge α (metricHodgeStarThreeForm g o β)
  have h₁ : finCongr (Nat.add_assoc 2 1 1) = Equiv.refl (Fin 4) := by ext i; rfl
  have h₂ : Fin.finAddFlipAssoc (m := 2) (p := 1) (n := 1) = Equiv.refl (Fin 4) := by
    ext i; rfl
  simp only [h₁, h₂, DifferentialForm.reindex_refl, neg_one_sq, one_smul] at hd
  have hstar : DifferentialForm.exteriorDerivative (metricHodgeStarThreeForm g o β) =
      (-1 : ℝ) • metricHodgeStarTwoForm g o (metricCodifferentialThreeForm g o β) := by
    rw [metricHodgeStarTwoForm_codifferential, neg_one_smul, neg_neg]
  rw [hd, topFormDensity_add, hstar, DifferentialForm.wedge_smul, topFormDensity_smul,
    pg_dens_wedge_star_three, pg_dens_wedge_star_two]
  ring

omit [FiniteDimensional ℝ E] [Nontrivial E] in
private theorem pg_d_neg {k : ℕ} (w : DifferentialForm I M k) :
    DifferentialForm.exteriorDerivative (-w) = -DifferentialForm.exteriorDerivative w :=
  (DifferentialForm.exteriorDerivativeLinearMap (IM := I) (M := M) k).map_neg w

/-- Pointwise Green identity, three-forms: `⟨dα, β⟩ - ⟨α, δ₄β⟩ = dens d(⋆β ∧ α)`. -/
theorem density_d_star_wedge_three (α : DifferentialForm I M 3) (β : DifferentialForm I M 4)
    (x : M) :
    topFormDensity g o (DifferentialForm.exteriorDerivative
      (DifferentialForm.wedge (k := 0) (l := 3) (metricHodgeStarFourForm g o β) α)) x =
      metricExteriorInnerAt g x (DifferentialForm.exteriorDerivative α x) (β x) -
        metricExteriorInnerAt g x (α x) (metricCodifferentialFourForm g o β x) := by
  have h0 := density_d_wedge_star_zero g o (metricHodgeStarFourForm g o β)
    (metricHodgeStarThreeForm g o α) x
  have hθ : metricHodgeStarOneForm g o (metricHodgeStarThreeForm g o α) = (-1 : ℝ) • α := by
    rw [metricHodgeStarOneForm_threeForm, neg_one_smul]
  rw [hθ, DifferentialForm.wedge_smul, DifferentialForm.exteriorDerivative_smul,
    topFormDensity_smul] at h0
  have hδ : metricHodgeStarFourForm g o (DifferentialForm.exteriorDerivative α) =
      metricCodifferentialOneForm g o (metricHodgeStarThreeForm g o α) := by
    rw [metricCodifferentialOneForm_apply, metricHodgeStarOneForm_threeForm, pg_d_neg, map_neg,
      neg_neg]
  have hδ' : metricHodgeStarThreeForm g o (metricCodifferentialFourForm g o β) =
      DifferentialForm.exteriorDerivative (metricHodgeStarFourForm g o β) := by
    rw [metricCodifferentialFourForm_apply, map_neg, metricHodgeStarThreeForm_oneForm, neg_neg]
  have e1 : metricExteriorInnerAt g x (DifferentialForm.exteriorDerivative α x) (β x) =
      metricExteriorInnerAt g x (metricCodifferentialOneForm g o (metricHodgeStarThreeForm g o α) x)
        (metricHodgeStarFourForm g o β x) := by
    rw [← metricExteriorInnerAt_hodgeStarFourForm g o (DifferentialForm.exteriorDerivative α) β x,
      hδ]
  have e2 : metricExteriorInnerAt g x (α x) (metricCodifferentialFourForm g o β x) =
      metricExteriorInnerAt g x (metricHodgeStarThreeForm g o α x)
        (DifferentialForm.exteriorDerivative (metricHodgeStarFourForm g o β) x) := by
    rw [← metricExteriorInnerAt_hodgeStarThreeForm g o α (metricCodifferentialFourForm g o β) x, hδ']
  rw [e1, e2, metricExteriorInnerAt_symm g x (metricCodifferentialOneForm g o _ x),
    metricExteriorInnerAt_symm g x (metricHodgeStarThreeForm g o α x)]
  linarith

/-- The pointwise total inner product `Σₖ ⟨αₖ, βₖ⟩_x` of form tuples. -/
def tupleInnerAt (x : M)
    (α β : DifferentialForm I M 0 × DifferentialForm I M 1 × DifferentialForm I M 2 ×
      DifferentialForm I M 3 × DifferentialForm I M 4) : ℝ :=
  metricExteriorInnerAt g x (α.1 x) (β.1 x) + metricExteriorInnerAt g x (α.2.1 x) (β.2.1 x) +
    metricExteriorInnerAt g x (α.2.2.1 x) (β.2.2.1 x) +
      metricExteriorInnerAt g x (α.2.2.2.1 x) (β.2.2.2.1 x) +
        metricExteriorInnerAt g x (α.2.2.2.2 x) (β.2.2.2.2 x)

/-- The half boundary form `Σₖ αₖ ∧ ⋆βₖ₊₁` (degree three uses `⋆β₄ ∧ α₃`). -/
def diracBoundaryHalf
    (α β : DifferentialForm I M 0 × DifferentialForm I M 1 × DifferentialForm I M 2 ×
      DifferentialForm I M 3 × DifferentialForm I M 4) : DifferentialForm I M 3 :=
  (DifferentialForm.wedge (k := 0) (l := 3) α.1 (metricHodgeStarOneForm g o β.2.1) :
      DifferentialForm I M 3) +
    (DifferentialForm.wedge (k := 1) (l := 2) α.2.1 (metricHodgeStarTwoForm g o β.2.2.1) :
      DifferentialForm I M 3) +
    (DifferentialForm.wedge (k := 2) (l := 1) α.2.2.1 (metricHodgeStarThreeForm g o β.2.2.2.1) :
      DifferentialForm I M 3) +
    (DifferentialForm.wedge (k := 0) (l := 3) (metricHodgeStarFourForm g o β.2.2.2.2) α.2.2.2.1 :
      DifferentialForm I M 3)

private theorem pg_half
    (α β : DifferentialForm I M 0 × DifferentialForm I M 1 × DifferentialForm I M 2 ×
      DifferentialForm I M 3 × DifferentialForm I M 4) (x : M) :
    topFormDensity g o (DifferentialForm.exteriorDerivative (diracBoundaryHalf g o α β)) x =
      (metricExteriorInnerAt g x (DifferentialForm.exteriorDerivative α.1 x) (β.2.1 x) -
        metricExteriorInnerAt g x (α.1 x) (metricCodifferentialOneForm g o β.2.1 x)) +
      (metricExteriorInnerAt g x (DifferentialForm.exteriorDerivative α.2.1 x) (β.2.2.1 x) -
        metricExteriorInnerAt g x (α.2.1 x) (metricCodifferentialTwoForm g o β.2.2.1 x)) +
      (metricExteriorInnerAt g x (DifferentialForm.exteriorDerivative α.2.2.1 x) (β.2.2.2.1 x) -
        metricExteriorInnerAt g x (α.2.2.1 x) (metricCodifferentialThreeForm g o β.2.2.2.1 x)) +
      (metricExteriorInnerAt g x (DifferentialForm.exteriorDerivative α.2.2.2.1 x) (β.2.2.2.2 x) -
        metricExteriorInnerAt g x (α.2.2.2.1 x) (metricCodifferentialFourForm g o β.2.2.2.2 x)) := by
  have hdadd : ∀ a b : DifferentialForm I M 3, DifferentialForm.exteriorDerivative (a + b) =
      DifferentialForm.exteriorDerivative a + DifferentialForm.exteriorDerivative b :=
    fun a b => (DifferentialForm.exteriorDerivativeLinearMap (IM := I) (M := M) 3).map_add a b
  unfold diracBoundaryHalf
  rw [hdadd, hdadd, hdadd, topFormDensity_add, topFormDensity_add, topFormDensity_add]
  rw [← density_d_wedge_star_zero g o, ← density_d_wedge_star_one g o,
    ← density_d_wedge_star_two g o, ← density_d_star_wedge_three g o]

/-- The boundary form of the signature operator: `ω(α, β) = Σₖ (αₖ ∧ ⋆βₖ₊₁ - βₖ ∧ ⋆αₖ₊₁)`. -/
def diracBoundaryForm
    (α β : DifferentialForm I M 0 × DifferentialForm I M 1 × DifferentialForm I M 2 ×
      DifferentialForm I M 3 × DifferentialForm I M 4) : DifferentialForm I M 3 :=
  diracBoundaryHalf g o α β - diracBoundaryHalf g o β α

/-- **Pointwise Green identity for `D = d + δ`**: `⟪Dα, β⟫ - ⟪α, Dβ⟫ = dens d ω(α, β)`. -/
theorem density_d_diracBoundaryForm
    (α β : DifferentialForm I M 0 × DifferentialForm I M 1 × DifferentialForm I M 2 ×
      DifferentialForm I M 3 × DifferentialForm I M 4) (x : M) :
    topFormDensity g o (DifferentialForm.exteriorDerivative (diracBoundaryForm g o α β)) x =
      tupleInnerAt g x ((signatureComplex4 g o).dirac α) β -
        tupleInnerAt g x α ((signatureComplex4 g o).dirac β) := by
  have hdsub : ∀ a b : DifferentialForm I M 3, DifferentialForm.exteriorDerivative (a - b) =
      DifferentialForm.exteriorDerivative a + (-1 : ℝ) • DifferentialForm.exteriorDerivative b :=
    fun a b => by
      rw [neg_one_smul, ← sub_eq_add_neg]
      exact (DifferentialForm.exteriorDerivativeLinearMap (IM := I) (M := M) 3).map_sub a b
  unfold diracBoundaryForm
  rw [hdsub, topFormDensity_add, topFormDensity_smul, pg_half, pg_half]
  obtain ⟨a₀, a₁, a₂, a₃, a₄⟩ := α
  obtain ⟨b₀, b₁, b₂, b₃, b₄⟩ := β
  simp only [tupleInnerAt, signatureComplex4_dirac_apply, DifferentialForm.add_apply,
    metricExteriorInnerAt_add_left]
  have r1 : ∀ {k : ℕ} (u v w : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ),
      metricExteriorInnerAt g x u (v + w) = metricExteriorInnerAt g x u v +
        metricExteriorInnerAt g x u w := fun u v w => by
    rw [metricExteriorInnerAt_symm, metricExteriorInnerAt_add_left, metricExteriorInnerAt_symm g x v,
      metricExteriorInnerAt_symm g x w]
  simp only [r1]
  have s0 := metricExteriorInnerAt_symm g x (metricCodifferentialOneForm g o a₁ x) (b₀ x)
  have s1 := metricExteriorInnerAt_symm g x (metricCodifferentialTwoForm g o a₂ x) (b₁ x)
  have s2 := metricExteriorInnerAt_symm g x (metricCodifferentialThreeForm g o a₃ x) (b₂ x)
  have s3 := metricExteriorInnerAt_symm g x (metricCodifferentialFourForm g o a₄ x) (b₃ x)
  have t0 := metricExteriorInnerAt_symm g x (a₁ x) (DifferentialForm.exteriorDerivative b₀ x)
  have t1 := metricExteriorInnerAt_symm g x (a₂ x) (DifferentialForm.exteriorDerivative b₁ x)
  have t2 := metricExteriorInnerAt_symm g x (a₃ x) (DifferentialForm.exteriorDerivative b₂ x)
  have t3 := metricExteriorInnerAt_symm g x (a₄ x) (DifferentialForm.exteriorDerivative b₃ x)
  linarith

end PointwiseGreen

end IndexTheory

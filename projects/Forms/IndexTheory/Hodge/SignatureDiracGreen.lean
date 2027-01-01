import IndexTheory.Hodge.CylindricalEndL2Index

/-!
# Green's formula for the signature operator

The exterior derivative and codifferential are formally adjoint in degrees two and three on a
closed oriented Riemannian four-manifold; together with the lower degrees, the signature operator
`D = d + δ` is symmetric for the total `L²` pairing of forms.
-/
noncomputable section

open Set Function Filter Manifold DifferentialGeometry MeasureTheory
open scoped Manifold ContDiff Topology BigOperators

namespace IndexTheory

/-! ### Green's formula for `d` in degrees two and three, and for `D = d + δ` (closed four-manifolds)

Completes `metricFormL2Inner_d_zero_of_isCompact` / `metricFormL2Inner_d_one_of_isCompact`: on a
closed oriented Riemannian four-manifold `⟨dα, β⟩ = ⟨α, δβ⟩` in every degree, hence the signature
operator `D = d + δ` of `signatureComplex4` is formally self-adjoint for the total `L²` pairing. -/

open DifferentialGeometry.Integral.Measure

section GreenFour

variable {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ U] [T2Space U] [SigmaCompactSpace U]
  [CompactSpace U]

private local instance : MeasurableSpace U := borel U
private local instance : BorelSpace U := ⟨rfl⟩

variable (g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U)
  (o : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4)

local notation "Ω" k => DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U k

omit [T2Space U] [SigmaCompactSpace U] in
private theorem gr_cpt {k : ℕ} (α : Ω k) : IsCompact (closure {x | α x ≠ 0}) :=
  isCompact_univ.of_isClosed_subset isClosed_closure (subset_univ _)

/-- **Green's formula on two-forms** (closed manifold): `⟨dα, β⟩ = ⟨α, δ₃β⟩`. -/
theorem metricFormL2Inner_d_two (α : Ω 2) (β : Ω 3) :
    metricFormL2Inner g (DifferentialForm.exteriorDerivative α) β =
      metricFormL2Inner g α (metricCodifferentialThreeForm g o β) := by
  have : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := U) g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hst := integralTopForm_d_eq_zero_of_isCompact (n := 3) g o
    (DifferentialForm.wedge (k := 2) (l := 1) α (metricHodgeStarThreeForm g o β)) (gr_cpt _)
  have hd := DifferentialForm.exteriorDerivative_wedge α (metricHodgeStarThreeForm g o β)
  have h₁ : finCongr (Nat.add_assoc 2 1 1) = Equiv.refl (Fin 4) := by ext i; rfl
  have h₂ : Fin.finAddFlipAssoc (m := 2) (p := 1) (n := 1) = Equiv.refl (Fin 4) := by
    ext i; rfl
  simp only [h₁, h₂, DifferentialForm.reindex_refl, neg_one_sq, one_smul] at hd
  rw [hd, integralTopForm_add_of_compactSpace] at hst
  have e1 : integralTopForm g o (DifferentialForm.wedge (k := 3) (l := 1)
      (DifferentialForm.exteriorDerivative α) (metricHodgeStarThreeForm g o β)) =
      metricFormL2Inner g (DifferentialForm.exteriorDerivative α) β :=
    integralTopForm_wedge_metricHodgeStarThreeForm g o _ β
  have hstar : DifferentialForm.exteriorDerivative (metricHodgeStarThreeForm g o β) =
      (-1 : ℝ) • metricHodgeStarTwoForm g o (metricCodifferentialThreeForm g o β) := by
    rw [metricHodgeStarTwoForm_codifferential, neg_one_smul, neg_neg]
  have e2 : integralTopForm g o (DifferentialForm.wedge (k := 2) (l := 2) α
      (DifferentialForm.exteriorDerivative (metricHodgeStarThreeForm g o β))) =
      -metricFormL2Inner g α (metricCodifferentialThreeForm g o β) := by
    rw [hstar, DifferentialForm.wedge_smul, integralTopForm_smul,
      integralTopForm_wedge_metricHodgeStarTwoForm]
    ring
  rw [e1, e2] at hst
  linarith

omit [T2Space U] [SigmaCompactSpace U] [CompactSpace U] in
private theorem gr_d_neg {k : ℕ} (w : Ω k) :
    DifferentialForm.exteriorDerivative (-w) = -DifferentialForm.exteriorDerivative w :=
  (DifferentialForm.exteriorDerivativeLinearMap (IM := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := U)
    k).map_neg w

omit [CompactSpace U] in
private theorem gr_inner_neg_right {k : ℕ} (α β : Ω k) :
    metricFormL2Inner g α (-β) = -metricFormL2Inner g α β := by
  rw [← neg_one_smul ℝ β, metricFormL2Inner_smul_right, neg_one_mul]

/-- **Green's formula on three-forms** (closed manifold): `⟨dα, β⟩ = ⟨α, δ₄β⟩`. -/
theorem metricFormL2Inner_d_three (α : Ω 3) (β : Ω 4) :
    metricFormL2Inner g (DifferentialForm.exteriorDerivative α) β =
      metricFormL2Inner g α (metricCodifferentialFourForm g o β) := by
  have h4 : metricFormL2Inner g (DifferentialForm.exteriorDerivative α) β =
      metricFormL2Inner g (metricHodgeStarFourForm g o (DifferentialForm.exteriorDerivative α))
        (metricHodgeStarFourForm g o β) := by
    simp only [metricFormL2Inner, metricExteriorInnerAt_hodgeStarFourForm]
  have hδ : metricHodgeStarFourForm g o (DifferentialForm.exteriorDerivative α) =
      metricCodifferentialOneForm g o (metricHodgeStarThreeForm g o α) := by
    rw [metricCodifferentialOneForm_apply, metricHodgeStarOneForm_threeForm, gr_d_neg, map_neg,
      neg_neg]
  have hG := metricFormL2Inner_d_zero_of_isCompact g o (gr_cpt (metricHodgeStarFourForm g o β))
    (gr_cpt _) (metricHodgeStarThreeForm g o α)
  have h1 : metricFormL2Inner g (DifferentialForm.exteriorDerivative (metricHodgeStarFourForm g o β))
      (metricHodgeStarThreeForm g o α) =
      metricFormL2Inner g (metricHodgeStarOneForm g o
        (DifferentialForm.exteriorDerivative (metricHodgeStarFourForm g o β))) (-α) := by
    rw [← metricHodgeStarOneForm_threeForm g o α, metricFormL2Inner_hodgeStarOneForm]
  rw [h4, hδ, metricFormL2Inner_symm, ← hG, h1, gr_inner_neg_right, metricFormL2Inner_symm,
    metricCodifferentialFourForm_apply, gr_inner_neg_right]

/-- The total `L²` pairing `Σₖ ⟨φₖ, ψₖ⟩` of form tuples `(φ₀, …, φ₄)`. -/
def totalL2Inner (φ ψ : (Ω 0) × (Ω 1) × (Ω 2) × (Ω 3) × (Ω 4)) : ℝ :=
  metricFormL2Inner g φ.1 ψ.1 + metricFormL2Inner g φ.2.1 ψ.2.1 +
    metricFormL2Inner g φ.2.2.1 ψ.2.2.1 + metricFormL2Inner g φ.2.2.2.1 ψ.2.2.2.1 +
      metricFormL2Inner g φ.2.2.2.2 ψ.2.2.2.2

/-- **The signature operator is formally self-adjoint** on a closed oriented Riemannian
four-manifold: `⟨Dφ, ψ⟩ = ⟨φ, Dψ⟩` for the total `L²` pairing. -/
theorem totalL2Inner_dirac (φ ψ : (Ω 0) × (Ω 1) × (Ω 2) × (Ω 3) × (Ω 4)) :
    totalL2Inner g ((signatureComplex4 g o).dirac φ) ψ =
      totalL2Inner g φ ((signatureComplex4 g o).dirac ψ) := by
  obtain ⟨a, b, c, e, f⟩ := φ
  obtain ⟨a', b', c', e', f'⟩ := ψ
  simp only [totalL2Inner, signatureComplex4_dirac_apply, metricFormL2Inner_add_left,
    metricFormL2Inner_add_right]
  have g0 := metricFormL2Inner_d_zero_of_isCompact g o (gr_cpt a) (gr_cpt _) b'
  have g0' := metricFormL2Inner_d_zero_of_isCompact g o (gr_cpt a') (gr_cpt _) b
  have g1 := metricFormL2Inner_d_one_of_isCompact g o (gr_cpt b) (gr_cpt _) c'
  have g1' := metricFormL2Inner_d_one_of_isCompact g o (gr_cpt b') (gr_cpt _) c
  have g2 := metricFormL2Inner_d_two g o c e'
  have g2' := metricFormL2Inner_d_two g o c' e
  have g3 := metricFormL2Inner_d_three g o e f'
  have g3' := metricFormL2Inner_d_three g o e' f
  rw [metricFormL2Inner_symm g (DifferentialForm.exteriorDerivative a'), metricFormL2Inner_symm g a']
    at g0'
  rw [metricFormL2Inner_symm g (DifferentialForm.exteriorDerivative b'), metricFormL2Inner_symm g b']
    at g1'
  rw [metricFormL2Inner_symm g (DifferentialForm.exteriorDerivative c'), metricFormL2Inner_symm g c']
    at g2'
  rw [metricFormL2Inner_symm g (DifferentialForm.exteriorDerivative e'), metricFormL2Inner_symm g e']
    at g3'
  linarith

end GreenFour

end IndexTheory

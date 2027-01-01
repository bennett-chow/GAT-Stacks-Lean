import IndexTheory.Geometry.CollarColumnStrong
import IndexTheory.Hodge.WeylGlue

/-!
# Compact-test Green identity and smooth weak signature solutions

The manifold need not be compact. Compact support is required only of the test
tuple, so these results apply to the open interior of a compact APS domain.
-/
noncomputable section
open Set Filter Bundle Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace IndexTheory

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [SigmaCompactSpace M]
  (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4)
local notation "FormsM" => DifferentialForm (𝓡 4) M 0 × DifferentialForm (𝓡 4) M 1 ×
  DifferentialForm (𝓡 4) M 2 × DifferentialForm (𝓡 4) M 3 × DifferentialForm (𝓡 4) M 4
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "μ" => riemannianVolumeMeasure (I := 𝓡 4) (M := M) g

omit [T2Space M] [SigmaCompactSpace M] in
private theorem boundaryForm_eq_zero_of_right (α β : FormsM) {x : M}
    (hβ : β.1 x = 0 ∧ β.2.1 x = 0 ∧ β.2.2.1 x = 0 ∧ β.2.2.2.1 x = 0 ∧ β.2.2.2.2 x = 0) :
    diracBoundaryForm g o α β x = 0 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := hβ
  have z1 := metricHodgeStarOneForm_apply_eq_zero g o h1
  have z2 := metricHodgeStarTwoForm_apply_eq_zero g o h2
  have z3 := metricHodgeStarThreeForm_apply_eq_zero g o h3
  have z4 := metricHodgeStarFourForm_apply_eq_zero g o h4
  unfold diracBoundaryForm diracBoundaryHalf
  simp only [DifferentialForm.sub_apply, DifferentialForm.add_apply,
    wedge_apply_eq_zero_of_right _ _ z1, wedge_apply_eq_zero_of_right _ _ z2,
    wedge_apply_eq_zero_of_right _ _ z3, wedge_apply_eq_zero_of_left _ _ z4,
    wedge_apply_eq_zero_of_left _ _ h0, wedge_apply_eq_zero_of_left _ _ h1,
    wedge_apply_eq_zero_of_left _ _ h2, wedge_apply_eq_zero_of_right _ _ h3,
    add_zero, smul_zero]

omit [T2Space M] [SigmaCompactSpace M] in
private theorem tupleInnerAt_eq_zero_of_right (α β : FormsM) {x : M}
    (hβ : β.1 x = 0 ∧ β.2.1 x = 0 ∧ β.2.2.1 x = 0 ∧ β.2.2.2.1 x = 0 ∧ β.2.2.2.2 x = 0) :
    tupleInnerAt g x α β = 0 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := hβ
  simp only [tupleInnerAt, h0, h1, h2, h3, h4, metricExteriorInnerAt_symm g x _ 0, metricExteriorInnerAt_zero_left, add_zero]

/-- Green symmetry for the signature operator against a compactly supported smooth test
on a possibly noncompact oriented four-manifold. -/
theorem integral_dirac_symmetric_of_compactSupport (Φ Ψ : FormsM)
    {F : Set M} (hF : IsCompact F) (hΨ : TupleVanishesOn Ψ Fᶜ) :
    (∫ x, tupleInnerAt g x ((signatureComplex4 g o).dirac Φ) Ψ ∂μ) =
      ∫ x, tupleInnerAt g x Φ ((signatureComplex4 g o).dirac Ψ) ∂μ := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hDΨ := hΨ.dirac g o hF.isClosed.isOpen_compl
  have hi (α β : FormsM) (hβ : TupleVanishesOn β Fᶜ) :
      Integrable (fun x => tupleInnerAt g x α β) μ := by
    apply (Collar.continuous_tupleInnerAt_of_smooth α β).integrable_of_hasCompactSupport
    exact HasCompactSupport.intro hF fun x hx => tupleInnerAt_eq_zero_of_right g α β (hβ x hx)
  have hs : IsCompact (closure {x | diracBoundaryForm g o Φ Ψ x ≠ 0}) := by
    refine hF.of_isClosed_subset isClosed_closure (closure_minimal ?_ hF.isClosed)
    intro x hx
    by_contra hxf
    exact hx (boundaryForm_eq_zero_of_right g o Φ Ψ (hΨ x hxf))
  have hStokes := integralTopForm_d_eq_zero_of_isCompact (n := 3) g o
    (diracBoundaryForm g o Φ Ψ) hs
  have he : integralTopForm g o (DifferentialForm.exteriorDerivative (diracBoundaryForm g o Φ Ψ)) =
      ∫ x, tupleInnerAt g x ((signatureComplex4 g o).dirac Φ) Ψ -
        tupleInnerAt g x Φ ((signatureComplex4 g o).dirac Ψ) ∂μ :=
    integral_congr_ae (Eventually.of_forall fun x => density_d_diracBoundaryForm g o Φ Ψ x)
  rw [he, integral_sub (hi _ _ hΨ) (hi _ _ hDΨ), sub_eq_zero] at hStokes
  exact hStokes

private def tupleCutoff (χ : M → ℝ) (hχ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ) (Φ : FormsM) : FormsM :=
  (Weyl.formCutoff χ hχ Φ.1, Weyl.formCutoff χ hχ Φ.2.1, Weyl.formCutoff χ hχ Φ.2.2.1,
    Weyl.formCutoff χ hχ Φ.2.2.2.1, Weyl.formCutoff χ hχ Φ.2.2.2.2)

omit [T2Space M] [SigmaCompactSpace M] in
private theorem tupleCutoff_vanishes (χ : M → ℝ) (hχ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ)
    (Φ : FormsM) : TupleVanishesOn (tupleCutoff χ hχ Φ) (tsupport χ)ᶜ := by
  intro x hx
  have hz : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [tupleCutoff, Weyl.formCutoff_apply, hz, zero_smul]

/-- A smooth tuple satisfying every compactly supported weak Dirac test is an actual
solution of `DΦ=0`; no compactness assumption on the ambient manifold is needed. -/
theorem dirac_eq_zero_of_compactTests (Φ : FormsM)
    (hweak : ∀ Ψ : FormsM, ∀ F : Set M, IsCompact F → TupleVanishesOn Ψ Fᶜ →
      (∫ x, tupleInnerAt g x Φ ((signatureComplex4 g o).dirac Ψ) ∂μ) = 0) :
    (signatureComplex4 g o).dirac Φ = 0 := by
  let A := (signatureComplex4 g o).dirac Φ
  have hv : TupleVanishesOn A univ := by
    intro x _
    let f : SmoothBumpFunction (𝓡 4) x := Classical.arbitrary _
    let := riemannianVolumeMeasure_isOpenPosMeasure (I := 𝓡 4) (M := M) g
    let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
    let Ψ := tupleCutoff f f.contMDiff A
    have hΨ := tupleCutoff_vanishes f f.contMDiff A
    have he := integral_dirac_symmetric_of_compactSupport g o Φ Ψ f.hasCompactSupport.isCompact hΨ
    rw [hweak Ψ (tsupport f) f.hasCompactSupport.isCompact hΨ] at he
    have hpair (y : M) : tupleInnerAt g y A Ψ = f y * tupleInnerAt g y A A :=
      Collar.tupleInnerAt_eq_mul_self_of_smul (g := g) ⟨rfl, rfl, rfl, rfl, rfl⟩
    have hzero : (∫ y, f y * tupleInnerAt g y A A ∂μ) = 0 := by
      change (∫ y, tupleInnerAt g y A Ψ ∂μ) = 0 at he
      simpa only [hpair] using he
    have hcont : Continuous (fun y => f y * tupleInnerAt g y A A) :=
      f.contMDiff.continuous.mul (Collar.continuous_tupleInnerAt_of_smooth A A)
    have hnn (y : M) : 0 ≤ f y * tupleInnerAt g y A A :=
      mul_nonneg f.nonneg (Collar.tupleInnerAt_self_nonneg (g := g) y A)
    have hint : Integrable (fun y => f y * tupleInnerAt g y A A) μ :=
      hcont.integrable_of_hasCompactSupport (f.hasCompactSupport.mul_right)
    have hae := (integral_eq_zero_iff_of_nonneg hnn hint).mp hzero
    have hfzero := (hcont.ae_eq_iff_eq μ continuous_const).mp hae
    have hx := congrFun hfzero x
    simp only [f.eq_one, one_mul] at hx
    exact Collar.tupleVanishesOn_of_tupleInnerAt_self_eq_zero (g := g) hx x (mem_singleton x)
  change A = 0
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · exact ContMDiffSection.ext fun x => (hv x (mem_univ x)).1
  · exact ContMDiffSection.ext fun x => (hv x (mem_univ x)).2.1
  · exact ContMDiffSection.ext fun x => (hv x (mem_univ x)).2.2.1
  · exact ContMDiffSection.ext fun x => (hv x (mem_univ x)).2.2.2.1
  · exact ContMDiffSection.ext fun x => (hv x (mem_univ x)).2.2.2.2

end IndexTheory

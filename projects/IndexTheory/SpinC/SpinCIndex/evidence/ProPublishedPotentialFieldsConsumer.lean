import SpinCIndex.evidence.ProPublishedPositiveSquareConsumer
import DifferentialGeometry.Bundle.ContinuousLinearMapSection.ParametricSmoothness

/-! Actual complex endomorphism fields for the original perturbed Dirac square.
Their smoothness as Hom-bundle sections is derived from the published smooth
curvature action, rather than added as a new geometric assumption. -/

noncomputable section
open Bundle DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open IndexTheory.Index IndexTheory.Index.Spin4
open IndexTheory.Index.Spin4.VariationWeitzenbock4
open IndexTheory.Index.Spin4.IntrinsicCurvatureAction4
open IndexTheory.Index.DeterminantCurvatureVariation4
open scoped Manifold ContDiff

namespace IndexTheory.SpinCIndex.ProPublishedPotentialFieldsConsumer

variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ k, ∀ v : EuclideanSpace ℝ (Fin 4), ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q k y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet k))
  (β : SmoothRealOneForm (I := I) (M := M))

/-- Original positive complex potential, with actual determinant curvature. -/
def actualPositivePotential (x : M) : C.positiveCore.Fiber x →L[ℂ] C.positiveCore.Fiber x :=
  ((metricScalarAt g x : ℂ) / 4) • ContinuousLinearMap.id ℂ _ +
    (1 / 2 : ℂ) • (positiveTwoFormAction (complexFormCoordinates
      (curvatureForm g q hm hq β x)
      (fun a => ((q (C.indexAt x) x).toContinuousLinearEquiv g).symm
        (EuclideanSpace.single a 1)))).toContinuousLinearMap

/-- Original negative complex potential, with the same determinant curvature. -/
def actualNegativePotential (x : M) : C.negativeCore.Fiber x →L[ℂ] C.negativeCore.Fiber x :=
  ((metricScalarAt g x : ℂ) / 4) • ContinuousLinearMap.id ℂ _ +
    (1 / 2 : ℂ) • (negativeTwoFormAction (complexFormCoordinates
      (curvatureForm g q hm hq β x)
      (fun a => ((q (C.indexAt x) x).toContinuousLinearEquiv g).symm
        (EuclideanSpace.single a 1)))).toContinuousLinearMap

theorem actualPositivePotential_apply (x : M) (v : C.positiveCore.Fiber x) :
    actualPositivePotential g q hm hq β x v = ((metricScalarAt g x : ℂ) / 4) • v +
      (1 / 2 : ℂ) • metricTwoFormPlus g q x (curvatureForm g q hm hq β x) v := rfl

theorem actualNegativePotential_apply (x : M) (v : C.negativeCore.Fiber x) :
    actualNegativePotential g q hm hq β x v = ((metricScalarAt g x : ℂ) / 4) • v +
      (1 / 2 : ℂ) • metricTwoFormMinus g q x (curvatureForm g q hm hq β x) v := rfl

private local instance : FiniteDimensional ℝ positiveSpinors :=
  FiniteDimensional.trans ℝ ℂ positiveSpinors
private local instance : FiniteDimensional ℝ negativeSpinors :=
  FiniteDimensional.trans ℝ ℂ negativeSpinors

variable [I.Boundaryless]

/-- Smoothness of the entire positive Hom field, not just one chosen evaluation. -/
theorem actualPositivePotential_smooth :
    ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun x => (⟨x, (actualPositivePotential g q hm hq β x).restrictScalars ℝ⟩ :
        TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
          (fun x => C.positiveCore.Fiber x →L[ℝ] C.positiveCore.Fiber x))) := by
  have h := contMDiff_clm_section_of_apply (F₂ := positiveSpinors)
    (fun p : M × ℝ => (actualPositivePotential g q hm hq β p.1).restrictScalars ℝ) (by
      intro Y
      have hY := (PerturbedSpinorEnergy4.contMDiff_potential g q hm hq β Y).comp
        (contMDiff_fst (I := I) (J := 𝓘(ℝ, ℝ)) (M := M) (N := ℝ))
      convert hY using 1
      funext p
      apply congrArg (fun v : C.positiveCore.Fiber p.1 =>
        (⟨p.1, v⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber))
      change actualPositivePotential g q hm hq β p.1 (Y p.1) =
        PerturbedSpinorEnergy4.potential g q hm hq β p.1 (Y p.1)
      simp only [actualPositivePotential_apply, PerturbedSpinorEnergy4.potential,
        ← Complex.coe_smul, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_one])
  exact h.comp (contMDiff_id.prodMk (contMDiff_const (c := (0 : ℝ))))

/-- The negative Hom field is smooth by the same actual curvature-section action. -/
theorem actualNegativePotential_smooth :
    ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun x => (⟨x, (actualNegativePotential g q hm hq β x).restrictScalars ℝ⟩ :
        TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
          (fun x => C.negativeCore.Fiber x →L[ℝ] C.negativeCore.Fiber x))) := by
  have h := contMDiff_clm_section_of_apply (F₂ := negativeSpinors)
    (fun p : M × ℝ => (actualNegativePotential g q hm hq β p.1).restrictScalars ℝ) (by
      intro Y
      have hF := (smoothTwoFormMinus g q hm hq (curvatureSection g q hm hq β) Y).contMDiff
      have hY := (((metricScalar_smooth g).div_const 4).smul_section Y.contMDiff |>.add_section
        ((contMDiff_const (c := (1 / 2 : ℝ))).smul_section hF)).comp (contMDiff_fst (I := I) (J := 𝓘(ℝ, ℝ)) (M := M) (N := ℝ))
      convert hY using 1
      funext p
      apply congrArg (fun v : C.negativeCore.Fiber p.1 =>
        (⟨p.1, v⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber))
      change actualNegativePotential g q hm hq β p.1 (Y p.1) =
        (metricScalarAt g p.1 / 4 : ℝ) • Y p.1 + (1 / 2 : ℝ) •
          metricTwoFormMinus g q p.1 (curvatureForm g q hm hq β p.1) (Y p.1)
      simp only [actualNegativePotential_apply, ← Complex.coe_smul,
        Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_one])
  exact h.comp (contMDiff_id.prodMk (contMDiff_const (c := (0 : ℝ))))

#check @actualPositivePotential
#print axioms actualPositivePotential
#check @actualNegativePotential
#print axioms actualNegativePotential
#check @actualPositivePotential_apply
#print axioms actualPositivePotential_apply
#check @actualNegativePotential_apply
#print axioms actualNegativePotential_apply
#check @actualPositivePotential_smooth
#print axioms actualPositivePotential_smooth
#check @actualNegativePotential_smooth
#print axioms actualNegativePotential_smooth

end IndexTheory.SpinCIndex.ProPublishedPotentialFieldsConsumer

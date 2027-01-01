import Continuation.SignatureCoordinateDivergence.TestFlux
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

/-! Testing the chart scalar Laplacian against a weakly differentiable value. -/
noncomputable section
open Bundle Filter Set TopologicalSpace MeasureTheory Smoothability DifferentialGeometry
open DifferentialGeometry.Geometry.Connection TauCeti TauCeti.Manifold
open scoped Manifold ContDiff Topology Distributions
namespace DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

/-- Integration by parts with the actual metric density, native scalar Laplacian, and weak
model derivative of u. The flux in each summand is J times the inverse Gram matrix applied
to the differential of φ, as given by chartTestFlux_apply. -/
theorem integral_chartTestPullback_laplacian_mul_eq_neg
    (g : SmoothRiemannianMetric I M) (a : M) {Ω : Opens E}
    (ht : (Ω : Set E) ⊆ (extChartAt I a).target) (φ : 𝓓(Ω, ℝ))
    {u : E → ℝ} {U : E → E →L[ℝ] ℝ}
    (hu : HasWeakFDerivOn (Module.finBasis ℝ E).addHaar Ω u U) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let χ := extChartAt I a
    let b := Module.finBasis ℝ E
    (∫ y in (Ω : Set E), chartVolumeDensity (I := I) a (χ.symm y) *
        laplacian (LeviCivita g) g (chartTestPullback a ht φ) (χ.symm y) * u y ∂b.addHaar) =
      -(∫ y in (Ω : Set E), ∑ i, chartTestFlux g a ht φ i y * U y (b i) ∂b.addHaar) := by
  classical
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let χ := extChartAt I a
  let b := Module.finBasis ℝ E
  let μ := b.addHaar
  let P := chartTestFlux g a ht φ
  let L := fun y : E => chartVolumeDensity (I := I) a (χ.symm y) *
    laplacian (LeviCivita g) g (chartTestPullback a ht φ) (χ.symm y)
  have hL (y : E) (hy : y ∈ Ω) : L y = ∑ i, lineDeriv ℝ (P i : E → ℝ) y (b i) := by
    refine (chartVolumeDensity_mul_laplacian_chartTestPullback g a ht φ hy).trans ?_
    apply Finset.sum_congr rfl
    intro i _
    exact ((P i).contDiff.differentiable (by simp) y).lineDeriv_eq_fderiv.symm
  have hleft (i : Fin (Module.finrank ℝ E)) :
      IntegrableOn (fun y => lineDeriv ℝ (P i : E → ℝ) y (b i) * u y) Ω μ :=
    (integrable_lineDeriv_smul_of_locallyIntegrableOn hu.locallyIntegrableOn
      (P i) (b i)).integrableOn
  have hright (i : Fin (Module.finrank ℝ E)) :
      IntegrableOn (fun y => P i y * U y (b i)) Ω μ :=
    (integrable_smul_of_locallyIntegrableOn (hu.hasWeakLineDerivOn (b i)).locallyIntegrableOn_deriv
      (P i)).integrableOn
  have hpart (i : Fin (Module.finrank ℝ E)) :
      (∫ y in (Ω : Set E), lineDeriv ℝ (P i : E → ℝ) y (b i) * u y ∂μ) =
        -(∫ y in (Ω : Set E), P i y * U y (b i) ∂μ) := by
    calc
      _ = ∫ y, lineDeriv ℝ (P i : E → ℝ) y (b i) * u y ∂μ :=
        setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul (P i) (b i)
      _ = -(∫ y, P i y * U y (b i) ∂μ) :=
        (hu.hasWeakLineDerivOn (b i)).integral_lineDeriv_smul_eq_neg_integral_smul (P i)
      _ = _ := congrArg Neg.neg
        (setIntegral_smul_eq_integral_smul (μ := μ) (w := fun y => U y (b i)) (P i)).symm
  change (∫ y in (Ω : Set E), L y * u y ∂μ) =
    -(∫ y in (Ω : Set E), ∑ i, P i y * U y (b i) ∂μ)
  calc
    _ = ∫ y in (Ω : Set E), ∑ i, lineDeriv ℝ (P i : E → ℝ) y (b i) * u y ∂μ := by
      apply setIntegral_congr_fun Ω.isOpen.measurableSet
      intro y hy
      change L y * u y = ∑ i, lineDeriv ℝ (P i : E → ℝ) y (b i) * u y
      rw [hL y hy, Finset.sum_mul]
    _ = ∑ i, ∫ y in (Ω : Set E), lineDeriv ℝ (P i : E → ℝ) y (b i) * u y ∂μ :=
      integral_finsetSum _ fun i _ => hleft i
    _ = ∑ i, -(∫ y in (Ω : Set E), P i y * U y (b i) ∂μ) :=
      Finset.sum_congr rfl fun i _ => hpart i
    _ = _ := by rw [Finset.sum_neg_distrib, integral_finsetSum _ fun i _ => hright i]

end DifferentialGeometry.Geometry.Operator

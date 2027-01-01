/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.PositiveSourceIshiiChartVolume

/-! # The native forced Ricci-flow weak form reduces to Euclidean Ishii -/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Integral.Measure RicciFlow.Geometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The only remaining analytic input is the Euclidean continuous forced
viscosity-to-distribution implication. All coordinate coefficients, density
weights, Ricci volume signs, localization and temporal restriction are derived
for the original flow; no kernel, mass or growth assumption is introduced. -/
theorem ishiiHeatSupersolutionStatement_of_euclidean
    (hIshii : EuclideanIshiiSupersolutionStatement (E := E)) :
    IshiiHeatSupersolutionStatement (E := E) (M := M) := by
  intro G a b hab hflow V B hV hB hvis ψ hψ hψc hψs hψ0
  have hψg : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (uncurry ψ) := by
    apply contMDiff_of_tsupport
    intro p hp
    exact hψ.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds (hψs hp))
  have hψall (t : ℝ) (x : M) : 0 ≤ ψ t x := by
    by_cases ht : t ∈ Ioo a b
    · exact hψ0 t ht x
    · have hz : ψ t x = 0 := image_eq_zero_of_notMem_tsupport
        (f := uncurry ψ) (x := (t,x)) (fun h => ht (hψs h).1)
      rw [hz]
  have hh := positiveSourceIshii_weak_form_of_chart_tests G V B (Ioo a b)
    (fun α η hη hηc hηs hη0 => positiveSourceIshii_chart_weak_form hIshii hab hflow hV hB hvis
      α hη hηc hηs hη0) hψg hψc hψs hψall
  have hzψ (t : ℝ) (ht : t ∉ Icc a b) (x : M) : ψ t x = 0 :=
    image_eq_zero_of_notMem_tsupport (f := uncurry ψ) (x := (t,x))
      (fun h => ht (Ioo_subset_Icc_self (hψs h).1))
  have hzW (t : ℝ) (ht : t ∉ Icc a b) (x : M) : positiveSourceIshiiWeakOperator G ψ t x = 0 :=
    image_eq_zero_of_notMem_tsupport (f := uncurry (positiveSourceIshiiWeakOperator G ψ)) (x :=
      (t,x))
      (fun h => ht (Ioo_subset_Icc_self (hψs (positiveSourceIshiiWeakOperator_support G ψ h)).1))
  have heV : (∫ t in Icc a b, ∫ x, V t x*positiveSourceIshiiWeakOperator G ψ t x
      ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (G t)) =
      ∫ t, ∫ x, V t x*positiveSourceIshiiWeakOperator G ψ t x
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (G t) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    simp only [hzW t ht,mul_zero,integral_zero]
  have heB : (∫ t in Icc a b, ∫ x, B t x*ψ t x
      ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (G t)) =
      ∫ t, ∫ x, B t x*ψ t x ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (G t) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    simp only [hzψ t ht,mul_zero,integral_zero]
  change (∫ t in Icc a b, ∫ x, V t x*positiveSourceIshiiWeakOperator G ψ t x
    ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (G t)) +
    (∫ t in Icc a b, ∫ x, B t x*ψ t x ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (G t)) ≤ 0
  rw [heV,heB]
  exact hh.2.2.2.2

end RicciFlow.VolumeDichotomy

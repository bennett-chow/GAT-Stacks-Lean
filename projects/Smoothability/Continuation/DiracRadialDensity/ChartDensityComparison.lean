import Continuation.SpinCCompatibility.VolumeChartCompatibility

/-! The actual coordinate densities differ by their fixed model-basis determinant. -/
noncomputable section
open Bundle Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates Smoothability.SpinSpinCCompatibility
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The chosen model basis contributes a fixed, explicit determinant factor to chart density. -/
theorem chartDensity_eq_basis_det_mul_chartVolumeDensity
    (g : SmoothRiemannianMetric I M) (a x : M) (hx : x ∈ (chartAt H a).source) :
    let _ : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    chartDensity g a x =
      |(Module.finBasis ℝ E).det (chartModelBasis E)| *
        TauCeti.chartVolumeDensity (I := I) a x := by
  let _ : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  dsimp only
  rw [chartDensity, donorChartGram_eq, gramDet_change_basis (Module.finBasis ℝ E),
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
    ← acceptedChartGram_eq g a x hx, ← TauCeti.chartVolumeDensity_def]

/-- Smoothness of the same raw chart density follows from the exact basis comparison. -/
theorem contMDiffOn_chartDensity (g : SmoothRiemannianMetric I M) (a : M) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (chartDensity g a) (chartAt H a).source := by
  let _ : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsManifold I (∞ + 1) M := by
    simpa using (inferInstance : IsManifold I ∞ M)
  have hc : ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun x => |(Module.finBasis ℝ E).det (chartModelBasis E)| *
        TauCeti.chartVolumeDensity (I := I) a x) (chartAt H a).source :=
    contMDiffOn_const.mul (TauCeti.contMDiffOn_chartVolumeDensity (I := I) (n := ∞) a)
  exact hc.congr (fun x hx => chartDensity_eq_basis_det_mul_chartVolumeDensity g a x hx)

end DifferentialGeometry.Integral.Measure

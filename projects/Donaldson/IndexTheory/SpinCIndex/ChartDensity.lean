import DifferentialGeometry.Analysis.Integration.Measure.ParamDensitySmoothness

/-! # Normalized metric density on the actual chart

Normalize the SAME parametrization density by its positive center value.
The resulting density and inverse square root are smooth and positive on the
actual source, with center value one. No unit raw density is assumed.
-/

noncomputable section
open Bundle Set DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual normalized metric density and its inverse square root are
positive and smooth on every supplied genuine chart containing zero. -/
theorem normalizedChartDensity_regular
    (g : SmoothRiemannianMetric I M)
    (Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞) (h₀ : (0 : E) ∈ Φ.source) :
    let J := fun v => paramDensity g Φ v / paramDensity g Φ 0
    J 0 = 1 ∧ (∀ v ∈ Φ.source, 0 < J v) ∧ ContDiffOn ℝ ∞ J Φ.source ∧
      ContDiffOn ℝ ∞ (fun v => (Real.sqrt (J v))⁻¹) Φ.source ∧
      (Real.sqrt (J 0))⁻¹ = 1 := by
  let Φ₁ : PartialDiffeomorph 𝓘(ℝ, E) I E M 1 :=
    { toPartialEquiv := Φ.toPartialEquiv
      open_source := Φ.open_source
      open_target := Φ.open_target
      contMDiffOn_toFun := Φ.contMDiffOn_toFun.of_le (by simp)
      contMDiffOn_invFun := Φ.contMDiffOn_invFun.of_le (by simp) }
  have hpos : ∀ v ∈ Φ.source, 0 < paramDensity g Φ v :=
    fun v hv => paramDensity_pos g Φ₁ hv
  have hd : ContDiffOn ℝ ∞ (paramDensity g Φ) Φ.source :=
    contDiffOn_paramDensity g Φ₁ Φ.open_source (fun _ hz => hz)
      (by simpa using Φ.contMDiffOn)
  let J := fun v => paramDensity g Φ v / paramDensity g Φ 0
  have hJ0 : J 0 = 1 := div_self (hpos 0 h₀).ne'
  have hJpos : ∀ v ∈ Φ.source, 0 < J v := fun v hv => div_pos (hpos v hv) (hpos 0 h₀)
  have hJ : ContDiffOn ℝ ∞ J Φ.source := hd.div_const _
  refine ⟨hJ0, hJpos, hJ, ?_, ?_⟩
  · exact (hJ.sqrt (fun v hv => (hJpos v hv).ne')).inv
      (fun v hv => (Real.sqrt_pos.mpr (hJpos v hv)).ne')
  · change (Real.sqrt (J 0))⁻¹ = 1
    rw [hJ0, Real.sqrt_one, inv_one]

end IndexTheory.SpinCIndex

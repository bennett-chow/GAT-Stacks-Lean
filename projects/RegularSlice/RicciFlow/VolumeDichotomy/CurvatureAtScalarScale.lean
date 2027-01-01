/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.ScalarScaleRadius
import RicciFlow.VolumeDichotomy.ScalarScaleDerivatives

/-! # Curvature at the scalar scale, Proposition 2.1 of the manuscript -/

noncomputable section
open MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The uniform scalar gap, curvature radius, all spatial derivatives and the
scalar time derivative. The threshold, relative cutoff, radius coefficient
and derivative constants precede the quantifiers over time and space. -/
theorem curvature_at_scalar_scale_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn) :
    ∃ m f₀ σ c C : ℝ, ∃ Cj : ℕ → ℝ,
      0 < m ∧ 0 < f₀ ∧ 0 < σ ∧ 0 < c ∧ 0 < C ∧ (∀ j, 0 < Cj j) ∧
      (∀ x, m ≤ metricScalarAt g x) ∧ ∀ (t : ℝ) (x : M), t < 1 →
      f₀ ≤ f (canonicalReferencePoint hn t x) →
      metricScalarAt g (canonicalReferencePoint hn t x) ≤ σ * f (canonicalReferencePoint hn t x) →
      let S := scalarCanonicalScalar hn t x
      ENNReal.ofReal (c / Real.sqrt S) ≤ parabolicCurvatureRadius hn t x ∧
        AdmissibleCurvatureCylinderAt hn t x (c / Real.sqrt S) ∧
        (∀ j : ℕ, scalarScaleRmDerivativeNorm hn j t x ≤ Cj j * S^((1 : ℝ) + (j : ℝ)/2)) ∧
        |deriv (fun s => scalarCanonicalScalar hn s x) t| ≤ C * S^2 := by
  have : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; decide⟩
  obtain ⟨m, f₀, σ, c, hm, hf₀, hσ, hc, hlower, hregion⟩ :=
    zero_avr_scalar_scale_cylinders hn hdim hzero κ hcompare hreg hexclude
  obtain ⟨A, hA⟩ := exists_standardLocalShi (I := I) (M := M)
  let Cj := fun j : ℕ => max 1 (A j) / c^(2+j)
  let D := (Module.finrank ℝ E : ℝ)^6 * (max 1 (A 2) / c^4) +
    2 * (Module.finrank ℝ E : ℝ)^4 * (max 1 (A 0) / c^2)^2
  have hCj (j : ℕ) : 0 < Cj j := div_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    (pow_pos hc _)
  refine ⟨m, f₀, σ, c, max 1 D, Cj, hm, hf₀, hσ, hc, lt_of_lt_of_le zero_lt_one
    (le_max_left _ _), hCj, hlower, ?_⟩
  intro t x ht hfx hsx
  obtain ⟨hS, _, hcyl⟩ := hregion t x ht hfx hsx
  refine ⟨hcyl.le_parabolicCurvatureRadius, hcyl,
    allOrders_of_admissibleAt_scalarScale hn A hA ht x hc hS hcyl, ?_⟩
  exact (scalarTimeDerivative_of_admissibleAt_scalarScale hn A hA ht x hc hS hcyl).trans
    (mul_le_mul_of_nonneg_right (le_max_right 1 D) (sq_nonneg _))

end RicciFlow.VolumeDichotomy

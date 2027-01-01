/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedScalarCollarOriginal
import RicciFlow.VolumeDichotomy.SignedActualScalarSwitch

/-! # The true correction pairing with the scalar collar paid uniformly -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual QV pairing plus the scalar base can be replaced by the true
exterior scalar - cost pairing with one O(1) constant uniform in ε and T≥4.
The outer radius is removed at each positive regularizer and fixed temperature,
as in the manuscript. No independent primitive or reaction hypothesis occurs. -/
theorem original_signed_correction_exterior_scalar_pairing_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0) (hLW : LiWangMomentStatement g f)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ c : ℝ, 0 < c ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) c)
    {K : ℝ} (hK : 0 ≤ K) (α : ℝ)
    {p : ℝ} (hp : 0 ≤ p) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hpos : ∀ s, 0 < h s) (hslope : ∀ s ≥ 3, -s * deriv h s / h s = p) :
    ∀ᶠ P : ℝ in atTop,
      let ρ := 1/Real.sqrt P
      let δ := 1/(Real.sqrt P)^3
      ∃ F₀ : ℝ, ∀ F ≥ F₀, ∀ J : ℝ → ℝ, SignedJoiningProfile ρ J →
        ∀ A : ℝ, 0 ≤ A → A ≤ K * P →
          ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Ioc 0 δ,
            ∃ V : C^∞⟮𝓘(ℝ, E), M; ℝ⟯,
              (V : M → ℝ) = signedGlobalCorrection g f h J P A α ρ δ F ε ∧
              ∀ T ≥ (4:ℝ),
                let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
                let band := {x | metricScalarAt g x ≤ 4}
                let η := signedPotentialCutoff f (F + 1)
                let ψ := fun l : ℕ => gaussianRadialSmoothTest f gaussianExhaustionCutoff
                  gaussianExhaustionCutoff.contDiff T (l + 1 : ℕ)
                ∀ᶠ l : ℕ in atTop,
                  |(∫ x, calibrationOperator g f V x * ψ l x ∂μ) +
                    (1 - ρ) * (∫ x in band, scalarWeightDensity g f h T x * ψ l x ∂μ) -
                    (∫ x in band, η x * scalarCollarExteriorDensity g f h J
                      P A α ρ δ ε T x * ψ l x ∂μ)| ≤ C := by
  filter_upwards [original_signed_scalar_switch_pairing_of_zero_avr hn hdim hzero hLW κ
    hcompare hreg hexclude hvol hK α] with P hP
  intro ρ δ
  obtain ⟨F₀,hfamily⟩ := hP
  refine ⟨F₀,?_⟩
  intro F hF J hJ A hA hAK
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  obtain ⟨C,hC,hcollar⟩ := original_signed_exterior_scalar_pairing_collar_cost hn hdim
    hzero κ hcompare hreg hexclude hp hh hpos hslope J P A α ρ δ F (5 * ρ) (by positivity)
  refine ⟨C + 1,by linarith,?_⟩
  intro ε hε
  obtain ⟨W,hW,hsize,hswitch⟩ := hfamily F hF J hJ A hA hAK ε hε
  obtain ⟨V,hV,hlimit⟩ := hswitch h hh
  refine ⟨V,hV,?_⟩
  intro T hT μ band η ψ
  let H := fun s : ℝ => h s * Real.smoothTransition (4 - s)
  let D := scalarCollarSwitchDensity g f W H T
  have hlim := hlimit T (by linarith : (1:ℝ) ≤ T)
  change Tendsto (fun l => (∫ x, calibrationOperator g f V x * ψ l x ∂μ) -
    ∫ x, D x * ψ l x ∂μ) atTop (𝓝 0) at hlim
  have habs := hlim.abs
  simp only [abs_zero] at habs
  have hsmall : ∀ᶠ l : ℕ in atTop,
      |(∫ x, calibrationOperator g f V x * ψ l x ∂μ) - ∫ x, D x * ψ l x ∂μ| < 1 :=
    habs.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))
  filter_upwards [hsmall,hcollar] with l hl hc
  have hbound := hc T hT ε hε W hW (fun x => by
    rw [abs_of_nonneg (hsize x).1]
    exact (hsize x).2)
  change |(∫ x, D x * ψ l x ∂μ) +
    (1 - ρ) * (∫ x in band, scalarWeightDensity g f h T x * ψ l x ∂μ) -
    (∫ x in band, η x * scalarCollarExteriorDensity g f h J
      P A α ρ δ ε T x * ψ l x ∂μ)| ≤ C at hbound
  have he : (∫ x, calibrationOperator g f V x * ψ l x ∂μ) +
      (1 - ρ) * (∫ x in band, scalarWeightDensity g f h T x * ψ l x ∂μ) -
      (∫ x in band, η x * scalarCollarExteriorDensity g f h J P A α ρ δ ε T x * ψ l x ∂μ) =
      ((∫ x, calibrationOperator g f V x * ψ l x ∂μ) - ∫ x, D x * ψ l x ∂μ) +
      ((∫ x, D x * ψ l x ∂μ) +
        (1 - ρ) * (∫ x in band, scalarWeightDensity g f h T x * ψ l x ∂μ) -
        (∫ x in band, η x * scalarCollarExteriorDensity g f h J
          P A α ρ δ ε T x * ψ l x ∂μ)) := by ring
  rw [he]
  exact ((abs_add_le _ _).trans (add_le_add hl.le hbound)).trans_eq (by ring)

end RicciFlow.VolumeDichotomy

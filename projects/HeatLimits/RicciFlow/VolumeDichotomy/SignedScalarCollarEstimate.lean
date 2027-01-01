/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedScalarCollarSwitch
import RicciFlow.VolumeDichotomy.SignedScalarTestRemoval

/-! # Conditional original compact estimate from the true exterior pairing -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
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

/-- The only signed input is the upper bound for the actual exterior scalar
pairing. The collar and switching cost are absorbed in one constant before
temperature and regularization. The output uses the original pointwise
differential operator and the full Gaussian scalar base,
and the finite regularization - error coefficient is exactly R(T) + 1. -/
theorem original_signed_compact_estimate_of_exterior_scalar_pairing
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
        ∀ A : ℝ, 0 ≤ A → A ≤ K * P → ∀ Cext : ℝ, 0 ≤ Cext →
          ∃ C : ℝ, 0 ≤ C ∧ ∀ T ≥ (4:ℝ),
            let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
            let band := {x | metricScalarAt g x ≤ 4}
            let G := gaussianWeight (f : M → ℝ) T
            let ψ := fun l : ℕ => gaussianRadialSmoothTest f gaussianExhaustionCutoff
              gaussianExhaustionCutoff.contDiff T (l + 1 : ℕ)
            ∀ error R : ℝ, 0 ≤ error →
              (∀ ε ∈ Ioc 0 δ, ∀ᶠ l : ℕ in atTop,
                (∫ x in band, signedPotentialCutoff f (F + 1) x *
                  scalarCollarExteriorDensity g f h J P A α ρ δ ε T x * ψ l x ∂μ) ≤
                    Cext + Cext * error + R * ε) →
              ∀ ε ∈ Ioc 0 δ, ∀ᶠ l : ℕ in atTop,
                let V := signedGlobalCorrection g f h J P A α ρ δ F ε
                (∫ x, ((1 - metricScalarAt g x) * V x - signedScalarDriftAt g f V x) *
                  ψ l x ∂μ) +
                  (1 - ρ) * (∫ x in band, scalarWeightDensity g f h T x * G x ∂μ) ≤
                    C + C * error + (R + 1) * ε := by
  filter_upwards [original_signed_correction_exterior_scalar_pairing_of_zero_avr hn hdim
    hzero hLW κ hcompare hreg hexclude hvol hK α hp hh hpos hslope] with P hP
  intro ρ δ
  obtain ⟨F₀,hfamily⟩ := hP
  refine ⟨F₀,?_⟩
  intro F hF J hJ A hA hAK Cext hCext
  obtain ⟨D,hD,hcorrection⟩ := hfamily F hF J hJ A hA hAK
  let C := Cext + D
  refine ⟨C,add_nonneg hCext hD,?_⟩
  intro T hT μ band G ψ error R herror hexterior
  let V := signedGlobalCorrection g f h J P A α ρ δ F
  let Bε := fun ε l => ∫ x,
    ((1 - metricScalarAt g x) * V ε x - signedScalarDriftAt g f (V ε) x) * ψ l x ∂μ
  apply original_compact_signed_scalar_test_removal hn hdim hzero hLW κ hcompare hreg
    hexclude hp hh hpos hslope hT ρ (C + C * error) R Bε
  intro ε hε
  obtain ⟨V',hV,hpair⟩ := hcorrection ε hε
  filter_upwards [hpair T hT,hexterior ε hε] with l hpairing hext
  have hop : Bε ε l = ∫ x, calibrationOperator g f V' x * ψ l x ∂μ := by
    have hfun : V ε = (V' : M → ℝ) := hV.symm
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      have he := calibrationOperator_eq_of_smooth_germ g f V' (x := x)
        V'.contMDiff.contMDiffAt EventuallyEq.rfl
      change ((1 - metricScalarAt g x) * V ε x -
        signedScalarDriftAt g f (V ε) x) * ψ l x =
        calibrationOperator g f V' x * ψ l x
      rw [hfun]
      exact congrArg (fun z : ℝ => z * ψ l x) he.symm
  change |(∫ x, calibrationOperator g f V' x * ψ l x ∂μ) +
    (1 - ρ) * (∫ x in band, scalarWeightDensity g f h T x * ψ l x ∂μ) -
    (∫ x in band, signedPotentialCutoff f (F + 1) x * scalarCollarExteriorDensity g f h J
      P A α ρ δ ε T x * ψ l x ∂μ)| ≤ D at hpairing
  have hupper := (le_abs_self _).trans hpairing
  change Bε ε l + (1 - ρ) * (∫ x in band, scalarWeightDensity g f h T x * ψ l x ∂μ) ≤ _
  rw [hop]
  have hcost := mul_nonneg hD herror
  dsimp only [C]
  nlinarith only [hupper,hext,hcost]

end RicciFlow.VolumeDichotomy

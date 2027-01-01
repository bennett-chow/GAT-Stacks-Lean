/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedScalarCollarPairing

/-! # The actual exterior scalar pairing with its compact collar paid -/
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

/-- The true switched buffered - primitive pairing plus the original scalar base
equals the true exterior scalar - cost pairing up to one O(1) collar error.
The constant and outer - radius threshold precede T and ε. No derivatives of W
are bounded or assumed. -/
theorem original_signed_exterior_scalar_pairing_collar_cost
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    {p : ℝ} (hp : 0 ≤ p) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hpos : ∀ s, 0 < h s) (hslope : ∀ s ≥ 3, -s * deriv h s / h s = p)
    (J : ℝ → ℝ) (P A α ρ δ F B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ l : ℕ in atTop,
      ∀ T ≥ (4:ℝ), ∀ ε ∈ Ioc 0 δ, ∀ W : C^∞⟮𝓘(ℝ, E), M; ℝ⟯,
        (W : M → ℝ) = signedBufferedPrimitive g f J P A α ρ δ F ε →
        (∀ x, |W x| ≤ B) →
        let H := fun s : ℝ => h s * Real.smoothTransition (4 - s)
        let D := scalarCollarSwitchDensity g f W H T
        let η := signedPotentialCutoff f (F + 1)
        let band := {x | metricScalarAt g x ≤ 4}
        let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
        let ψ := gaussianRadialSmoothTest f gaussianExhaustionCutoff
          gaussianExhaustionCutoff.contDiff T (l + 1 : ℕ)
        |(∫ x, D x * ψ x ∂μ) + (1 - ρ) * (∫ x in band, scalarWeightDensity g f h T x * ψ x ∂μ) -
          ∫ x in band, η x * scalarCollarExteriorDensity g f h J P A α ρ δ ε T x * ψ x ∂μ| ≤ C := by
  obtain ⟨L,hL,hcore⟩ := original_signed_scalar_core_cost_of_zero_avr hn hdim hzero κ
    hcompare hreg hexclude hp hh hpos hslope (F + 1)
  obtain ⟨D,hD,hcollar⟩ := actual_scalar_switch_potential_collar_bound g f hn hdim h hh F
  refine ⟨D * B+|1 - ρ| *L,by positivity,?_⟩
  filter_upwards [hcollar] with l hl
  intro T hT ε _hε W hW hsize H dens η band μ ψ
  have hcompact := gaussianRadialSmoothTest_compactSupport hn hdim gaussianExhaustionCutoff
    gaussianExhaustionCutoff.contDiff (fun _ hz => gaussianExhaustionCutoff_vanishes hz) T
    (show (0:ℝ) < ((l + 1 : ℕ):ℝ) by positivity)
  have he := integral_scalar_collar_reconstruction g f hn h J hh
    P A α ρ δ F ε T W ψ hW hcompact
  rw [he]
  have hc := hl W B T hB hT hsize
  have hb := hcore T hT l
  change |∫ x in band, scalarCollarInnerComplement f F x*
    scalarWeightDensity g f h T x * ψ x ∂μ| ≤ L at hb
  exact (abs_add_le _ _).trans (add_le_add hc (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)))

end RicciFlow.VolumeDichotomy

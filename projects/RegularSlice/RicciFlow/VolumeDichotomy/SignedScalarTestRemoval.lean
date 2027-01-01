/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedLowScalarTesting
import RicciFlow.VolumeDichotomy.SignedGaussianCutoffLimit

/-! # Removing the radial test from the scalar part of the compact signed estimate -/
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

/-- It suffices to test both the signed regularized operator and the original scalar
density with the *same* compact radial Gaussian. At fixed positive ε the difference
of the scalar integrals costs at most ε eventually in the outer radius. Thus the
same finite regularization-error constant, increased by one, works for every ε. -/
theorem original_compact_signed_scalar_test_removal
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0) (hLW : LiWangMomentStatement g f)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    {p : ℝ} (hp : 0 ≤ p) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hpos : ∀ s, 0 < h s)
    (hslope : ∀ s ≥ 3, -s * deriv h s / h s = p) {T : ℝ} (hT : 4 ≤ T)
    (ρ D R : ℝ) (Bε : ℝ → ℕ → ℝ) {δ : ℝ} :
    let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
    let band := {x | metricScalarAt g x ≤ 4}
    let G := gaussianWeight (f : M → ℝ) T
    let B := scalarWeightDensity g f h T
    let ψ := fun l : ℕ => gaussianRadialSmoothTest f gaussianExhaustionCutoff
      gaussianExhaustionCutoff.contDiff T (l+1 : ℕ)
    (∀ ε ∈ Ioc 0 δ, ∀ᶠ l : ℕ in atTop,
      Bε ε l + (1-ρ)*(∫ x in band, B x*ψ l x ∂μ) ≤ D+R*ε) →
    ∀ ε ∈ Ioc 0 δ, ∀ᶠ l : ℕ in atTop,
      Bε ε l + (1-ρ)*(∫ x in band, B x*G x ∂μ) ≤ D+(R+1)*ε := by
  intro μ band G B ψ hcompact ε hε
  obtain ⟨_,hlim⟩ := original_signed_scalar_band_test_limit_of_zero_avr hn hdim hzero hLW κ
    hcompare hreg hexclude hp hh hpos hslope hT
  have ht := hlim.const_mul (1-ρ)
  let L := (1-ρ)*(∫ x in band, B x*G x ∂μ)
  have hε' : L-ε < L := sub_lt_self L hε.1
  have hnear := ht.eventually (lt_mem_nhds hε')
  filter_upwards [hcompact ε hε,hnear] with l hl hh'
  change L-ε < (1-ρ)*(∫ x in band, B x*ψ l x ∂μ) at hh'
  change Bε ε l + L ≤ _
  linarith only [hl,hh']

end RicciFlow.VolumeDichotomy

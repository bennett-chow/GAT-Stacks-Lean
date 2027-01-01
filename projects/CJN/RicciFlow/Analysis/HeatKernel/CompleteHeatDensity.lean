/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.HeatKernel.RegularExhaustionCompleteMass
import RicciFlow.Analysis.HeatKernel.RegularExhaustionKernelPositivity
import RicciFlow.Analysis.HeatKernel.RegularExhaustionKernelInitial
import DifferentialGeometry.Analysis.Integration.Measure.ModelChange

/-!
# A positive conservative smooth complete heat density

In dimension at least two, completeness and a global Ricci lower bound give an
actual density with positivity, smoothness, the geometric heat equation,
symmetry, mass one, convolution, and the compact-test initial limit. The proof
transports the constructed exhaustion density and actual volume across a
linear model equivalence. The universe scope matches the exhaustion APIs.
Gaussian estimates and the one-dimensional endpoint are separate.
-/
noncomputable section
namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet
open _root_.Manifold Set Filter _root_.MeasureTheory
open scoped _root_.Manifold ContDiff ENNReal _root_.Topology
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem exists_positive_conservative_heat_density
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (a : ℝ) (ha : 0 < a)
    (hRic : ricciBoundedBelowOn g univ (-((Module.finrank ℝ E - 1 : ℕ) : ℝ) * a)) :
    ∃ ρ : ℝ → M → M → ℝ,
      (∀ t, 0 < t → ∀ x y, 0 < ρ t x y) ∧
      (∀ t, 0 < t → ∀ x, ContMDiff I 𝓘(ℝ, ℝ) ∞ (ρ t x)) ∧
      (∀ x, ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => ρ p.1 x p.2) (Ioi 0 ×ˢ univ)) ∧
      (∀ t, 0 < t → ∀ x y, HasDerivAt (fun s => ρ s x y)
        (laplacian (LeviCivita g) g (ρ t x) y) t) ∧
      (∀ t, 0 < t → ∀ x y, ρ t x y = ρ t y x) ∧
      (∀ t, 0 < t → ∀ x, (∫⁻ y, ENNReal.ofReal (ρ t x y)
        ∂riemannianVolumeMeasure I M g) = 1) ∧
      (∀ s, 0 < s → ∀ t, 0 < t → ∀ x y,
        Integrable (fun z => ρ s x z * ρ t z y) (riemannianVolumeMeasure I M g)) ∧
      (∀ s, 0 < s → ∀ t, 0 < t → ∀ x y,
        ρ (s + t) x y = ∫ z, ρ s x z * ρ t z y ∂riemannianVolumeMeasure I M g) ∧
      (∀ x (φ : M → ℝ), Continuous φ → HasCompactSupport φ →
        Tendsto (fun t => ∫ y, φ y ∂(riemannianVolumeMeasure I M g).withDensity
          (fun y => ENNReal.ofReal (ρ t x y))) (𝓝[>] 0) (𝓝 (φ x))) := by
  let m := Module.finrank ℝ E - 1
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hdim : Module.finrank ℝ E = m + 1 := by dsimp [m]; omega
  have hF : Module.finrank ℝ (MorseModel (m + 1)) = m + 1 := by
    simp only [MorseModel, Module.finrank_pi, Fintype.card_fin]
  let e : E ≃L[ℝ] MorseModel (m + 1) :=
    (LinearEquiv.ofFinrankEq E (MorseModel (m + 1)) (hdim.trans hF.symm)).toContinuousLinearEquiv
  let J := I.transContinuousLinearEquiv e
  let h := g.transContinuousLinearEquiv e
  have hh : RiemannianMetricComplete h :=
    DifferentialGeometry.Geometry.Metric.riemannianMetricComplete_pullbackMetricCross hg
      (ContinuousLinearEquiv.toTransContinuousLinearEquiv (n := ∞) I M e).symm
  have hRic' : ricciBoundedBelowOn h univ (-(m : ℝ) * a) :=
    g.ricciBoundedBelowOn_transContinuousLinearEquiv e hRic
  let ρ := regularExhaustionHeatDensity J h
  have hμ : riemannianVolumeMeasure J M h = riemannianVolumeMeasure I M g :=
    riemannianVolumeMeasure_transContinuousLinearEquiv g e
  have hs (t : ℝ) (ht : 0 < t) (x : M) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (ρ t x) := by
    have H := regularExhaustionHeatDensity_smooth J h t ht x
    simpa only [J, ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left] using H
  refine ⟨ρ, regularExhaustionHeatDensity_strict_pos J h, hs, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    let d := ContinuousLinearEquiv.toTransContinuousLinearEquiv (n := ∞) I M e
    have hD : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod J) ∞
        (fun p : ℝ × M => (p.1, d p.2)) :=
      contMDiff_fst.prodMk (d.contMDiff.comp contMDiff_snd)
    have H := (regularExhaustionHeatDensity_joint_smooth J h x).comp
      hD.contMDiffOn (fun _ hp => hp)
    exact H
  · intro t ht x y
    have H := regularExhaustionHeatDensity_heat_equation J h t ht x y
    rw [laplacian_transContinuousLinearEquiv g e (ρ t x) ((hs t ht x).of_le (by simp))] at H
    exact H
  · intro t ht x y
    simp only [ρ, regularExhaustionHeatDensity_pos J h t ht]
    exact regularExhaustionHeatKernel_symmetric J h t ht x y
  · intro t ht x
    have H := regularExhaustionHeatKernel_mass_one_complete J h hh hm a ha hRic' t ht x
    rw [hμ] at H
    simpa only [ρ, regularExhaustionHeatDensity_pos J h t ht] using H
  · intro s hs' t ht x y
    simp only [ρ, regularExhaustionHeatDensity_pos J h s hs',
      regularExhaustionHeatDensity_pos J h t ht]
    rw [← hμ]
    exact regularExhaustionHeatKernel_product_integrable J h s t hs' ht x y
  · intro s hs' t ht x y
    simp only [ρ, regularExhaustionHeatDensity_pos J h s hs',
      regularExhaustionHeatDensity_pos J h t ht,
      regularExhaustionHeatDensity_pos J h (s + t) (add_pos hs' ht)]
    rw [← hμ]
    exact regularExhaustionHeatKernel_convolution J h s t hs' ht x y
  · intro x φ hφ hφc
    have H := regularExhaustionHeatDensity_measure_initial J h hφ hφc x
    rw [hμ] at H
    exact H
end DifferentialGeometry.Analysis.Parabolic.Dirichlet

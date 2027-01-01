/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Entropy.RicciOneCutoffUpper
import RicciFlow.Pseudolocality.Entropy.StaticLowerBound
import RicciFlow.Pseudolocality.Theorems.Statements
import RicciFlow.Pseudolocality.Contradiction.EntropySeparation
import RicciFlow.Analysis.Entropy.PerelmanEvolution
import RicciFlow.Geometry.Flow.RicciFlow.Interval

/-! # The one-cutoff upper bound for an actual Ricci flow -/
set_option autoImplicit false
noncomputable section
open Filter Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold Topology
namespace RicciFlow.Pseudolocality.Entropy
open RicciFlow.Analysis.Entropy RicciFlow.Analysis.Sobolev RicciFlow.Analysis.Parabolic
variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (n + 1))) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Both original entropy bounds hold for the identical initial locally
Lipschitz cutoff test on the original metric. The static source isoperimetry and
scalar lower bound are used only on the original initial unit ball. -/
theorem one_cutoff_initial_entropy_two_bounds
    {g : ℝ → SmoothRiemannianMetric I M} {T s c β G : ℝ}
    (hg : RicciFlow.Geometry.Flow.IsRicciFlowOn g (Icc 0 T))
    (hT : 0 < T) (hs : s ∈ Ioo 0 T) (hG : 0 ≤ G)
    {h u : ℝ → M → ℝ} (p : M)
    (hh : ContinuousOn (Function.uncurry h) (Icc 0 T ×ˢ univ))
    (hus : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Ico 0 T ×ˢ univ))
    (hu0 : ∀ t ∈ Ico 0 T, ∀ x, 0 < u t x)
    (hui : ∀ t ∈ Ico 0 T, Integrable (u t)
      (riemannianVolumeMeasure (I := I) (M := M) (g t)))
    (hum : ∀ t ∈ Ico 0 T, (∫ x, u t x
      ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) ≤ 1)
    (hv0 : ∀ t ∈ Ico 0 T, ∀ x, slicePerelmanV (g t) (u t) (T - t) x ≤ 0)
    (hrange : ∀ t ∈ Icc 0 T, ∀ x, h t x ∈ Icc (0 : ℝ) 1)
    (hsupport : ∀ t ∈ Icc 0 T, ∃ U ∈ 𝓝[Icc 0 T] t,
      ∃ K : Set M, IsCompact K ∧ ∀ r ∈ U, ∀ x ∉ K, h r x = 0)
    (hweak : ∀ ζ : ℝ → M → ℝ,
      ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry ζ) →
      HasCompactSupport (Function.uncurry ζ) →
      tsupport (Function.uncurry ζ) ⊆ Ioo 0 T ×ˢ univ →
      (∀ t x, 0 ≤ ζ t x) →
      (∫ t, ∫ x, h t x * (heatAdjoint g ζ t x - c * ζ t x)
        ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) ≤ 0)
    (huadj : ∀ t ∈ Ioo 0 T, ∀ x, heatAdjoint g u t x = 0)
    (hpole : ∀ φ : M → ℝ, Continuous φ → HasCompactSupport φ →
      Tendsto (fun t => ∫ x, u t x * φ x
        ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) (𝓝[Ico 0 T] T) (𝓝 (φ p)))
    (hpoleOne : h T p = 1)
    (hη : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target
      ((fun x => Real.sqrt (h 0 x)) ∘ (extChartAt I α).symm))
    (hgrad : ∀ᵐ x ∂riemannianVolumeMeasure (I := I) (M := M) (g 0),
      4 * (g 0).inner x (gradientFun (g 0) (fun y => Real.sqrt (h 0 y)) x)
        (gradientFun (g 0) (fun y => Real.sqrt (h 0 y)) x) ≤ G)
    {A : Set M} (hA : MeasurableSet A) (hAone : ∀ x ∈ A, h s x = 1)
    (hgap : (∫ x in A, slicePerelmanV (g s) (u s) (T - s) x
      ∂riemannianVolumeMeasure (I := I) (M := M) (g s)) ≤ -β)
    (hn : 1 ≤ n) {delta : ℝ} (hdelta0 : 0 ≤ delta) (hdelta1 : delta < 1)
    (p0 : M) (hinitial : InitialGeometry (g 0) p0 1 delta)
    (hinitialSupport : tsupport (h 0) ⊆ riemannianBallOf (g 0) p0 1)
    (hbeta : 0 ≤ β) (hGc : G ≤ c) :
    let μ := riemannianVolumeMeasure (I := I) (M := M) (g 0)
    let ψ := fun x => Real.sqrt (u 0 x) * Real.sqrt (h 0 x)
    (∀ α : M, LocallyLipschitzOn (extChartAt I α).target (ψ ∘ (extChartAt I α).symm)) ∧
    HasCompactSupport ψ ∧ tsupport ψ ⊆ riemannianBallOf (g 0) p0 1 ∧
    Real.exp (-c * T) ≤ (∫ x, ψ x ^ 2 ∂μ) ∧ (∫ x, ψ x ^ 2 ∂μ) ≤ 1 ∧
    Real.log (1 - delta) - T ≤ localW (g 0) ψ T ∧
    localW (g 0) ψ T ≤ 1 + c * T - (1 + β) * Real.exp (-(c * T)) := by
  obtain ⟨hψ, hψc, hψs, hmassLo, hmassHi, hupper⟩ :=
    one_cutoff_entropy_upper_of_ricciFlow hg hT hs hG p hh hus hu0 hui hum hv0
      hrange hsupport hweak huadj hpole hpoleOne hη hgrad hA hAone hgap
  have hBall : IsOpen (riemannianBallOf (g 0) p0 1) :=
    isOpen_lt (DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist
      (g 0) p0) continuous_const
  have hR : ∀ x ∈ riemannianBallOf (g 0) p0 1, -(1 : ℝ) ≤ metricScalarAt (g 0) x := by
    simpa only [one_pow, div_one] using hinitial.1
  have hlower := localW_ge_of_almostEuclideanOn (g 0) hn hdelta0 hdelta1
    (by norm_num : (0 : ℝ) ≤ 1) hT hinitial.2 hR hψ hψc hBall
    (hψs.trans hinitialSupport) hmassHi
  have hnormalized := RicciFlow.Pseudolocality.Contradiction.one_cutoff_upper_le_normalized
    (hG.trans hGc) hs.2.le hbeta hT.le hGc
  refine ⟨hψ, hψc, hψs.trans hinitialSupport, hmassLo, hmassHi, ?_, hupper.trans hnormalized⟩
  simpa only [one_mul] using hlower

end RicciFlow.Pseudolocality.Entropy

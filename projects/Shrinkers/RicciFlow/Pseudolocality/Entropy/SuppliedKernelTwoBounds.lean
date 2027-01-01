/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Entropy.OneCutoffTwoBounds
import RicciFlow.Geometry.Flow.RicciFlow.KernelDensity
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
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Entropy RicciFlow.Analysis.Sobolev RicciFlow.Analysis.Parabolic
variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (n + 1))) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The same supplied closed kernel discharges every analytic density input
to both original entropy bounds on the identical initial cutoff test. The
Harnack sign, cutoff and negative-gap hypotheses remain explicit. -/
theorem one_cutoff_initial_entropy_two_bounds_of_supplied_kernel
    {g : ℝ → SmoothRiemannianMetric I M} {T s c β G : ℝ}
    (hg : RicciFlow.Geometry.Flow.IsRicciFlowOn g (Icc 0 T))
    (hT : 0 < T) (hs : s ∈ Ioo 0 T) (hG : 0 ≤ G)
    {h : ℝ → M → ℝ} (K : KernelFunction M) (hK : IsEvolvingHeatKernel g 0 T K) (p : M)
    (hh : ContinuousOn (Function.uncurry h) (Icc 0 T ×ˢ univ))
    (hv0 : ∀ t ∈ Ico 0 T, ∀ x, slicePerelmanV (g t) (fun y => K p T y t) (T - t) x ≤ 0)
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
    (hpoleOne : h T p = 1)
    (hη : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target
      ((fun x => Real.sqrt (h 0 x)) ∘ (extChartAt I α).symm))
    (hgrad : ∀ᵐ x ∂riemannianVolumeMeasure (I := I) (M := M) (g 0),
      4 * (g 0).inner x (gradientFun (g 0) (fun y => Real.sqrt (h 0 y)) x)
        (gradientFun (g 0) (fun y => Real.sqrt (h 0 y)) x) ≤ G)
    {A : Set M} (hA : MeasurableSet A) (hAone : ∀ x ∈ A, h s x = 1)
    (hgap : (∫ x in A, slicePerelmanV (g s) (fun y => K p T y s) (T - s) x
      ∂riemannianVolumeMeasure (I := I) (M := M) (g s)) ≤ -β)
    (hn : 1 ≤ n) {delta : ℝ} (hdelta0 : 0 ≤ delta) (hdelta1 : delta < 1)
    (p0 : M) (hinitial : InitialGeometry (g 0) p0 1 delta)
    (hinitialSupport : tsupport (h 0) ⊆ riemannianBallOf (g 0) p0 1)
    (hbeta : 0 ≤ β) (hGc : G ≤ c) :
    let μ := riemannianVolumeMeasure (I := I) (M := M) (g 0)
    let ψ := fun x => Real.sqrt (K p T x 0) * Real.sqrt (h 0 x)
    (∀ α : M, LocallyLipschitzOn (extChartAt I α).target (ψ ∘ (extChartAt I α).symm)) ∧
    HasCompactSupport ψ ∧ tsupport ψ ⊆ riemannianBallOf (g 0) p0 1 ∧
    Real.exp (-c * T) ≤ (∫ x, ψ x ^ 2 ∂μ) ∧ (∫ x, ψ x ^ 2 ∂μ) ≤ 1 ∧
    Real.log (1 - delta) - T ≤ localW (g 0) ψ T ∧
    localW (g 0) ψ T ≤ 1 + c * T - (1 + β) * Real.exp (-(c * T)) := by
  let u : ℝ → M → ℝ := fun t x => K p T x t
  let S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed 0 T hT.le) :=
    { base.metric := g }
  have hS : IsSolutionOn S := hg.isSolutionOn (uniqueDiffOn_Icc hT)
  have hus : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Ico 0 T ×ˢ univ) :=
    hK.smooth.contMDiffOn_fixed_pole le_rfl p
  have hu0 : ∀ t ∈ Ico 0 T, ∀ x, 0 < u t x :=
    fun t ht x => hK.positive t T ht.1 ht.2 le_rfl p x
  have hui : ∀ t ∈ Ico 0 T, Integrable (u t)
      (riemannianVolumeMeasure I M (g t)) := by
    intro t ht
    change Integrable (fun x => K p T x t) (sliceVolume g t)
    simpa only [mul_one] using
      hK.integrableEarlier t T ht.1 ht.2 le_rfl p (fun _ => 1) continuous_const
  have hum : ∀ t ∈ Ico 0 T, (∫ x, u t x ∂riemannianVolumeMeasure I M (g t)) ≤ 1 :=
    fun t ht => (hK.mass t T ht.1 ht.2 le_rfl p).le
  have huadj : ∀ t ∈ Ioo 0 T, ∀ x, heatAdjoint g u t x = 0 := by
    intro t ht x
    have hd := (hK.adjoint t T ht.1.le ht.2 le_rfl p x).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
    have hr := RicciFlow.Geometry.Flow.volumeRateWithin_eq_neg_scalar S hS ht ht x
    change volumeRateWithin g 0 T t x = -metricScalarAt (g t) x at hr
    rw [hr] at hd
    have he := RicciFlow.Geometry.Flow.heatAdjoint_eq_ricci_at S hS ht u x
    change heatAdjoint g u t x = -deriv (fun r => K p T x r) t -
      laplacian (LeviCivita (g t)) (g t) (fun y => K p T y t) x +
        metricScalarAt (g t) x * K p T x t at he
    rw [he, hd.deriv]
    dsimp only [sliceLaplacian]
    ring
  have hpole : ∀ φ : M → ℝ, Continuous φ → HasCompactSupport φ →
      Tendsto (fun t => ∫ x, u t x * φ x ∂riemannianVolumeMeasure I M (g t))
        (𝓝[Ico 0 T] T) (𝓝 (φ p)) :=
    fun φ hφ _hφc => hK.weakEarlier T ⟨hT, le_rfl⟩ p φ hφ
  exact one_cutoff_initial_entropy_two_bounds hg hT hs hG p hh hus hu0 hui hum hv0
    hrange hsupport hweak huadj hpole hpoleOne hη hgrad hA hAone hgap
    hn hdelta0 hdelta1 p0 hinitial hinitialSupport hbeta hGc

end RicciFlow.Pseudolocality.Entropy

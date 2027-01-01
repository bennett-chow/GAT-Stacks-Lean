/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Entropy.ConservativeKernelTwoBounds
import RicciFlow.Pseudolocality.Cutoff.EntropyInputs
import RicciFlow.Pseudolocality.Cutoff.GapContainment
import RicciFlow.Pseudolocality.Theorems.ClosedInput

/-! # Both entropy bounds for the actual geometric cutoff -/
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
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open RicciFlow.Analysis.Cutoff

/-- The original selected geometric hypotheses supply every analytic cutoff
input. Both entropy bounds concern exactly the same explicit initial test and
supplied kernel; no independent cutoff or density is selected. -/
theorem complete_geometric_cutoff_initial_entropy_two_bounds
    {g : ℝ → SmoothRiemannianMetric I M} {T s β Q α A Γ ε : ℝ}
    (hg : RicciFlow.Geometry.Flow.IsRicciFlowOn g (Icc 0 T))
    (hcomplete : ∀ t ∈ Icc 0 T, RiemannianMetricComplete (g t))
    {B : ℝ} (hB : 0 ≤ B)
    (hRm : ∀ t ∈ Icc 0 T, ∀ x,
      Real.sqrt (Tensor0SBundle.normSq0S (g t) x 4 (metricRm04At (g t) x)) ≤ B)
    (hT : 0 < T) (hs : s ∈ Ioo 0 T) (hwindow : s ∈ Icc (T - α / (2 * Q)) T)
    (hQ : 0 < Q) (hα : 0 < α) (hα1 : α ≤ 1) (hQT : α < Q * T)
    (hΓ : 1 ≤ Γ) (hD : Analysis.CutoffProfile.derivBound ^ 2 ≤ Γ)
    (hA : 67 * Γ * (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) : ℝ) ≤ A)
    (hε : 0 < ε) (hTε : T ≤ ε ^ 2) (hsmall : 2 * (10 * A * ε) < 1)
    (O q : M)
    (hbase : (riemannianEDistOf (g T) O q).toReal ≤ (2 * A + 1) * ε)
    (hcontrol : ∀ t ∈ Ioc 0 T, ∀ z : M,
      α < t * Real.sqrt (Tensor0SBundle.normSq0S (g t) z 4 (metricRm04At (g t) z)) →
      (riemannianEDistOf (g t) O z).toReal ≤
        (riemannianEDistOf (g T) O q).toReal + A / Real.sqrt Q →
      Real.sqrt (Tensor0SBundle.normSq0S (g t) z 4 (metricRm04At (g t) z)) ≤ 4 * Q)
    (hlocal : ∀ t ∈ Ioo 0 T, ∀ x : M,
      riemannianEDistOf (g t) O x ≤ ENNReal.ofReal ε →
      Real.sqrt (Tensor0SBundle.normSq0S (g t) x 4 (metricRm04At (g t) x)) ≤
        α / t + 2 * (ε ^ 2)⁻¹)
    (K : KernelFunction M) (hK : IsConservativeAdjointKernel g 0 T K)
    (hv0 : ∀ t ∈ Ico 0 T, ∀ x,
      slicePerelmanV (g t) (fun y => K q T y t) (T - t) x ≤ 0)
    (hgap : (∫ x in riemannianBallOf (g s) q (Real.sqrt (T - s)),
      slicePerelmanV (g s) (fun y => K q T y s) (T - s) x
        ∂riemannianVolumeMeasure (I := I) (M := M) (g s)) ≤ -β)
    (hn : 1 ≤ n) {delta : ℝ} (hdelta0 : 0 ≤ delta) (hdelta1 : delta < 1)
    (hinitial : InitialGeometry (g 0) O 1 delta) (hbeta : 0 ≤ β) :
    let b := 10 * A * ε
    let c := 40 / b ^ 2
    let h : ℝ → M → ℝ := fun t x => quinticProfile
      (((riemannianEDistOf (g t) O x).toReal +
        200 * Γ * (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) : ℝ) * Real.sqrt t) / b)
    let μ := riemannianVolumeMeasure (I := I) (M := M) (g 0)
    let ψ := fun x => Real.sqrt (K q T x 0) * Real.sqrt (h 0 x)
    (∀ a : M, LocallyLipschitzOn (extChartAt I a).target (ψ ∘ (extChartAt I a).symm)) ∧
    HasCompactSupport ψ ∧ tsupport ψ ⊆ riemannianBallOf (g 0) O 1 ∧
    Real.exp (-c * T) ≤ (∫ x, ψ x ^ 2 ∂μ) ∧ (∫ x, ψ x ^ 2 ∂μ) ≤ 1 ∧
    Real.log (1 - delta) - T ≤ localW (g 0) ψ T ∧
    localW (g 0) ψ T ≤ 1 + c * T - (1 + β) * Real.exp (-(c * T)) := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) :=
    ⟨by simp only [finrank_euclideanSpace_fin]; omega⟩
  let S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed 0 T hT.le) :=
    { base.metric := g }
  have hS : IsSolutionOn S := hg.isSolutionOn (uniqueDiffOn_Icc hT)
  have hdim : 0 ≤ (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) : ℝ) :=
    Nat.cast_nonneg _
  have hA0 : 0 ≤ A := by nlinarith [mul_nonneg (show 0 ≤ Γ by linarith) hdim]
  have hA41 : 41 * Γ * (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) : ℝ) ≤ A := by
    nlinarith [mul_nonneg (show 0 ≤ Γ by linarith) hdim]
  obtain ⟨hh, hrange, hsupp, hweak, hη, hgrad, hinitialSupport⟩ :=
    Cutoff.quintic_cutoff_entropy_inputs S hS hT.le hB hΓ hD hε hTε hα1 hA41
      (show 5 * A * ε ≤ 10 * A * ε by nlinarith [mul_nonneg hA0 hε.le])
      (fun _ ht => ht) (fun _ ht => ht) hcomplete hRm O hlocal hsmall
  obtain ⟨hball, hpole⟩ := Cutoff.quintic_cutoff_eq_one_on_gap_ball_and_pole
    hg hcomplete hQ hα hα1 hQT hΓ hA hε hTε O q hbase hcontrol
  have hmeas : MeasurableSet (riemannianBallOf (g s) q (Real.sqrt (T - s))) :=
    (isOpen_lt (DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist
      (g s) q) continuous_const).measurableSet
  exact one_cutoff_initial_entropy_two_bounds_of_conservative_kernel hg hT hs
    (show 0 ≤ 40 / (10 * A * ε) ^ 2 by positivity) K hK q hh hv0 hrange hsupp hweak
    hpole hη hgrad hmeas (hball s hwindow) hgap hn hdelta0 hdelta1 O hinitial
    hinitialSupport hbeta le_rfl

end RicciFlow.Pseudolocality.Entropy

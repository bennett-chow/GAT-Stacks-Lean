/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Rigidity.ZeroDensityGaussian
import RicciFlow.Pseudolocality.Rigidity.PerelmanZeroPropagation
import RicciFlow.Geometry.Metric.EuclideanFlat
import RicciFlow.Pseudolocality.Rigidity.TerminalEuclidean
import DifferentialGeometry.Geometry.Metric.Distance.Ball
import RicciFlow.Geometry.Flow.RicciFlow.Soliton.TerminalStationary
import DifferentialGeometry.Geometry.Curvature.RicciPullback
import RicciFlow.Pseudolocality.Rigidity.OneZeroGaussian
import RicciFlow.Geometry.Flow.RicciFlow.Soliton.CanonicalConsumer

/-! # The actual Gaussian slice forced by the zero-density equality case -/
set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped ContDiff Manifold
namespace RicciFlow.Pseudolocality.Rigidity
open RicciFlow.Analysis.Entropy RicciFlow.Geometry.Metric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M] [ConnectedSpace M]

/-- A retained non-Euclidean terminal metric makes the actual Perelman density
strictly negative everywhere at each selected positive interior backward time. -/
theorem perelman_density_neg_of_terminal_not_euclidean {D Dr : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S) (T : ℝ)
    (u : ℝ → M → ℝ)
    (hu : DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn Dr
      (reverseFamily (flowG S) T) (fun r x => -S.scalar (T - r) x) u)
    (hpos : ∀ r ∈ Dr.regular ∩ Ioi (0 : ℝ), ∀ x, 0 < u r x)
    {b ρ R : ℝ} (hb : 0 < b) (hbρ : b < ρ)
    (hheatreg : Ioc 0 b ⊆ Dr.regular)
    (hnonpos : ∀ r ∈ Ioc 0 b, ∀ x,
      slicePerelmanV (S.base.metric (T - r)) (u r) r x ≤ 0)
    (hcarrier : Icc (T - ρ) T ⊆ D.carrier) (hregular : Ioo (T - ρ) T ⊆ D.regular)
    (hcurv : ∀ t ∈ Icc (T - ρ) T, ∀ x,
      normSq0S (S.base.metric t) x 4 (metricRm04At (S.base.metric t) x) ≤ R)
    (hcomplete : RiemannianMetricComplete (S.base.metric T))
    (hdefect : ¬ ∃ Phi : M ≃ₘ⟮I, 𝓘(ℝ, E)⟯ E,
      Diffeomorph.pullbackMetricCross euclideanMetric Phi = S.base.metric T) :
    ∀ x, slicePerelmanV (S.base.metric (T - b)) (u b) b x < 0 := by
  intro x
  apply lt_of_le_of_ne (hnonpos b ⟨hb, le_rfl⟩ x)
  intro hz
  exact hdefect (terminal_euclidean_of_perelman_density_zero_at S hS T u hu hpos
    (half_pos hb) (half_lt_self hb) hbρ hheatreg hnonpos hz hcarrier hregular hcurv hcomplete)

/-- Exact Revision 48 strict-gap conclusion for either retained terminal defect.
The open target ball has the prescribed radius and the original basepoint. -/
theorem exists_negative_perelman_density_in_base_ball {D Dr : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S) (T : ℝ)
    (u : ℝ → M → ℝ)
    (hu : DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn Dr
      (reverseFamily (flowG S) T) (fun r x => -S.scalar (T - r) x) u)
    (hpos : ∀ r ∈ Dr.regular ∩ Ioi (0 : ℝ), ∀ x, 0 < u r x)
    {b ρ R : ℝ} (hb : 0 < b) (hbρ : b < ρ)
    (hheatreg : Ioc 0 b ⊆ Dr.regular)
    (hnonpos : ∀ r ∈ Ioc 0 b, ∀ x,
      slicePerelmanV (S.base.metric (T - r)) (u r) r x ≤ 0)
    (hcarrier : Icc (T - ρ) T ⊆ D.carrier) (hregular : Ioo (T - ρ) T ⊆ D.regular)
    (hcurv : ∀ t ∈ Icc (T - ρ) T, ∀ x,
      normSq0S (S.base.metric t) x 4 (metricRm04At (S.base.metric t) x) ≤ R)
    (hcomplete : RiemannianMetricComplete (S.base.metric T))
    (p : M)
    (hdefect : Real.sqrt (normSq0S (S.base.metric T) p 4
        (metricRm04At (S.base.metric T) p)) = 1 ∨
      ¬ ∃ Phi : M ≃ₘ⟮I, 𝓘(ℝ, E)⟯ E,
        Diffeomorph.pullbackMetricCross euclideanMetric Phi = S.base.metric T) :
    ∃ x ∈ riemannianBallOf (S.base.metric (T - b)) p (Real.sqrt b),
      slicePerelmanV (S.base.metric (T - b)) (u b) b x < 0 := by
  have hne : ¬ ∃ Phi : M ≃ₘ⟮I, 𝓘(ℝ, E)⟯ E,
      Diffeomorph.pullbackMetricCross euclideanMetric Phi = S.base.metric T := by
    rcases hdefect with hnorm | hne
    · exact not_euclidean_of_normSqRm_ne_zero (S.base.metric T) p (by
        intro hz
        rw [hz, Real.sqrt_zero] at hnorm
        exact zero_ne_one hnorm)
    · exact hne
  refine ⟨p, ?_, perelman_density_neg_of_terminal_not_euclidean
    S hS T u hu hpos hb hbρ hheatreg hnonpos hcarrier hregular hcurv hcomplete hne p⟩
  change riemannianEDistOf (S.base.metric (T - b)) p p < ENNReal.ofReal (Real.sqrt b)
  rw [riemannianEDistOf_self]
  exact ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr hb)

end RicciFlow.Pseudolocality.Rigidity

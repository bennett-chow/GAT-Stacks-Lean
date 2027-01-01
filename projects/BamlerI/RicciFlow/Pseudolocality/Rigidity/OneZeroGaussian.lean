/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Rigidity.ZeroDensityGaussian
import RicciFlow.Pseudolocality.Rigidity.PerelmanZeroPropagation
import RicciFlow.Geometry.Metric.RicciSoliton.GaussianConsumer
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

/-- One zero of the nonpositive actual Perelman density forces a global
Gaussian identification at every strictly earlier positive backward time.
No value of the density or potential at backward time zero is used. -/
theorem gaussian_slice_of_perelman_density_zero_at {D Dr : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S) (T : ℝ)
    (u : ℝ → M → ℝ)
    (hu : DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn Dr
      (reverseFamily (flowG S) T) (fun r x => -S.scalar (T - r) x) u)
    (hpos : ∀ r ∈ Dr.regular ∩ Ioi (0 : ℝ), ∀ x, 0 < u r x)
    {τ b ρ R : ℝ} (hτpos : 0 < τ) (hτb : τ < b) (hbρ : b < ρ)
    (hheatreg : Ioc 0 b ⊆ Dr.regular)
    (hnonpos : ∀ r ∈ Ioc 0 b, ∀ x,
      slicePerelmanV (S.base.metric (T - r)) (u r) r x ≤ 0)
    {y : M} (hy : slicePerelmanV (S.base.metric (T - b)) (u b) b y = 0)
    (hcarrier : Icc (T - ρ) T ⊆ D.carrier) (hregular : Ioo (T - ρ) T ⊆ D.regular)
    (hcurv : ∀ t ∈ Icc (T - ρ) T, ∀ x,
      normSq0S (S.base.metric t) x 4 (metricRm04At (S.base.metric t) x) ≤ R)
    (hcomplete : RiemannianMetricComplete (S.base.metric T)) :
    let f : C^∞⟮I, M; ℝ⟯ :=
      ⟨perelmanPotential (Module.finrank ℝ E) τ (u τ),
        potential_slice Dr (reverseFamily (flowG S) T) (fun r x => -S.scalar (T - r) x) u
          (Module.finrank ℝ E) hu (hheatreg ⟨hτpos, hτb.le⟩) hτpos
          (hpos τ ⟨hheatreg ⟨hτpos, hτb.le⟩, hτpos⟩)⟩
    ∃ Ψ : M ≃ₘ⟮I, 𝓘(ℝ, E)⟯ E,
      Diffeomorph.pullbackMetricCross euclideanMetric Ψ =
        scaleMetric τ⁻¹ (inv_pos.mpr hτpos) (S.base.metric (T - τ)) ∧
      f = gaussianPotential.comp Ψ.toContMDiffMap := by
  have hreg : ∀ r ∈ Ioc (0 : ℝ) b, T - r ∈ D.regular := by
    intro r hr
    exact hregular ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have hz := zero_perelman_density_on_positive_past_of_zero S hS T u hu hpos hheatreg
    hreg (fun r hr x => hcurv (T - r)
      ⟨by linarith [hr.2], by linarith [hr.1]⟩ x) hnonpos hy
  let D' := RealTimeInterval.openInterval 0 b τ ⟨hτpos, hτb⟩
  have hreg' : D'.regular ⊆ Dr.regular :=
    fun _ hr => hheatreg ⟨hr.1, hr.2.le⟩
  have hcarrier' : D'.carrier ⊆ Dr.carrier :=
    fun _ hr => Dr.regular_subset (hreg' hr)
  have hu' := hu.mono hcarrier' hreg'
  have hp' : ∀ r ∈ D'.regular ∩ Ioi (0 : ℝ), ∀ x, 0 < u r x :=
    fun r hr => hpos r ⟨hreg' hr.1, hr.2⟩
  have hz' : ∀ r ∈ D'.regular ∩ Ioi (0 : ℝ), ∀ x,
      slicePerelmanV (S.base.metric (T - r)) (u r) r x = 0 :=
    fun r hr => hz r ⟨hr.1.1, hr.1.2.le⟩
  exact gaussian_slice_of_zero_perelman_density S hS T u hu' hp' hz'
    ⟨hτpos, hτb⟩ hτpos (hτb.trans hbρ) hcarrier hregular hcurv hcomplete

end RicciFlow.Pseudolocality.Rigidity

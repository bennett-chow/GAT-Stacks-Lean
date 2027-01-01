/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Rigidity.TerminalEuclidean

/-!
# One Euclidean identification on an actual stationary terminal slab

The same positive conjugate density and its canonical potential force one
Euclidean pullback metric on every time slice in the closed terminal slab.
This exposes the interval conclusion of the equality-case argument, which
is needed for the backward part of a two-sided curvature-radius bound.
-/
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

/-- One equality in the actual nonpositive Perelman density produces a
single global Euclidean identification valid on the entire closed slab
from any strictly smaller positive backward time through terminal time.
The given positive density and its canonical potential are unchanged. -/
theorem stationary_euclidean_of_perelman_density_zero_at {D Dr : RealTimeInterval}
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
    ∃ Phi : M ≃ₘ⟮I, 𝓘(ℝ, E)⟯ E,
      ∀ t ∈ Icc (T - τ) T,
        Diffeomorph.pullbackMetricCross euclideanMetric Phi = S.base.metric t := by
  obtain ⟨Psi, hPsi, _⟩ := gaussian_slice_of_perelman_density_zero_at
    S hS T u hu hpos hτpos hτb hbρ hheatreg hnonpos hy hcarrier hregular hcurv hcomplete
  obtain ⟨Phi, hPhi⟩ := exists_euclidean_diffeomorph_of_scaled_pullback
    (S.base.metric (T - τ)) (inv_pos.mpr hτpos) Psi hPsi
  have hric : ∀ x : M, ∀ v w : TangentSpace I x,
      ricciTensor (S.base.metric (T - τ)) x v w = 0 := by
    intro x v w
    rw [← hPhi, ricciTensor_pullbackMetricCross, euclideanMetric_ricciTensor]
  have hreg : ∀ r ∈ Ioc (0 : ℝ) b, T - r ∈ D.regular := by
    intro r hr
    exact hregular ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have hz := zero_perelman_density_on_positive_past_of_zero S hS T u hu hpos hheatreg
    hreg (fun r hr x => hcurv (T - r)
      ⟨by linarith [hr.2], by linarith [hr.1]⟩ x) hnonpos hy
  let D' := RealTimeInterval.openInterval 0 b τ ⟨hτpos, hτb⟩
  have hreg' : D'.regular ⊆ Dr.regular :=
    fun _ hr => hheatreg ⟨hr.1, hr.2.le⟩
  have hu' := hu.mono (fun _ hr => Dr.regular_subset (hreg' hr)) hreg'
  have hp' : ∀ r ∈ D'.regular ∩ Ioi (0 : ℝ), ∀ x, 0 < u r x :=
    fun r hr => hpos r ⟨hreg' hr.1, hr.2⟩
  have hz' : ∀ r ∈ D'.regular ∩ Ioi (0 : ℝ), ∀ x,
      slicePerelmanV (S.base.metric (T - r)) (u r) r x = 0 :=
    fun r hr => hz r ⟨hr.1.1, hr.1.2.le⟩
  obtain ⟨hsol, _⟩ := soliton_and_hamiltonNormalized_of_slicePerelmanV_zero
    S hS T u hu' hp' hz' ⟨hτpos, hτb⟩ hτpos (hreg τ ⟨hτpos, hτb.le⟩)
  have heq := RicciFlow.Geometry.Flow.Soliton.metric_eq_shrinker_slice_of_ricciTensor_zero
    S hS T hτpos (hτb.trans hbρ) hcarrier hregular hcurv hcomplete _ hsol hric
  exact ⟨Phi, fun t ht => hPhi.trans (heq t ht).symm⟩

end RicciFlow.Pseudolocality.Rigidity

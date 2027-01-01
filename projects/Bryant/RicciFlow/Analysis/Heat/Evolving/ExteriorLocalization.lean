/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.ClosedSetComparison
import RicciFlow.Geometry.Metric.DiracMoment
import RicciFlow.Geometry.Metric.WassersteinMoments

/-!
# Exterior localization through the same kernel's heat evolution of distance
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open scoped Topology ContDiff
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
/-- Heat evolution of initial distance is exactly the same kernel's Dirac transport cost. -/
theorem kernelEvolution_distance_eq_wasserstein
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b)
    (O x : M) :
    kernelEvolution g K s (fun y => (riemannianEDistOf (g s) O y).toReal) t x =
      (riemannianWassersteinOne (g s) (Measure.dirac O).toProbabilityMeasure
        (conjugateKernelProbability g K hK has hst htb x)).toReal := by
  rw [riemannianWassersteinOne_dirac_toReal_eq_integral,coe_conjugateKernelProbability,
    hK.kernelEvolution_eq_integral has hst htb]

/-- Boundary control of the worldline first moment prevents remote low-cost
components outside a fixed initial ball, without a smooth boundary assumption. -/
theorem kernel_dirac_distance_lower_on_exterior [I.Boundaryless]
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s u R B : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hsu : s ≤ u) (hub : u ≤ b)
    (hB : 0 ≤ B) (O : M)
    (hworld : ∀ (t : ℝ) (ht : t ∈ Icc s u), ∀ x : M,
      (riemannianEDistOf (g s) O x).toReal = R →
      (riemannianWassersteinOne (g s)
        (conjugateKernelProbability g K hK has ht.1 (ht.2.trans hub) x)
        (Measure.dirac x).toProbabilityMeasure).toReal ≤ B) :
    ∀ (t : ℝ) (ht : t ∈ Icc s u), ∀ x : M, R ≤ (riemannianEDistOf (g s) O x).toReal →
      R-B ≤ (riemannianWassersteinOne (g s) (Measure.dirac O).toProbabilityMeasure
        (conjugateKernelProbability g K hK has ht.1 (ht.2.trans hub) x)).toReal := by
  let φ : M → ℝ := fun x => (riemannianEDistOf (g s) O x).toReal
  have hφ : Continuous φ := continuous_riemannianEDistOf_toReal (g s) O
  let Ω : Set M := {x | R ≤ φ x}
  have hΩ : IsClosed Ω := isClosed_le continuous_const hφ
  have hinit : ∀ x ∈ Ω, R-B ≤ φ x := by intro x hx; dsimp only [Ω,mem_ofPred_eq] at hx; linarith
  have hboundary : ∀ t ∈ Icc s u, ∀ x ∈ frontier Ω,
      R-B ≤ kernelEvolution g K s φ t x := by
    intro t ht x hx
    have he : R = φ x := frontier_le_subset_eq continuous_const hφ hx
    have hw := hworld t ht x he.symm
    have htri := riemannianWassersteinOne_toReal_triangle (g s)
      (Measure.dirac O).toProbabilityMeasure
      (conjugateKernelProbability g K hK has ht.1 (ht.2.trans hub) x)
      (Measure.dirac x).toProbabilityMeasure
    rw [riemannianWassersteinOne_dirac_dirac] at htri
    have hv := kernelEvolution_distance_eq_wasserstein hK has ht.1 (ht.2.trans hub) O x
    change kernelEvolution g K s φ t x = _ at hv
    change φ x ≤ _ at htri
    linarith
  have h := kernelEvolution_minimum_on_closed hK has hsu hub φ hφ hΩ hinit hboundary
  intro t ht x hx
  have hh := h t ht x hx
  simpa only [φ,kernelEvolution_distance_eq_wasserstein hK has ht.1 (ht.2.trans hub)] using hh
end RicciFlow.Analysis.Heat.Evolving

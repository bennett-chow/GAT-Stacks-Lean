/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityWeakHeatFixedAdjoint
import RicciFlow.VolumeDichotomy.RegularityWeakHeatChartApproximation
import RicciFlow.VolumeDichotomy.TangentMovingVolumeContinuity
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Interior parabolic regularity after the distributional equation

The analytic implication is the local Weyl lemma for a smooth locally
uniformly parabolic scalar operator (Hörmander, 1967, Theorem 1.1).
This file formulates it as an explicit input. Its antecedent uses every
compact spacetime test and one fixed smooth reference volume.
-/
noncomputable section
open Set Filter Function MeasureTheory ProbabilityTheory
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow.Soliton
open RicciFlow.Geometry.Metric.Family
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Vanishing of the heat operator as a distribution on an open cylinder.
The adjoint is taken with respect to a time-independent reference volume. -/
def DistributionalHeatEquationOn (q : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (u : ℝ → M → ℝ) (J : Set ℝ) (O : Set M) : Prop :=
  let μ := (volume : Measure ℝ).prod (riemannianVolumeMeasure 𝓘(ℝ, E) M q)
  LocallyIntegrableOn (uncurry u) (J ×ˢ O) μ ∧
    ∀ φ : ℝ → M → ℝ, ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (uncurry φ) →
      HasCompactSupport (uncurry φ) → tsupport (uncurry φ) ⊆ J ×ˢ O →
      (∫ z in J ×ˢ O, u z.1 z.2*(deriv (fun t => φ t z.2) z.1 +
        regularityFixedVolumeAdjoint q (G z.1) (φ z.1) z.2) ∂μ) = 0

/-- The smooth local representative conclusion of parabolic hypoellipticity.
The chart reference measure is Haar measure. The coordinate need only be a
locally integrable distributional solution and has no assumed derivatives. -/
def SmoothParabolicInteriorRegularityStatement [MeasurableSpace E]
    (ν : Measure E) : Prop :=
  ∀ (q : SmoothRiemannianMetric 𝓘(ℝ, E) M) (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (J : Set ℝ) (O : Set M), IsOpen J → IsOpen O → LocallySmoothOn G J →
    ∀ u : ℝ → M → ℝ, DistributionalHeatEquationOn q G u J O →
    ∀ t ∈ J, ∀ x ∈ O, let e := extChartAt 𝓘(ℝ, E) x
      ∃ (T : Set ℝ) (Ω : Set E) (w : ℝ × E → ℝ),
        IsOpen T ∧ t ∈ T ∧ T ⊆ J ∧ IsOpen Ω ∧ e x ∈ Ω ∧ Ω ⊆ e.target ∧ MapsTo e.symm Ω O ∧
        ContDiffOn ℝ (⊤ : ℕ∞) w (T ×ˢ Ω) ∧
        (fun z : ℝ × E => u z.1 (e.symm z.2)) =ᵐ[(volume.restrict T).prod (ν.restrict Ω)] w

/-- The literature input at its exact antecedent on a classical heat-test
slab. The local distributional equation still has to be established. -/
theorem SingleHeatCoordinateTest.compact_approximation_of_distributional_equation
    [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
    [MeasurableSpace E] (ν : Measure E) [ν.IsAddHaarMeasure] [SFinite ν]
    (hinterior : SmoothParabolicInteriorRegularityStatement (M := M) ν)
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    {hn : normalizedGradientRicciSoliton g f} (hdim : Module.finrank ℝ E = 4)
    (κ : Kernel ℝ M) [IsMarkovKernel κ] {ε r : ℝ} {Y : ℝ → M → ℝ}
    (hY : SingleHeatCoordinateTest hn (fun t => κ t) ε r Y)
    (hweak : let q := (r ^ 2)⁻¹
      let G := localSignScaledMetric hn q (inv_pos.mpr (sq_pos_of_pos hY.radius_pos))
      DistributionalHeatEquationOn (G 0) G (fun t x => r⁻¹ * Y (t / q) x) (Ioo (-ε⁻¹) (-ε)) univ) :
    hY.HasInteriorCompactApproximation := by
  let q := (r ^ 2)⁻¹
  have hq : 0 < q := inv_pos.mpr (sq_pos_of_pos hY.radius_pos)
  let G := localSignScaledMetric hn q hq
  let J := Ioo (-ε⁻¹) (-ε)
  let u := fun t x => r⁻¹ * Y (t/q) x
  have hs : LocallySmoothOn G J := by
    have hg := localSignScaledMetric_locallySmoothOn (a := -ε⁻¹) hn hq
      (show -ε < q from (neg_neg_of_pos hY.epsilon_pos).trans hq)
    exact LocallySmoothOn.mono (show LocallySmoothOn G (Icc (-ε⁻¹) (-ε)) from hg)
      Ioo_subset_Icc_self
  apply hY.compact_approximation_of_local_ae_representatives ν hdim κ
  intro t ht x
  obtain ⟨T,Ω,w,hT,hx,hTJ,hΩ,hy,he,_,hreg,hrep⟩ :=
    hinterior (G 0) G J univ isOpen_Ioo isOpen_univ hs u hweak t ht x (mem_univ x)
  exact ⟨T,Ω,w,hT,hx,hTJ,hΩ,hy,he,hreg,hrep⟩

end RicciFlow.VolumeDichotomy

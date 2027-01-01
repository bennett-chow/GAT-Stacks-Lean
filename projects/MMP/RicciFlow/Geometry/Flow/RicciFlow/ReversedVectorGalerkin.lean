/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.VectorGalerkin
import DifferentialGeometry.Geometry.Metric.Family.TimeComposition
import RicciFlow.Geometry.Flow.RicciFlow.VectorGalerkinIntegratedEnergy

/-!
# Reversed physical adjoint Galerkin evolution with uniform energy

The actual Ricci metric is composed with reversed time as a smooth metric
family. The physical finite system is constructed, and both its mass and
time-integrated gradient estimates are supplied for the same evolution.
This is a finite-core theorem, not a weak PDE existence theorem.
-/

noncomputable section
open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]
/-- Construct reversed physical finite evolution with core-independent energy bounds. -/
theorem exists_reversed_vectorGalerkin_with_energy
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x))
    (hJi : Function.Injective J) {c T K : ℝ} (hT : 0 < T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hscalar : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M,
      -K ≤ metricScalarAt (S.family.metric (c - t)) x) (v₀ : V) :
    ∃ γ : ℝ → V, γ 0 = v₀ ∧ ContinuousOn γ (Icc (0 : ℝ) T) ∧
      (∀ t ∈ Ico (0 : ℝ) T, ∃ w : V,
        HasDerivWithinAt γ w (Ici (0 : ℝ)) t ∧
        ∀ v : V, vectorGalerkinMass (S.family.metric (c - t)) J hJ w v +
          vectorAdjointForm (S.family.metric (c - t)) J hJ (γ t) v = 0) ∧
      (∀ t ∈ Icc (0 : ℝ) T,
        vectorGalerkinMass (S.family.metric (c - t)) J hJ (γ t) (γ t) ≤
          vectorGalerkinMass (S.family.metric c) J hJ v₀ v₀ * Real.exp (K * t)) ∧
      IntervalIntegrable (fun t =>
        vectorDirichletForm (S.family.metric (c - t)) J hJ (γ t) (γ t)) volume 0 T ∧
      ∀ t ∈ Icc (0 : ℝ) T,
        2 * (∫ s in (0 : ℝ)..t,
          vectorDirichletForm (S.family.metric (c - s)) J hJ (γ s) (γ s)) ≤
        vectorGalerkinMass (S.family.metric c) J hJ v₀ v₀ *
          (1 + max K 0 * t * Real.exp (max K 0 * t)) := by
  let Drev : RealTimeInterval :=
    { carrier := {t : ℝ | c - t ∈ D.carrier}
      regular := {t : ℝ | c - t ∈ D.regular}
      initial := c - D.initial
      initial_mem := by
        change c - (c - D.initial) ∈ D.carrier
        simpa only [sub_sub_cancel] using D.initial_mem
      regular_subset := fun _ ht => D.regular_subset ht
      regular_isOpen := D.regular_isOpen.preimage (continuous_const.sub continuous_id)
      regular_mem_nhds := by
        intro t ht
        exact (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds
          (D.regular_mem_nhds ht) }
  have hg : MetricFamilySmoothOn Drev (fun t => S.family.metric (c - t)) :=
    hS.smoothMetric.comp_time (contDiff_const.sub contDiff_id).contDiffOn
      (continuous_const.sub continuous_id).continuousOn
      (fun _ ht => ht) (fun _ ht => ht)
  obtain ⟨γ, hγ0, hγcont, hγsol⟩ :=
    DifferentialGeometry.Analysis.Parabolic.exists_vectorGalerkin_evolution hg hT
      hreg J hJ hJi v₀
  have hm := reversed_vectorGalerkin_mass_bound S hS J hJ hreg γ hγcont hγsol hscalar
  have hi := reversed_vectorGalerkin_integrated_energy_bound S hS J hJ hT.le
    hreg γ hγcont hγsol hscalar
  refine ⟨γ, hγ0, hγcont, hγsol, ?_, hi.1, ?_⟩
  · intro t ht
    simpa only [hγ0] using hm t ht
  · intro t ht
    simpa only [hγ0] using hi.2 t ht

end DifferentialGeometry.PDE.RicciFlow
end

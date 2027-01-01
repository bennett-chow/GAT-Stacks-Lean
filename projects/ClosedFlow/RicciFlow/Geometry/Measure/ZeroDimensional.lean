/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Topology.Manifold.ZeroDimensional
import DifferentialGeometry.Analysis.Integration.Measure.PullbackCross
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Euclidean

/-!
# Actual volume in dimension zero

A preconnected zero-dimensional manifold containing a point is a singleton.
Its actual Riemannian volume is the Dirac measure, with mass one. The
normalization follows from a genuine diffeomorphism to the zero-dimensional
Euclidean space and the actual cross-model volume transformation theorem.
Compactness is produced from the singleton topology, not assumed.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section

open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff

namespace RicciFlow.Geometry.Measure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [PreconnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual volume of a preconnected zero-dimensional Riemannian manifold
is the unit Dirac measure at any of its points. -/
theorem riemannianVolumeMeasure_eq_dirac_of_finrank_eq_zero
    (g : SmoothRiemannianMetric I M) (hn : Module.finrank ℝ E = 0) (p : M) :
    letI : Subsingleton M := subsingleton_of_preconnected_of_finrank_eq_zero I hn
    riemannianVolumeMeasure I M g = MeasureTheory.Measure.dirac p := by
  let : Subsingleton E := Module.finrank_zero_iff.mp hn
  let : Subsingleton M := subsingleton_of_preconnected_of_finrank_eq_zero I hn
  let V := EuclideanSpace ℝ (Fin 0)
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  let e : M ≃ₘ⟮I, 𝓘(ℝ, V)⟯ V := {
    toEquiv := {
      toFun := fun _ => 0
      invFun := fun _ => p
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _ }
    contMDiff_toFun := contMDiff_const
    contMDiff_invFun := contMDiff_const }
  have hmetric : Diffeomorph.pullbackMetricCross (euclideanMetric (E := V)) e = g := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    have hv : v = 0 := Subsingleton.elim (α := E) _ _
    rw [hv]
    simp only [map_zero, zero_apply]
  have hvolume : riemannianVolumeMeasure 𝓘(ℝ, V) V (euclideanMetric (E := V)) =
      MeasureTheory.Measure.dirac (0 : V) := by
    rw [riemannianVolumeMeasure_euclideanMetric]
    have hpar : parallelepiped (stdOrthonormalBasis ℝ V) = (univ : Set V) := by
      apply eq_univ_of_forall
      intro x
      rw [mem_parallelepiped_iff]
      refine ⟨0, ⟨le_rfl, by intro i; exact zero_le_one⟩, ?_⟩
      exact Subsingleton.elim _ _
    have hmass : (volume : MeasureTheory.Measure V) univ = 1 := by
      rw [← hpar]
      exact (stdOrthonormalBasis ℝ V).volume_parallelepiped
    ext A _
    by_cases hA : (0 : V) ∈ A
    · have hset : A = univ := eq_univ_of_forall fun x =>
        (Subsingleton.elim (α := V) 0 x) ▸ hA
      simp only [hset, hmass, measure_univ]
    · have hset : A = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
        hA ((Subsingleton.elim (α := V) x 0) ▸ hx)
      simp only [hset, measure_empty]
  rw [← hmetric, riemannianVolumeMeasure_pullback_cross, hvolume]
  exact MeasureTheory.Measure.map_dirac' e.symm.continuous.measurable 0

end RicciFlow.Geometry.Measure

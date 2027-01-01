/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Integration.Measure.LocalRestriction
import DifferentialGeometry.Topology.Manifold.ZeroDimensional

/-!
# Riemannian volume in dimension zero

On a preconnected zero-dimensional manifold with a chosen point, the canonical
Riemannian volume is the Dirac measure at that point. Its mass comes from the
basis-normalized model Haar measure and the determinant of the empty Gram matrix.
-/

set_option autoImplicit false
noncomputable section

open Manifold MeasureTheory Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Integral.Measure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A point in a preconnected zero-dimensional manifold has canonical volume one,
for any smooth Riemannian metric. No normalization hypothesis is needed. -/
theorem riemannianVolumeMeasure_eq_dirac_of_finrank_eq_zero
    (hn : Module.finrank ℝ E = 0) (g : SmoothRiemannianMetric I M) (p : M) :
    riemannianVolumeMeasure I M g = Measure.dirac p := by
  classical
  let : Subsingleton E := Module.finrank_zero_iff.mp hn
  let : Subsingleton M := subsingleton_of_preconnected_of_finrank_eq_zero I hn
  let : IsEmpty (Fin (Module.finrank ℝ E)) := hn ▸ inferInstance
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  have hpar : parallelepiped (Tensor.Coordinates.chartModelBasis E) = univ := by
    simp [parallelepiped_basis_eq]
  have hmass : modelHaar (E := E) univ = 1 := by
    rw [modelHaar, ← hpar]
    exact Module.Basis.addHaar_self _
  have hhaar : modelHaar (E := E) = Measure.dirac (0 : E) := by
    ext s hs
    by_cases h : (0 : E) ∈ s
    · have he : s = univ := eq_univ_of_forall fun x => Subsingleton.elim (0 : E) x ▸ h
      simp [he, hmass]
    · have he : s = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
        h (Subsingleton.elim x (0 : E) ▸ hx)
      simp [he]
  have hdensity (x : M) : chartDensity g p x = 1 := by
    simp [chartDensity, Matrix.det_isEmpty]
  have htarget : (extChartAt I p).target = univ :=
    eq_univ_of_forall fun x =>
      Subsingleton.elim (extChartAt I p p) x ▸ mem_extChartAt_target p
  have hlocal : chartLocalMeasure g p = Measure.dirac p := by
    simp only [chartLocalMeasure, htarget, Measure.restrict_univ, hdensity,
      ENNReal.ofReal_one, withDensity_const, one_smul, hhaar, Measure.map_dirac]
    congr 1
    exact Subsingleton.elim _ _
  have hsource : univ ⊆ (chartAt H p).source := by
    intro x _
    exact Subsingleton.elim p x ▸ mem_chart_source H p
  have hglobal := riemannianVolumeMeasure_restrict_eq_chartLocalMeasure_restrict
    g p (K := univ) isCompact_univ hsource
  simpa only [Measure.restrict_univ, hlocal] using hglobal

end DifferentialGeometry.Integral.Measure

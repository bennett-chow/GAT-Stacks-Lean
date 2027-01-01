/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalSliceRadiusLipschitz
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryUniformCapacity

/-! # Smooth cutoffs for the limsup of the physical curvature radius

The cap at the upper plateau gives a finite real Lipschitz phase even when
different connected components have finite and infinite radii.
-/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow DifferentialGeometry TopologicalSpace
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow RicciFlow.Geometry
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
universe u

attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf

/-- Capping an extended radius with additive spatial distortion produces a real
function with the same unit distance bound, including across infinite distances. -/
theorem closedRadius_edist_capped_toReal_le {X : Type*} (R : X → ℝ≥0∞) (d : X → X → ℝ≥0∞)
    (sym : ∀ x y, d x y = d y x) (spatial : ∀ x y, R x ≤ R y + d x y) (cap : ℝ)
    (x y : X) :
    edist (min (R x) (ENNReal.ofReal cap)).toReal (min (R y) (ENNReal.ofReal cap)).toReal
      ≤ d x y := by
  let C := ENNReal.ofReal cap
  let f (z : X) := min (R z) C
  have fin (z : X) : f z ≠ ⊤ := ((min_le_right _ _).trans_lt ENNReal.ofReal_lt_top).ne
  have bound (a b : X) (hd : d a b ≠ ⊤) : (f a).toReal ≤ (f b).toReal + (d a b).toReal := by
    rw [← ENNReal.toReal_add (fin b) hd]
    apply ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨fin b, hd⟩)
    change min (R a) C ≤ min (R b) C + d a b
    rw [← min_add_add_right]
    exact le_min ((min_le_left _ _).trans (spatial a b))
      ((min_le_right _ _).trans (le_self_add ..))
  by_cases h : d x y = ⊤
  · rw [h]
    exact le_top
  rw [edist_dist, ENNReal.ofReal_le_iff_le_toReal h, Real.dist_eq, abs_le]
  have forward := bound x y h
  have backward := bound y x (by rwa [sym y x])
  rw [sym y x] at backward
  change -(d x y).toReal ≤ (f x).toReal - (f y).toReal ∧
    (f x).toReal - (f y).toReal ≤ (d x y).toReal
  constructor <;> linarith

/-- On an actual precompact comparison patch the cutoff vanishes at physical
radius at most r and equals one at radius at least 2r, with the same gradient
constant on every patch, slice and row selection. -/
theorem ClosedNoncollapsedLimitPresentation.original_chart_radius_limsup_smooth_cutoff
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
    [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)
    (s : ℝ) {g : SmoothRiemannianMetric (𝓡 n) M} {p : M} {mass : Set M → ℝ}
    (c : RegularSliceComparison g p (fun i => P.metric i s) (P.sliceKernel s) mass)
    (U : Opens c.domain) [SigmaCompactSpace U] (hc : IsCompact (closure (U : Set c.domain)))
    (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) :
    let G := (g.restrictOpen c.domain).restrictOpen U
    let row i := toSolutionOn (P.metric (c.seq i)) (closedPoleSlab (P.depth (c.seq i)) h hh)
    let R (x : U) := limsup (fun i => curvatureRadius (row i) (c.embed i x.val) s) atTop
    ∃ χ : U → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ) ∞ χ ∧ (∀ x, χ x ∈ Icc 0 1) ∧
      (∀ x, R x ≤ ENNReal.ofReal r → χ x = 0) ∧
      (∀ x, ENNReal.ofReal (2 * r) ≤ R x → χ x = 1) ∧
      ∀ x, Real.sqrt (normGradSqFun G χ x) ≤
        Closing.splittingTrajectorySpatialCutoffConstant / r := by
  intro G row R
  let cap := ENNReal.ofReal (2 * r)
  let f (x : U) := (min (R x) cap).toReal
  have lip := closedRadius_edist_capped_toReal_le R (riemannianEDistOf G)
    (fun x y => DifferentialGeometry.riemannianEDistOf_comm G x y)
    (fun x y => P.original_chart_radius_limsup_le_add_edist s c U hc x y) (2 * r)
  obtain ⟨χ, smooth, range, low, high, grad⟩ :=
    Closing.splittingTrajectory_exists_uniform_spatial_radius_cutoff G f lip r hr hr1
  refine ⟨χ, smooth, range, ?_, ?_, grad⟩
  · intro x hx
    apply low
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top ((min_le_left _ _).trans hx)).trans_eq
      (ENNReal.toReal_ofReal hr.le)
  · intro x hx
    apply high
    change 2 * r ≤ (min (R x) cap).toReal
    rw [min_eq_right hx, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * r)]

end RicciFlow.VolumeDichotomy

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OrbifoldSteadyHeatComparison
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticOrbifoldScalarLower
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Neck.OrbifoldCutoff
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Supersolutions for the physical orbifold heat rows -/
noncomputable section
open Set Filter MeasureTheory Function Metric Manifold Bamler Topology TopologicalSpace
open scoped ENNReal NNReal Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature BryantBlueprint BryantBlueprint.SphericalEnd
namespace BryantOrbifold
universe u v
variable {X : Type u} [MetricSpace X] {A : Atlas X} {g : RiemannianMetric A} {f : SmoothFunction A}
  {J : Set ℝ} {F : MetricFlow.{v} J} {e : SliceCoordinates X F} {d : J → X → X → ℝ≥0∞}

private def smoothDiff (u v : SmoothFunction A) : SmoothFunction A :=
  ⟨fun y => u y - v y,fun p => (u.smooth_lift p).sub (v.smooth_lift p)⟩

private theorem smoothDiff_lift (u v : SmoothFunction A) (x : X) :
    (smoothDiff u v).lift x = u.lift x + (-1:ℝ) • v.lift x := by
  ext z
  change u ((A.chart x).project z) - v ((A.chart x).project z) =
    u ((A.chart x).project z) + -1 * v ((A.chart x).project z)
  rw [neg_one_mul,sub_eq_add_neg]

/-- The generator agrees with the weighted Laplacian in the centered uniformizer. -/
theorem driftedHeatOperator_eq_weightedLift (g : RiemannianMetric A) (f u : SmoothFunction A)
    (x : X) : driftedHeatOperator g f u x =
      weightedLaplacian (g.lift x) (-(f.lift x)) (u.lift x) (A.chart x).origin :=
  steadyHeatOperator_eq_weighted (g.lift x) (f.lift x) (u.lift x) (A.chart x).origin

/-- The canonical orbifold generator is additive on globally smooth
orbifold functions, including at the center of every singular chart. -/
theorem driftedHeatOperator_sub (u v : SmoothFunction A) (x : X) :
    driftedHeatOperator g f (fun y => u y - v y) x =
      driftedHeatOperator g f u x - driftedHeatOperator g f v x := by
  change driftedHeatOperator g f (smoothDiff u v) x = _
  rw [driftedHeatOperator_eq_weightedLift g f (smoothDiff u v) x,
    driftedHeatOperator_eq_weightedLift g f u x,driftedHeatOperator_eq_weightedLift g f v x,
    smoothDiff_lift,weightedLaplacian_add,weightedLaplacian_const_smul,neg_one_mul,sub_eq_add_neg]

/-- The physical heat row applied to compactly supported nonnegative smooth
initial data is bounded by any smooth supersolution on a closed time slab. -/
theorem CylindricalModel.kernelEvolution_le_supersolution (H : CylindricalModel g f)
    (he : IsGeometricPresentation e d (SmoothOnLifts A) (fun _ => driftedHeatOperator g f))
    (a b : J) (hab : a < b) (hJ : Icc (a : ℝ) b ⊆ J)
    (V : ℝ → SmoothFunction A) (V' : ℝ → X → ℝ)
    (hc : ContinuousOn (fun z : ℝ × X => V z.1 z.2) (Icc (a : ℝ) b ×ˢ univ))
    (hV : ∃ k : ℝ, ∀ t ∈ Icc (a : ℝ) b, ∀ x, k ≤ V t x)
    (hd : ∀ t ∈ Ioc (a : ℝ) b, ∀ x, HasDerivWithinAt (fun r => V r x) (V' t x) (Icc (a:ℝ) b) t)
    (hL : ∀ t ∈ Ioc (a : ℝ) b, ∀ x, driftedHeatOperator g f (V t) x ≤ V' t x)
    (φ : SmoothFunction A) (hs : HasCompactSupport (φ : X → ℝ))
    (hp : ∀ x, 0 ≤ φ x) (hinit : ∀ x, φ x ≤ V a x) :
    ∀ t ∈ Icc (a : ℝ) b, ∀ x, kernelEvolutionIn e a φ t x ≤ V t x := by
  let : ConnectedSpace X := H.connected
  let : CompleteSpace X := H.complete
  let : ProperSpace X := properSpace_of_complete_chain_metric H.length
  obtain ⟨E,hE⟩ := constant_hamilton_energy H.steady
  have hEn (y : A.regularOpen) : normGradSqFun g.regularMetric f.regularPotential y ≤ E := by
    rw [← RiemannianMetric.regularEnergy,← hE y.val]
    linarith [H.scalar_nonneg y.val]
  obtain ⟨o,ho⟩ := A.dense_regularOpen.nonempty
  let O : A.regularOpen := ⟨o,ho⟩
  have hE0 : 0 ≤ E := (metric_inner_self_nonneg g.regularMetric O
    (gradFun g.regularMetric f.regularPotential O)).trans (hEn O)
  have hgrad (y : A.regularOpen) : normGradSqFun g.regularMetric f.regularPotential y ≤
      (Real.sqrt E)^2 := (hEn y).trans_eq (Real.sq_sqrt hE0).symm
  let u := kernelEvolutionIn e a φ
  obtain ⟨C,hC⟩ := ((hs.isCompact_range φ.continuous).image continuous_abs).bddAbove
  obtain ⟨k,hk⟩ := hV
  have hu := he.solves a b hab hJ φ φ.smooth_lift hs hp
  let w := fun t x => u t x - V t x
  let dw := fun t x => driftedHeatOperator g f (u t) x - V' t x
  have hw := g.parabolic_nonpos_of_steady_subsolution H.length H.exists_arclength_segment f
      (RiemannianMetric.steady_regular_of_lifts H.steady) (Real.sqrt_nonneg E) hgrad w dw
      (hu.1.sub hc) (by
        refine ⟨C-k,?_⟩
        intro t ht x
        have hr : t ∈ J ∧ (a : ℝ) ≤ t := ⟨hJ ht,ht.1⟩
        have h : u t x ≤ C := by
          dsimp only [u,kernelEvolutionIn]
          rw [dite_eq_left hr]
          apply (le_abs_self _).trans
          simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const
            (μ := F.kernel a ⟨t,hr.1⟩ hr.2 (e _ x)) (f := fun z => φ ((e a).symm z))
            (C := C) (Eventually.of_forall fun z => hC ⟨φ ((e a).symm z),⟨_,rfl⟩,rfl⟩)
        exact sub_le_sub h (hk t ht x))
      (fun t ht p => ((hu.2.2 t ht).1 p).sub ((V t).smooth_lift p))
      (fun t ht x => ((hu.2.2 t ht).2 x).sub (hd t ht x))
      (fun t ht x => (sub_le_sub_left (hL t ht x) _).trans_eq
        (driftedHeatOperator_sub (g := g) (f := f) ⟨u t,(hu.2.2 t ht).1⟩ (V t) x).symm)
      (fun x => by simpa only [w,u,kernelEvolutionIn_initial] using sub_nonpos.mpr (hinit x))
  exact fun t ht x => sub_nonpos.mp (hw t ht x)

/-- Smooth, bounded nonnegative data on the whole orbifold can be tested
by smooth compact minorants using the orbifold cutoff theorem. -/
theorem integral_le_of_orbifold_compact_minorants [SigmaCompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (μ : ProbabilityMeasure X) (v : SmoothFunction A) (hn : ∀ x, 0 ≤ v x) {C : ℝ}
    (hC : ∀ x, v x ≤ C) {b : ℝ}
    (hh : ∀ u : SmoothFunction A, HasCompactSupport (u : X → ℝ) →
      (∀ x, 0 ≤ u x) → (∀ x, u x ≤ v x) → ∫ y, u y ∂(μ : Measure X) ≤ b) :
    (∫ y, v y ∂(μ : Measure X)) ≤ b := by
  choose φ hs he _ h01 using fun n => A.exists_smooth_cutoff
    (isCompact_compactCovering X n) isOpen_univ (subset_univ _)
  let vₙ (n : ℕ) : SmoothFunction A :=
    ⟨fun y => φ n y * v y,fun p => ((φ n).smooth_lift p).mul (v.smooth_lift p)⟩
  have hbound (n : ℕ) (x : X) : vₙ n x ∈ Icc 0 (v x) :=
    ⟨mul_nonneg (h01 n x).1 (hn x),mul_le_of_le_one_left (hn x) (h01 n x).2⟩
  have ht := tendsto_integral_of_dominated_convergence (f := (v : X → ℝ)) (fun _ : X => C)
    (fun n => (vₙ n).continuous.aestronglyMeasurable) (integrable_const C (μ := (μ : Measure X)))
    (fun n => Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hbound n x).1]
      exact (hbound n x).2.trans (hC x))
    (Eventually.of_forall fun x => by
      obtain ⟨N,hN⟩ := exists_mem_compactCovering x
      apply tendsto_nhds_of_eventually_eq
      filter_upwards [eventually_ge_atTop N] with n hn'
      change φ n x * v x = v x
      rw [he n (compactCovering_subset X hn' hN)]
      exact one_mul _)
  exact le_of_tendsto ht (Eventually.of_forall fun n =>
    hh (vₙ n) (hs n).mul_right (fun x => (hbound n x).1) (fun x => (hbound n x).2))

end BryantOrbifold

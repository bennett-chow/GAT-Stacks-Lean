/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedWeightedHeatAcrossMetricModelDefect
import RicciFlow.Bamler.MetricFlow.SolitonReverse
import RicciFlow.Bamler.MetricFlow.ForwardHeat

/-! # The actual forward transition integral across the deleted set of the unit model -/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection Bamler Bamler.MetricFlow
open scoped Manifold Topology ContDiff NNReal ENNReal
universe u
namespace RicciFlow.VolumeDichotomy
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2

/-- For bounded measurable initial data the actual forward transition integral is
smooth through the model defect once the physical transport equation is verified on
the regular overlap. Boundedness and continuity across each exceptional slice follow
from the original metric-flow transition kernels. -/
theorem original_forward_transition_across_model_defect
    {I : Set ℝ} {F : MetricFlow.{u} I} {μ : F.ConjugateHeatFlow} {hI : IsSolitonTimes I}
    {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] (A : SolitonModel hI F μ X)
    (o : X) (bad : Set X) (closed : IsClosed bad) (tubes : HasCubicCoordinateTubeBound o bad)
    (M : PointedRiemannianManifold (𝓡 4)) (j : M.M → X) (hj : Topology.IsOpenEmbedding j)
    (distances : ∀ p : M.M, ∃ B ∈ 𝓝 p, ∀ x ∈ B, ∀ y ∈ B,
      edist (j x) (j y) = riemannianEDistOf M.metric x y)
    (f : C^∞⟮𝓡 4, M.M; ℝ⟯) (s : I) (v : F.Slice s → ℝ)
    (meas : Measurable v) (B : ℝ) (bound : ∀ y, ‖v y‖ ≤ B)
    {J : Set ℝ} (op : IsOpen J) (inc : J ⊆ I) (later : ∀ t ∈ J, (s : ℝ) < t)
    (u : ℝ → M.M → ℝ) (values : ∀ t (ht : t ∈ J) x,
      u t x = ∫ y, v y ∂F.kernel s ⟨t,inc ht⟩ (later t ht).le (A.phiInv ⟨t,inc ht⟩ (j x))) :
    let g := M.metric
    let rate t x := (-t)⁻¹ * (laplacian (LeviCivita g) g (u t) x -
      g.inner x (gradientFun g (u t) x) (gradientFun g f x))
    (∀ t ∈ J, ∀ x, j x ∉ bad →
      ContMDiffAt (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ) ∞ (uncurry u) (t,x) ∧
        HasDerivAt (fun r => u r x) (rate t x) t) →
    ∀ t ∈ J, ∀ x, ContMDiffAt (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ) ∞ (uncurry u) (t,x) ∧
      HasDerivAt (fun r => u r x) (rate t x) t := by
  intro g rate regular
  have negative (t : ℝ) (ht : t ∈ J) : t < 0 := hI.neg (inc ht)
  have cap (t : ℝ) (ht : t ∈ J) (x : M.M) : |u t x| ≤ B := by
    rw [values t ht x]
    let p := A.phiInv ⟨t,inc ht⟩ (j x)
    let law := F.kernel s ⟨t,inc ht⟩ (later t ht).le p
    let : IsProbabilityMeasure law := (F.kernelProbability s ⟨t,inc ht⟩ (later t ht).le p).property
    simpa only [Real.norm_eq_abs,probReal_univ,mul_one] using
      norm_integral_le_of_norm_le_const (μ := law) (Eventually.of_forall bound)
  have cont (t : ℝ) (ht : t ∈ J) : Continuous (u t) := by
    let q : I := ⟨t,inc ht⟩
    let : NeZero (solitonScale q) := ⟨(solitonScale_pos (hI.neg q.2)).ne'⟩
    have pull : Continuous (A.phiInv q) := (A.slice q).symm.toHomeomorph.continuous.comp
      (ScaledMetric.homeomorph (solitonScale q) X).continuous
    exact (((F.continuous_heat_of_bounded s q (later t ht) v meas B bound).comp
      (pull.comp hj.continuous))).congr (fun x => (values t ht x).symm)
  have smooth : ContDiffOn ℝ ∞ (fun t : ℝ => (-t)⁻¹) J :=
    contDiffOn_id.neg.inv (fun t ht => (neg_pos.mpr (negative t ht)).ne')
  have result := metric_model_weighted_heat_across_cubic_defect o bad closed tubes M j hj
    distances op _ smooth (fun t ht => inv_pos.mpr (neg_pos.mpr (negative t ht)))
    f 0 1 u ⟨B,cap⟩ cont
  simpa [rate,g] using result (by simpa [rate,g] using regular)

end RicciFlow.VolumeDichotomy

/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Necks.GoodSetContract
import RicciFlow.MeasureTheory.Rectifiable.BoundedChart

/-! Checked consumers of the complete good-set output predicate.
These conditional consequences do not prove existence of a good set. -/

noncomputable section
open Set Metric MeasureTheory Manifold
open scoped ENNReal NNReal Manifold ContDiff
namespace CheegerJiangNaber
open DifferentialGeometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

/-- The good-set distance bounds give the expected Euclidean chart using
the same original coordinates, with finite forward and inverse constants. -/
theorem SmoothGoodSetConclusions.hasEuclideanChart
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    {n k : ℕ} {δ : ℝ≥0} {η : ℝ} {p : M} {Ccut Cerror ε : ℝ}
    (A : LocalEntropySetup g p (δ : ℝ) Ccut) (hε : 0 ≤ ε) :
    letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
    letI : PseudoMetricSpace M := g.toPseudoMetricSpace
    letI : MetricSpace M := .ofT0PseudoMetricSpace M
    letI : ProperSpace M := hg.properSpace_toPseudoMetricSpace
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    ∀ (N : NeckGeometry n k δ η p) (u : Fin k → M → ℝ) (G : Set M),
      SmoothGoodSetConclusions g hg n k A Cerror ε N u G → HasEuclideanChart k G := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : MetricSpace M := .ofT0PseudoMetricSpace M
  let : ProperSpace M := hg.properSpace_toPseudoMetricSpace
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro N u G h
  have hdist := h.2.2.2.1
  let L : ℝ≥0 := ⟨1 + ε, by linarith⟩
  refine ⟨fun x : G => coordinateValue u (x : M), L, L, ?_, ?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    exact (hdist x x.property y y.property).2
  · apply AntilipschitzWith.of_le_mul_dist
    intro x y
    have hh := (hdist x x.property y y.property).1
    have hh' : dist (x : M) (y : M) / (1 + ε) ≤
        dist (coordinateValue u (x : M)) (coordinateValue u (y : M)) := by
      simpa only [div_eq_mul_inv, mul_comm] using hh
    have hp : 0 < 1 + ε := by linarith
    change dist (x : M) (y : M) ≤
      (1 + ε) * dist (coordinateValue u (x : M)) (coordinateValue u (y : M))
    simpa only [mul_comm] using (div_le_iff₀ hp).mp hh'

/-- The global lower Holder conclusion forces injectivity on all buffered
centers, not merely on the good set, when the error is below one. -/
theorem SmoothGoodSetConclusions.injOn_buffer_centers
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    {n k : ℕ} {δ : ℝ≥0} {η : ℝ} {p : M} {Ccut Cerror ε : ℝ}
    (A : LocalEntropySetup g p (δ : ℝ) Ccut) (hε : ε < 1) :
    letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
    letI : PseudoMetricSpace M := g.toPseudoMetricSpace
    letI : MetricSpace M := .ofT0PseudoMetricSpace M
    letI : ProperSpace M := hg.properSpace_toPseudoMetricSpace
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    ∀ (N : NeckGeometry n k δ η p) (u : Fin k → M → ℝ) (G : Set M),
      SmoothGoodSetConclusions g hg n k A Cerror ε N u G →
        InjOn (coordinateValue u) (N.centers ∩ ball p (15 / 8)) := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : MetricSpace M := .ofT0PseudoMetricSpace M
  let : ProperSpace M := hg.properSpace_toPseudoMetricSpace
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro N u G h x hx y hy he
  by_contra hxy
  have hd : 0 < dist x y := dist_pos.mpr hxy
  have hp : 0 < (1 - ε) * dist x y ^ (1 + ε) :=
    mul_pos (sub_pos.mpr hε) (Real.rpow_pos_of_pos hd _)
  have hh := (h.2.2.2.2.2.2 x hx y hy).1
  rw [he, dist_self] at hh
  exact (not_lt_of_ge hh) hp

end CheegerJiangNaber

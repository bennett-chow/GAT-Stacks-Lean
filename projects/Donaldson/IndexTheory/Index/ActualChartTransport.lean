import IndexTheory.Index.MetricTransitionTransport
import DifferentialGeometry.Analysis.Sobolev.Chart.CrossChartBounds.CrossChartBoundStrict

noncomputable section
namespace IndexTheory.Index.MetricCoefficientTransition

open Bundle Set Filter Topology MeasureTheory Manifold
open MetricComplexCotangent
open DifferentialGeometry DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Sobolev.Chart
open scoped Manifold ContDiff ENNReal

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {g : SmoothRiemannianMetric I M} {ι : Type*}
  (Q : MetricCoframeCover g ι)
local notation "E" => EuclideanSpace ℝ (Fin (Module.finrank ℝ R4))

/-- Actual base chart geometry and actual metric frame entries produce a
finite order-four supported transition estimate. All choices and the constant
precede the input components; base and frame centers are independent. -/
theorem exists_actual_chart_matrix_transport
    (a b : M) (i j : ι) {K : Set M} (hK : IsCompact K)
    (hKa : K ⊆ (chartAt H a).source) (hKb : K ⊆ (chartAt H b).source)
    (hKi : K ⊆ Q.baseSet i) (hKj : K ⊆ Q.baseSet j) :
    ∃ (Ω Ω' : Set E) (hΩ : IsOpen Ω) (_hΩ' : IsOpen Ω')
      (Φ : SmoothDiffeoBoundedAtOrder (Module.finrank ℝ R4) Ω Ω' 4)
      (hL : IsCompact ((fun x => toEuclidean (extChartAt I a x)) '' K))
      (hLΩ : ((fun x => toEuclidean (extChartAt I a x)) '' K) ⊆
        Ω ∩ frameDomain Q toEuclidean a i j),
      (∀ y ∈ Ω, Φ.toFun y = chartTransitionEuclid (I := I) (M := M) a b y) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ (u : Fin 4 → E → ℝ),
        (∀ c, ContDiff ℝ ∞ (u c)) → (∀ c, HasCompactSupport (u c)) → ∀ r,
        MemWkp 4 2 (fun y => ∑ c,
          extendedEntry Q toEuclidean a i j hL hΩ hLΩ (r,c) y * u c (Φ.toFun y)) univ ∧
        iteratedWeakSobolevNorm 4 2 (fun y => ∑ c,
          extendedEntry Q toEuclidean a i j hL hΩ hLΩ (r,c) y * u c (Φ.toFun y)) univ ≤
          ENNReal.ofReal C * ∑ c, iteratedWeakSobolevNorm 4 2 (u c) univ := by
  have : NeZero (Module.finrank ℝ R4) := ⟨by simp [R4]⟩
  obtain ⟨Ω, Ω', hΩ, hΩ', _hΩt, _hΩ't, _hΩo, _hΩ'o, hKΩ, Φ, hΦ, _hΦinv⟩ :=
    chartTransition_smoothDiffeoBoundedAtOrder_strict (I := I) a b hK hKa hKb 4
  have hL : IsCompact ((fun x => toEuclidean (extChartAt I a x)) '' K) := by
    have hc := (image_extChartAt_compact_subset_target_of_subset (I := I) hK hKa).1
    simpa only [Set.image_image] using hc.image toEuclidean.continuous
  have hLD : ((fun x => toEuclidean (extChartAt I a x)) '' K) ⊆
      frameDomain Q toEuclidean a i j := by
    rintro y ⟨x, hx, rfl⟩
    apply (mem_frameDomain Q toEuclidean a i j _).mpr
    have hxs : x ∈ (extChartAt I a).source := by simpa only [extChartAt_source] using hKa hx
    simp only [ContinuousLinearEquiv.symm_apply_apply]
    exact ⟨(extChartAt I a).map_source hxs, by
      rw [(extChartAt I a).left_inv hxs]
      exact ⟨hKi hx, hKj hx⟩⟩
  have hLΩ : ((fun x => toEuclidean (extChartAt I a x)) '' K) ⊆
      Ω ∩ frameDomain Q toEuclidean a i j := fun y hy => ⟨hKΩ hy, hLD hy⟩
  refine ⟨Ω, Ω', hΩ, hΩ', Φ, hL, hLΩ, hΦ, ?_⟩
  exact exists_actual_matrix_transport_bound Q toEuclidean a i j hΩ hΩ' Φ 4 (by omega) hL hLΩ

end IndexTheory.Index.MetricCoefficientTransition

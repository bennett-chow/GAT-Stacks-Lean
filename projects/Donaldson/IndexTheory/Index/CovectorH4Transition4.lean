import IndexTheory.Index.CovectorSmoothTransition4
import IndexTheory.Index.HermitianFiniteClassicalChart
import IndexTheory.Index.MetricCotangentH4Real
import Mathlib.Tactic.Linter

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency true
namespace IndexTheory.Index.CovectorH4Transition4
open Bundle Set Filter MeasureTheory Manifold
open MetricComplexCotangent HermitianSectionChartL2 HermitianSectionL2
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Chart
open scoped Manifold ContDiff Topology BoundedContinuousFunction

private theorem dense_pointwise_transition {S X E : Type*} [TopologicalSpace X]
    [TopologicalSpace E] (e : S → X) (he : DenseRange e)
    (Ts Tt : X → (E →ᵇ C4)) (hs : Continuous Ts) (ht : Continuous Tt)
    (A : C4 →L[ℂ] C4) (r t : ℝ) (ys yt : E)
    (h : ∀ s, Tt (e s) yt = r • A (t • Ts (e s) ys)) :
    ∀ u, Tt u yt = r • A (t • Ts u ys) := by
  intro u
  apply isClosed_property he (isClosed_eq
    ((continuous_eval_const yt).comp ht)
    ((A.continuous.comp (((continuous_eval_const ys).comp hs).const_smul t)).const_smul r))
  exact h

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
  {g : SmoothRiemannianMetric I M} {ι : Type*} (Q : MetricCoframeCover g ι)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable {J : Type*} [Fintype J] (ρ : SmoothPartitionOfUnity J I M Set.univ)
  (a b : J → M) (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet)

private local instance coefficientH4Group : NormedAddCommGroup
    (HermitianSectionH4.H4 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb) :=
  Submodule.normedAddCommGroup (HermitianSectionH4.h4Submodule
    (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
private local instance coefficientH4Space : NormedSpace ℂ
    (HermitianSectionH4.H4 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb) :=
  (HermitianSectionH4.h4InnerProductSpace
    (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb).toNormedSpace
private local instance coefficientH3Space : NormedSpace ℂ
    (HermitianSectionH3.H3 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb) :=
  (HermitianSectionH3.h3InnerProductSpace
    (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb).toNormedSpace

/-- The actual existing defining H4 chart and arbitrary-cutoff H3 chart obey
FULL C4 transport at every genuine overlap point. Both maps are constructed
by their proved producers; no transition or approximation premise is supplied. -/
theorem completed_transition
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [I.Boundaryless] [T2Space M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {ι : Type*} (Q : MetricCoframeCover g ι)
    {J : Type*} [Fintype J] (ρ : SmoothPartitionOfUnity J I M Set.univ)
    (a b : J → M) (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet)
    (k : J) (c d x : M) {η : M → ℝ}
    (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η)
    (hc : tsupport η ⊆ (chartAt H c).source)
    (hd : tsupport η ⊆ (trivializationAt C4 Q.complexCore.Fiber d).baseSet)
    (hxc : x ∈ (chartAt H c).source) (hxa : x ∈ (chartAt H (a k)).source)
    (hxd : x ∈ Q.baseSet (Q.indexAt d)) (hxb : x ∈ Q.baseSet (Q.indexAt (b k)))
    (hρ : ρ k x ≠ 0) :
    let source := HermitianFiniteClassicalChart.exists_actual_defining_H4_C1_chart
      (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb (by simp) k
    let target := HermitianH3ActualContinuousChart.exists_actual_continuous_chart
      (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb c d hη hc hd (by simp)
    ∀ u : HermitianSectionH4.H4 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb,
      target.choose_spec.2.choose
          (HermitianSectionH4.toH3 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb u)
          (toEuclidean (extChartAt I c x)) =
        η x • Q.complexCore.coordChange (Q.indexAt (b k)) (Q.indexAt d) x
          ((ρ k x)⁻¹ • source.choose u
            (chartTransitionEuclid (I := I) c (a k) (toEuclidean (extChartAt I c x)))) := by
  let source := HermitianFiniteClassicalChart.exists_actual_defining_H4_C1_chart
    (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb (by simp) k
  let target := HermitianH3ActualContinuousChart.exists_actual_continuous_chart
    (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb c d hη hc hd (by simp)
  let Ts := source.choose
  let Tt := target.choose_spec.2.choose
  let lower := HermitianSectionH4.toH3 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb
  apply dense_pointwise_transition
    (HermitianSectionH4.smoothEmbeddingH4 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
    (HermitianSectionH4.denseRange_smoothEmbeddingH4 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
    Ts (fun u => Tt (lower u)) source.choose_spec.1 (Tt.continuous.comp lower.continuous)
  intro s
  change Tt (HermitianSectionH3.smoothEmbeddingH3 (F := C4) (V := Q.complexCore.Fiber)
      I g ρ a b ha hb s) _ = _
  have ht := target.choose_spec.2.choose_spec.1.1 s (toEuclidean (extChartAt I c x))
  have hs := source.choose_spec.2.1 s
    (chartTransitionEuclid (I := I) c (a k) (toEuclidean (extChartAt I c x)))
  have hv := CovectorSmoothTransition4.chart_transition_at_image Q c d (a k) (b k) x η (ρ k)
    (toSection (F := C4) (V := Q.complexCore.Fiber) I _ s) hxc hxa hxd hxb hρ
  exact ht.trans (hv.trans (congrArg
    (fun z : C4 => η x • Q.complexCore.coordChange (Q.indexAt (b k)) (Q.indexAt d) x
      ((ρ k x)⁻¹ • z)) hs.symm))

end IndexTheory.Index.CovectorH4Transition4

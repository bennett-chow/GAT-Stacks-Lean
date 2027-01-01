import IndexTheory.Index.FiniteWordEmbeddings
import IndexTheory.Index.MetricCotangentOrderedRelocalization
import IndexTheory.Index.HermitianSectionWordNorm
import IndexTheory.Index.MetricCotangentH4Real
import Mathlib.Tactic.Linter
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.MetricCotangentFiniteWordBounds
open Bundle Set MeasureTheory DifferentialGeometry
open MetricComplexCotangent HermitianSectionChartL2 HermitianSectionL2 OrderedWordNorm FiniteWordEmbeddings
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
  {g : SmoothRiemannianMetric I M} {ι : Type*} (Q : MetricCoframeCover g ι)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite : IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
private local instance volumeOpenPositive : (riemannianVolumeMeasure I M g).IsOpenPosMeasure :=
  riemannianVolumeMeasure_isOpenPosMeasure g
variable {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet)

private local instance lowerH3Normed : NormedAddCommGroup
    (HermitianSectionH3.H3 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb) := inferInstance
private local instance lowerH3Inner : InnerProductSpace ℂ
    (HermitianSectionH3.H3 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb) :=
  HermitianSectionH3.h3InnerProductSpace (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb
private local instance lowerH3Space : NormedSpace ℂ
    (HermitianSectionH3.H3 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb) :=
  (lowerH3Inner Q ρ a b ha hb).toNormedSpace
private local instance h4Normed : NormedAddCommGroup
    (HermitianSectionH4.H4 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb) :=
  Submodule.normedAddCommGroup (HermitianSectionH4.h4Submodule
    (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
private local instance h4Seminormed : SeminormedAddCommGroup
    (HermitianSectionH4.H4 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb) :=
  (h4Normed Q ρ a b ha hb).toSeminormedAddCommGroup
private local instance h4Metric : MetricSpace
    (HermitianSectionH4.H4 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb) :=
  (h4Normed Q ρ a b ha hb).toMetricSpace

private local instance h4Space : NormedSpace ℂ
    (HermitianSectionH4.H4 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb) :=
  (HermitianSectionH4.h4InnerProductSpace (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb).toNormedSpace



private theorem toReal_word_bound {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : EuclideanSpace ℝ (Fin d) → F) {C N : ℝ} (hC : 0 ≤ C) (hN : 0 ≤ N)
    (hb : ∀ k : ℕ, k ≤ 4 → ∀ α : Fin k → Fin d,
      eLpNorm (orderedPartial k α f) 2 volume ≤ ENNReal.ofReal C * ENNReal.ofReal N) :
    WordL2Bound 4 f (C*N) := by
  intro k hk α
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (by simp)) (hb k hk α)
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC, ENNReal.toReal_ofReal hN] using h

/-- Actual smooth complex cotangent H4 norm, used only as a named scalar
expression. This introduces no norm, topology, or alternative carrier. -/
def originalSmoothH4Size (s : ContMDiffSection I C4 ∞ Q.complexCore.Fiber) : ℝ :=
  ‖HermitianSectionH4.smoothEmbeddingH4 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb s‖

/-- Actual relocalization produces all individual word bounds on the SAME
original complex H4, with one constant before the section. -/
theorem exists_actual_word_bound (c d : M) {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
    (hχc : tsupport χ ⊆ (chartAt H c).source)
    (hχd : tsupport χ ⊆ (trivializationAt C4 Q.complexCore.Fiber d).baseSet) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ContMDiffSection I C4 ∞ Q.complexCore.Fiber,
      WordL2Bound 4 (chartCoordinatesLinear I c d χ s)
        (C * originalSmoothH4Size Q ρ a b ha hb s) := by
  have h := MetricCotangentOrderedRelocalization.exists_actual_cutoff_ordered_H4_bound
    Q ρ a b ha hb c d hχ hχc hχd
  refine ⟨h.choose,h.choose_spec.1.le,fun s => ?_⟩
  exact toReal_word_bound _ h.choose_spec.1.le (norm_nonneg _) (fun k hk α => (h.choose_spec.2 s).2 k hk α |>.2)

/-- Restricting to original real one-forms uses exactly the inherited real H4 norm. -/
theorem originalSmoothH4Size_real
    (β : Spin4.VariationWeitzenbock4.SmoothRealOneForm (I := I) (M := M)) :
    originalSmoothH4Size Q ρ a b ha hb (Q.fromRealForm β) =
      ‖MetricCotangentH4Real.realSmoothH4 Q ρ a b ha hb β‖ := rfl
end IndexTheory.Index.MetricCotangentFiniteWordBounds

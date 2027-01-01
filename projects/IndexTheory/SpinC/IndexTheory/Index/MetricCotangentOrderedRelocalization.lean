import IndexTheory.Index.MetricCotangentFiniteRelocalization
import Mathlib.Tactic.Linter

noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency true
namespace IndexTheory.Index.MetricCotangentOrderedRelocalization
open Bundle Set Filter Function MeasureTheory Manifold
open MetricComplexCotangent MetricCoefficientTransition
open HermitianSectionChartL2 HermitianSectionL2 HermitianSectionWordNorm
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open scoped Manifold ContDiff ENNReal

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
  {g : SmoothRiemannianMetric I M} {ι : Type*} (Q : MetricCoframeCover g ι)
local notation "E" => EuclideanSpace ℝ (Fin (Module.finrank ℝ R4))


private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite : IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
private local instance volumeOpenPositive : (riemannianVolumeMeasure I M g).IsOpenPosMeasure :=
  riemannianVolumeMeasure_isOpenPosMeasure g


private theorem norm_linear_negI {X Y : Type*} [AddCommMonoid X] [Module ℂ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℂ Y] (A : X →ₗ[ℂ] Y) (x : X) :
    ‖A ((-Complex.I) • x)‖ = ‖A x‖ := by
  rw [map_smul, norm_smul]
  simp only [norm_neg, Complex.norm_I, one_mul]

private theorem real_negI (z : C4) (r : Fin 4) : ((-Complex.I) • z r).re = (z r).im := by
  change ((-Complex.I) * z r).re = _
  simp

omit [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- Multiplication of the original section by -i identifies the actual imaginary
chart component with the real component of the same chart. -/
theorem chart_imag_eq_shifted_real (c d : M) (χ : M → ℝ)
    (s : ContMDiffSection I C4 ∞ Q.complexCore.Fiber) (r : Fin 4) :
    (fun y => (chartCoordinatesLinear I c d χ ((-Complex.I) • s) y r).re) =
      fun y => (chartCoordinatesLinear I c d χ s y r).im := by
  funext y
  have h := congrFun ((chartCoordinatesLinear I c d χ).map_smul (-Complex.I) s) y
  exact (congrArg (fun z : C4 => (z r).re) h).trans (real_negI _ r)

/-- Both actual real and imaginary components obey one original-H4 bound,
with a constant chosen before the original smooth section and coordinate. -/
theorem exists_actual_cutoff_components_H4_bound
    {J : Type*} [Fintype J] (ρ : SmoothPartitionOfUnity J I M univ) (a b : J → M)
    (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet)
    (c d : M) {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
    (hχc : tsupport χ ⊆ (chartAt H c).source)
    (hχd : tsupport χ ⊆ (trivializationAt C4 Q.complexCore.Fiber d).baseSet) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ContMDiffSection I C4 ∞ Q.complexCore.Fiber) (r : Fin 4),
      MemWkp 4 2 (fun y => (chartCoordinatesLinear I c d χ s y r).re) univ ∧
      MemWkp 4 2 (fun y => (chartCoordinatesLinear I c d χ s y r).im) univ ∧
      iteratedWeakSobolevNorm 4 2 (fun y => (chartCoordinatesLinear I c d χ s y r).re) univ ≤
        ENNReal.ofReal C * ENNReal.ofReal ‖HermitianSectionH4.smoothEmbeddingH4
          (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb s‖ ∧
      iteratedWeakSobolevNorm 4 2 (fun y => (chartCoordinatesLinear I c d χ s y r).im) univ ≤
        ENNReal.ofReal C * ENNReal.ofReal ‖HermitianSectionH4.smoothEmbeddingH4
          (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb s‖ := by
  have hreal := MetricCotangentFiniteRelocalization.exists_actual_cutoff_H4_bound
    Q ρ a b ha hb c d hχ hχc hχd
  let C := hreal.choose
  have hC := hreal.choose_spec.1
  have hbound := hreal.choose_spec.2
  refine ⟨C,hC,?_⟩
  intro s r
  have hr := hbound s r
  have hi := hbound ((-Complex.I) • s) r
  have heq := chart_imag_eq_shifted_real Q c d χ s r
  have hn := @norm_linear_negI _ _ _ _ _
    (HermitianSectionH4.h4InnerProductSpace (F := C4) (V := Q.complexCore.Fiber)
      I g ρ a b ha hb).toNormedSpace
    (HermitianSectionH4.smoothEmbeddingH4
      (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb) s
  refine ⟨hr.1, (congrArg (fun f : E → ℝ => MemWkp 4 2 f univ) heq).mp hi.1, hr.2, ?_⟩
  exact (congrArg (fun f : E → ℝ => iteratedWeakSobolevNorm 4 2 f univ) heq).symm.le.trans
    (hi.2.trans_eq (congrArg (fun n : ℝ => ENNReal.ofReal C * ENNReal.ofReal n) hn))


private theorem component_sum_bound (C : ℝ) (N : ℝ≥0∞) (u v : Fin 4 → ℝ≥0∞)
    (hu : ∀ r, u r ≤ ENNReal.ofReal C * N)
    (hv : ∀ r, v r ≤ ENNReal.ofReal C * N) :
    (∑ r, u r) + ∑ r, v r ≤ ENNReal.ofReal (8 * C) * N := by
  calc
    _ ≤ (∑ _r : Fin 4, ENNReal.ofReal C * N) + ∑ _r : Fin 4, ENNReal.ofReal C * N :=
      add_le_add (Finset.sum_le_sum (fun r _ => hu r)) (Finset.sum_le_sum (fun r _ => hv r))
    _ = _ := by
      rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 8)]
      norm_num only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ENNReal.ofReal_ofNat]
      ring

private theorem word_le_total {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : EuclideanSpace ℝ (Fin d) → F) (k : ℕ) (hk : k ≤ 4) (α : Fin k → Fin d) :
    eLpNorm (OrderedWordNorm.orderedPartial k α f) 2 volume ≤ OrderedWordNorm.orderedJetNorm 4 f := by
  classical
  calc
    _ ≤ ∑ β : Fin k → Fin d, eLpNorm (OrderedWordNorm.orderedPartial k β f) 2 volume :=
      Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ α)
    _ ≤ ∑ j ∈ Finset.range 5, ∑ β : Fin j → Fin d,
        eLpNorm (OrderedWordNorm.orderedPartial j β f) 2 volume :=
      Finset.single_le_sum (f := fun j => ∑ β : Fin j → Fin d,
        eLpNorm (OrderedWordNorm.orderedPartial j β f) 2 volume)
        (fun _ _ => bot_le) (show k ∈ Finset.range 5 from by simp; omega)

/-- The full ordinary complex-vector ordered-word norm, and every actual word
through four, are controlled by the same original H4 graph norm. All scalar
chosen weak derivatives are converted using the actual smooth word identity;
no rough mixed-derivative commutation or coefficient Dirac estimate occurs. -/
theorem exists_actual_cutoff_ordered_H4_bound
    {J : Type*} [Fintype J] (ρ : SmoothPartitionOfUnity J I M univ) (a b : J → M)
    (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet)
    (c d : M) {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
    (hχc : tsupport χ ⊆ (chartAt H c).source)
    (hχd : tsupport χ ⊆ (trivializationAt C4 Q.complexCore.Fiber d).baseSet) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ContMDiffSection I C4 ∞ Q.complexCore.Fiber),
      OrderedWordNorm.orderedJetNorm 4 (chartCoordinatesLinear I c d χ s) ≤
        ENNReal.ofReal C * ENNReal.ofReal ‖HermitianSectionH4.smoothEmbeddingH4
          (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb s‖ ∧
      ∀ k : ℕ, k ≤ 4 → ∀ α : Fin k → Fin (Module.finrank ℝ R4),
        MemLp (OrderedWordNorm.orderedPartial k α (chartCoordinatesLinear I c d χ s)) 2 volume ∧
        eLpNorm (OrderedWordNorm.orderedPartial k α (chartCoordinatesLinear I c d χ s)) 2 volume ≤
          ENNReal.ofReal C * ENNReal.ofReal ‖HermitianSectionH4.smoothEmbeddingH4
            (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb s‖ := by
  have hall := exists_actual_cutoff_components_H4_bound Q ρ a b ha hb c d hχ hχc hχd
  let C := hall.choose
  have hC := hall.choose_spec.1
  have hbnd := hall.choose_spec.2
  refine ⟨8*C, mul_pos (by norm_num) hC, ?_⟩
  intro s
  have hf := chartCoordinates_contDiff I c d hχ hχc hχd s
  have hc := chartCoordinates_hasCompactSupport I c d hχc s
  have ht := (OrderedWordNorm.orderedJetNorm_le_weakSobolev_components 4 hf hc).trans
    (component_sum_bound C (ENNReal.ofReal ‖HermitianSectionH4.smoothEmbeddingH4
      (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb s‖)
      (fun r => iteratedWeakSobolevNorm 4 2 (fun y => (chartCoordinatesLinear I c d χ s y r).re) univ)
      (fun r => iteratedWeakSobolevNorm 4 2 (fun y => (chartCoordinatesLinear I c d χ s y r).im) univ)
      (fun r => (hbnd s r).2.2.1) (fun r => (hbnd s r).2.2.2))
  exact ⟨ht, fun k hk α => ⟨OrderedWordNorm.memLp_orderedPartial k α hf hc,
    (word_le_total _ k hk α).trans ht⟩⟩

end IndexTheory.Index.MetricCotangentOrderedRelocalization
#lint- only unusedArguments simpNF synTaut

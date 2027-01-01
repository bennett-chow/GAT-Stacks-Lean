import IndexTheory.Index.CrossFrameJets
import IndexTheory.Index.MetricCotangentH3Real
import IndexTheory.Index.FiniteWordEmbeddings
import Mathlib.Tactic.Linter

/-!
# S03 products: cotangent words through order three for Π2

Cotangent relocalization at order three in Codex word form, for real 1-forms, bounded by the
literal `‖β‖_{H3}`:

* `exists_realForm_words_le_H3`: for a cutoff `χ` supported in the chart at `c` and the
  cotangent trivialization at `d`, every ordered word of order `≤ 3` of the chart coordinates of
  `Q.fromRealForm β` is bounded in `L²` by `K ‖β‖_{H3}`;
* `realSmoothH3_norm_nonneg`: `0 ≤ ‖β‖_{H3}`, proved here, in a light context, so that the heavy
  global module never has to synthesize it.

Uses NEW2 `MetricCotangentFiniteRelocalizationH3.exists_actual_cutoff_H3_bound` and
`CrossFrameJets.complex_jets_le_of_real_components` (generic in the order `k`). Options copied
from `CrossFrameJets` (no `respectTransparency` override).

Transplanted from the pi-products scout probes `scoutpi-15` and `scoutpi-29`.
-/

noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
open Bundle Set MeasureTheory
open IndexTheory.Index MetricComplexCotangent HermitianSectionChartL2 OrderedWordNorm
  FiniteWordEmbeddings
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal

namespace IndexTheory.Index.S03Pi2CotangentWords

local notation "R4" => EuclideanSpace ℝ (Fin 4)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : SmoothRiemannianMetric I M} [I.Boundaryless] [T2Space M] [CompactSpace M]
  {κ : Type*} (Q : MetricCoframeCover g κ)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem word_le_jet {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : EuclideanSpace ℝ (Fin d) → F) (k : ℕ) (hk : k ≤ 3) (α : Fin k → Fin d) :
    eLpNorm (orderedPartial k α f) 2 volume ≤ orderedJetNorm 3 f := by
  classical
  calc
    _ ≤ ∑ β : Fin k → Fin d, eLpNorm (orderedPartial k β f) 2 volume :=
      Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ α)
    _ ≤ ∑ j ∈ Finset.range 4, ∑ β : Fin j → Fin d,
        eLpNorm (orderedPartial j β f) 2 volume :=
      Finset.single_le_sum (f := fun j => ∑ β : Fin j → Fin d,
        eLpNorm (orderedPartial j β f) 2 volume)
        (fun _ _ => bot_le) (show k ∈ Finset.range 4 from by simp; omega)

/-- **Cotangent words through order three, for real 1-forms, bounded by `‖β‖_{H3}`.** -/
theorem exists_realForm_words_le_H3
    {J₀ : Type*} [Fintype J₀] (σ : SmoothPartitionOfUnity J₀ I M univ) (a₀ b₀ : J₀ → M)
    (ha₀ : ∀ j, tsupport (σ j) ⊆ (chartAt H (a₀ j)).source)
    (hb₀ : ∀ j, tsupport (σ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b₀ j)).baseSet)
    (c d : M) (χ : C^∞⟮I, M; ℝ⟯)
    (hχc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
    (hχd : tsupport (χ : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber d).baseSet) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ β : Spin4.VariationWeitzenbock4.SmoothRealOneForm (I := I) (M := M),
      WordL2Bound 3 (chartCoordinatesLinear I c d χ (Q.fromRealForm β))
        (K * ‖MetricCotangentH3Real.realSmoothH3 Q σ a₀ b₀ ha₀ hb₀ β‖) := by
  have h := MetricCotangentFiniteRelocalizationH3.exists_actual_cutoff_H3_bound
    Q σ a₀ b₀ ha₀ hb₀ c d χ.contMDiff hχc hχd
  have hC := h.choose_spec.1
  refine ⟨4 * h.choose, by positivity, ?_⟩
  intro β r hr α
  have hjet := CrossFrameJets.complex_jets_le_of_real_components Q 3 c d χ hχc hχd
    (fun β => ENNReal.ofReal ‖HermitianSectionH3.smoothEmbeddingH3
      (F := C4) (V := Q.complexCore.Fiber) I g σ a₀ b₀ ha₀ hb₀ (Q.fromRealForm β)‖)
    h.choose (fun β q => (h.choose_spec.2 (Q.fromRealForm β) q).2) β
  have hword := (word_le_jet _ r hr α).trans hjet
  rw [← ENNReal.ofReal_mul (by positivity)] at hword
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hword
  rw [ENNReal.toReal_ofReal (by positivity)] at this
  exact this

/-- `0 ≤ ‖β‖_{H3}` for the literal real-1-form `H3` norm, proved in this light context. -/
theorem realSmoothH3_norm_nonneg
    {J₀ : Type*} [Fintype J₀] (σ : SmoothPartitionOfUnity J₀ I M univ) (a₀ b₀ : J₀ → M)
    (ha₀ : ∀ j, tsupport (σ j) ⊆ (chartAt H (a₀ j)).source)
    (hb₀ : ∀ j, tsupport (σ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b₀ j)).baseSet)
    (β : Spin4.VariationWeitzenbock4.SmoothRealOneForm (I := I) (M := M)) :
    0 ≤ ‖MetricCotangentH3Real.realSmoothH3 Q σ a₀ b₀ ha₀ hb₀ β‖ := norm_nonneg _

end IndexTheory.Index.S03Pi2CotangentWords
#lint- only unusedArguments simpNF checkType synTaut

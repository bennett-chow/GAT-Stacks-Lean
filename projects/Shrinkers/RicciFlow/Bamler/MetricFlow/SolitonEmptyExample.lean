/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SolitonSelfSimilarity
import RicciFlow.Bamler.MetricFlow.Concentration

/-!
# The all-empty soliton boundary

The reverse direction of journal Proposition 3.43 assumes one nonempty slice. This assumption is
necessary, and it corrects the literal statement.

Definition 3.1 allows empty slices. The metric flow over `(-∞, 0)` with every slice empty:
- is a genuine metric flow;
- is `H`-concentrated for every `H`;
- carries self-similarities satisfying (a) and (b), vacuously.

It has no conjugate heat flow, so no potential flow satisfies (c)
(`not_exists_emptySolitonFlow_conjugateHeatFlow`).
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

noncomputable section

namespace Bamler

/-- The open negative half-line is a soliton time set. -/
theorem isSolitonTimes_Iio : IsSolitonTimes (Iio (0 : ℝ)) :=
  ⟨ordConnected_Iio, isLUB_Iio, fun h => lt_irrefl (0 : ℝ) h⟩

namespace MetricFlow

/-- The empty slice. -/
abbrev EmptySlice : Type := ↥(∅ : Set ℝ)

/-- The metric flow over `(-∞, 0)` with every slice empty. -/
def emptySolitonFlow : MetricFlow.{0} (Iio (0 : ℝ)) where
  Slice _ := EmptySlice
  metric _ := inferInstance
  complete _ := isClosed_empty.completeSpace_coe
  separable _ := inferInstance
  measurableSpace _ := inferInstance
  borelSpace _ := inferInstance
  kernel _ _ _ := Kernel.id
  markov _ _ _ := inferInstance
  kernel_refl _ := rfl
  kernel_comp _ _ _ _ _ := by simp
  gaussian_regularization _ _ _ _ _ _ _ _ := Or.inl ⟨0, fun x => x.2.elim⟩

/-- The all-empty flow is `H`-concentrated for every `H`. -/
theorem emptySolitonFlow_isHConcentrated (H : ℝ≥0) : emptySolitonFlow.IsHConcentrated H :=
  fun _ _ _ x => x.2.elim

/-- The all-empty flow carries self-similarities satisfying (a) and (b). -/
def emptySelfSimilarity : SelfSimilarity isSolitonTimes_Iio emptySolitonFlow where
  iso _ _ _ :=
    { slice := fun _ => IsometryEquiv.mk' (fun z => z.val.2.elim) (fun w => w.2.elim)
        (fun w => w.2.elim) (fun z => z.val.2.elim)
      map_kernel := fun _ _ _ x => x.val.2.elim }
  comp _ _ _ _ _ _ _ x := x.2.elim

/-- The all-empty flow has no conjugate heat flow. -/
theorem isEmpty_emptySolitonFlow_conjugateHeatFlow :
    IsEmpty emptySolitonFlow.ConjugateHeatFlow :=
  ⟨fun μ => by
    obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure
      (μ.probability ⟨-1, by norm_num⟩ : Measure (emptySolitonFlow.Slice ⟨-1, by norm_num⟩))
    exact x.2.elim⟩

/-- **The nonempty-slice assumption is necessary**: the all-empty flow satisfies every other
hypothesis of the reverse direction, but no conjugate heat flow satisfies (c). -/
theorem not_exists_emptySolitonFlow_conjugateHeatFlow :
    ¬ ∃ μ : emptySolitonFlow.ConjugateHeatFlow,
      ∀ (c : ℝ≥0) (hc0 : 0 < c) (hc1 : c ≤ 1) (t : Iio (0 : ℝ)),
        (μ.probability t : Measure (emptySolitonFlow.Slice t)).map
            (emptySelfSimilarity.psi c hc0 hc1 t) =
          μ.probability (isSolitonTimes_Iio.scaledTime c hc0 hc1 t) := by
  rintro ⟨μ, -⟩
  exact isEmpty_emptySolitonFlow_conjugateHeatFlow.false μ

end MetricFlow

end Bamler

/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import InteriorSequenceInputs

/-! # Retaining the very same smoothing sequence in the scalar step -/

open Set Filter Real MeasureTheory MeasureTheory.RegularMassChart
open scoped Topology ContDiff ComplexOrder

namespace MMPCheck.Projective

variable {X Y Λ : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] {d : ℕ}

variable [BorelSpace X] [SigmaCompactSpace X] [CompactSpace Y] [T2Space Y] [BorelSpace Y]

/-- Retain the selected jet patches until uniqueness has identified the
continuous extension with the actual grid solution. -/
theorem interior_selection (C : RegularMassChart X Y d) (D : Λ → LeviMean Y)
    (τ μ : Measure X) [μ.IsOpenPosMeasure] (t : ℝ) (v : Y → ℝ) (V : ℕ → Y → ℝ) :
    InteriorSelection C D τ μ t v V := by
  rintro ⟨charts, J, A, mass, θ, K, L, a, b, F, reg, localExt, cont, vol, mf, ref, est,
    values, margins, law⟩
  refine ⟨⟨charts, J, A, mass, θ, V, K, L, a, b, F, reg, localExt, cont, vol, mf, ref, est,
    values, margins, law⟩, ?_⟩
  intro E _ _ _ P m model ht cv u sol
  have ci := model.inducing.continuous
  have ext := ExtendsRegularMetrics.of_local ⟨model.inducing, model.dense⟩ ci.measurable
    (measurable_regular_image ci) charts reg localExt a b
  obtain ⟨l, z, strict, lim, patches⟩ :=
    select_regular_limit (isSigmaCompact_range ci).isLindelof est
  have bounds := regular_limit_bounds lim values
  have p := patches z (fun _ _ => rfl)
  have seq := law.subsequence strict
  obtain ⟨w, adm, eq, mw, le, null, volume⟩ := ext (z ∘ C.inclusion)
    (fun x => bounds _ (mem_range_self x))
    (fun x => (p x).regular 0 (interior_subset (p x).inside))
    (fun x => (seq.regular p x).1)
  have same : EqOn w z (range C.inclusion) := by
    rintro _ ⟨x, rfl⟩
    exact congrFun eq x
  rw [← eq] at volume
  obtain ⟨q, lo⟩ := (isCompact_univ.image cv).bddBelow
  have pw := patches w same
  obtain ⟨_, _, hlim⟩ := HasResolutionLimit.of_chart_bounds cont adm vol ci.measurable mw
    cv.measurable (fun y => sub_le_sub (le y) (lo (mem_image_of_mem v (mem_univ y)))) ht
    null volume pw (margins.subsequence strict) mf ref seq
  have mv := (cv.comp ci).measurable
  have iden := sol.unique (hlim.solve model mv) model.disks.moments.fixed ht mv
  rw [iden]
  exact ⟨hlim.regular.1, l, strict, fun x _ h => (pw x).metric (h.comp strict.tendsto_atTop)⟩

end MMPCheck.Projective

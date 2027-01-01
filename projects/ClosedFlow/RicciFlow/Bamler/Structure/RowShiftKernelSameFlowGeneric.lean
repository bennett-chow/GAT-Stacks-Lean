/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.TangentFlowFullWindow
import RicciFlow.MeasureTheory.WassersteinOne.AmbientOptimalCoupling

/-! # `𝔽`-distance of two pairs embedded slice by slice into common spaces

Journal Lemma 5.14 in the form used for `Lem_slight_timeshift` (Bamler III,
arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, first display l.7384): if at every time `τ` of a window
`W` both pairs embed isometrically into one metric space `Z_τ`, the embedded kernels of two
points are at transport distance at most the distance of the embedded points, and the embedded
distinguished probabilities are at transport distance at most `e`, then `d_𝔽 ≤ e` over `W` with
no exceptional time (`fDistanceOn_le_of_slice_embeddings`).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory MeasureTheory.ProbabilityMeasure
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped NNReal ENNReal

universe u v

namespace RicciFlow.Bamler.Structure

/-- **Slice-wise common embeddings bound the `𝔽`-distance** (journal Lemma 5.14, with the kernel
contraction of `Lem_slight_timeshift`). Let both pairs be defined on `W`, and embed the slices of
both at time `τ ∈ W` isometrically into one metric space `Z_τ`. Assume that for `s ≤ τ` in `W`
the embedded backward kernels of `x` and `z` are at transport distance at most the distance of
the embedded points, and that the embedded distinguished probabilities are at transport distance
at most `e` at every `τ ∈ W`. Then the `𝔽`-distance over `W` is at most `e`.
*Proof:* for every `r > e`, the correspondence with ambient slices `Z_τ` and an optimal coupling
of the distinguished probabilities at each terminal time is an admissible comparison with empty
exceptional set: the kernel transport cost is at most the coupling cost, which is the embedded
transport distance `≤ e`. -/
theorem fDistanceOn_le_of_slice_embeddings {K₁ K₂ W : Set ℝ} (P : MetricFlowPair.{u} K₁)
    (Q : MetricFlowPair.{u} K₂) (h₁ : W ⊆ P.times) (h₂ : W ⊆ Q.times)
    (Z : W → Type v) [∀ τ, MetricSpace (Z τ)] [mZ : ∀ τ, MeasurableSpace (Z τ)]
    [∀ τ, BorelSpace (Z τ)]
    (eP : ∀ τ : W, P.flow.Slice ⟨τ, h₁ τ.2⟩ → Z τ)
    (eQ : ∀ τ : W, Q.flow.Slice ⟨τ, h₂ τ.2⟩ → Z τ)
    (hP : ∀ τ, Isometry (eP τ)) (hQ : ∀ τ, Isometry (eQ τ))
    (hker : ∀ (s τ : W) (hst : s ≤ τ) (x : P.flow.Slice ⟨τ, h₁ τ.2⟩)
        (z : Q.flow.Slice ⟨τ, h₂ τ.2⟩),
      wassersteinOnePrimal
          ((P.flow.kernelProbability ⟨s, h₁ s.2⟩ ⟨τ, h₁ τ.2⟩ hst x).map (eP s))
          ((Q.flow.kernelProbability ⟨s, h₂ s.2⟩ ⟨τ, h₂ τ.2⟩ hst z).map (eQ s)) ≤
        edist (eP τ x) (eQ τ z))
    {e : ℝ≥0∞}
    (hprob : ∀ τ : W, wassersteinOnePrimal
        ((P.conjugate.probability ⟨τ, h₁ τ.2⟩).map (eP τ))
        ((Q.conjugate.probability ⟨τ, h₂ τ.2⟩).map (eQ τ)) ≤ e) :
    fDistanceOn P Q W ∅ ≤ e := by
  have hB : mZ = fun τ => borel (Z τ) := funext fun τ => BorelSpace.measurable_eq
  subst hB
  let : ∀ τ, MeasurableSpace (Z τ) := fun τ => borel (Z τ)
  have : ∀ τ, BorelSpace (Z τ) := fun _ => ⟨rfl⟩
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ he => ?_
  set r : ℝ := e.toReal + δ with hr_def
  have hr : 0 < r := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg (by exact_mod_cast hδ)
  have hre : e + δ = ENNReal.ofReal r := by
    rw [hr_def, ENNReal.ofReal_add ENNReal.toReal_nonneg δ.coe_nonneg,
      ENNReal.ofReal_toReal he.ne, ENNReal.ofReal_coe_nnreal]
  have her : e ≤ ENNReal.ofReal r := hre ▸ le_self_add
  let C : Correspondence.{u, v} (boolFlows P.flow Q.flow) W :=
    { Space := Z
      metric := inferInstance
      times := fun _ => W
      subset_domain := fun b => by cases b; exacts [h₁, h₂]
      subset_ambient := fun _ => subset_rfl
      embedding := fun b => by cases b; exacts [eP, eQ]
      isometry_embedding := fun b => by cases b; exacts [hP, hQ] }
  choose q hq hcost using fun τ : W =>
    exists_isCoupling_lintegral_edist_eq_of_isometry
      (P.conjugate.probability ⟨τ, h₁ τ.2⟩) (Q.conjugate.probability ⟨τ, h₂ τ.2⟩) (hP τ) (hQ τ)
  let B : C.AdmissibleComparison false true P.conjugate Q.conjugate ∅ r :=
    { positive := hr
      exceptional := ∅
      measurable_exceptional := nullMeasurableSet_empty
      exceptional_subset := empty_subset _
      retained := empty_subset _
      defined := fun τ hτ => ⟨hτ.1, hτ.1⟩
      coupling := fun τ => q ⟨τ, τ.2.1⟩
      isCoupling := fun τ => hq ⟨τ, τ.2.1⟩
      volume_le := by simp
      kernel_cost_le := fun s τ hst =>
        calc _ ≤ ∫⁻ p, edist (eP ⟨τ, τ.2.1⟩ p.1) (eQ ⟨τ, τ.2.1⟩ p.2) ∂(q ⟨τ, τ.2.1⟩) :=
              lintegral_mono fun p => hker ⟨s, s.2.1⟩ ⟨τ, τ.2.1⟩ hst p.1 p.2
          _ = _ := hcost _
          _ ≤ e := hprob _
          _ ≤ _ := her }
  exact (fDistanceOn_le_of_comparison C B).trans_eq hre.symm

end RicciFlow.Bamler.Structure

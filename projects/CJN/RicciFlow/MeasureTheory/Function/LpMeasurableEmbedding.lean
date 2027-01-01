/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Lp transport along measurable embeddings

A measure-preserving measurable embedding identifies the target Lp space with
its source Lp space. The inverse is realized by extending representatives by
zero outside the image; the target measure is concentrated on that image.
-/

noncomputable section
open MeasureTheory Function
open scoped ENNReal
namespace MeasurableEmbedding
variable {A B E 𝕜 : Type*} [MeasurableSpace A] [MeasurableSpace B]
  [NormedAddCommGroup E] [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]
  {μ : Measure A} {ν : Measure B} {p : ℝ≥0∞} {f : A → B}

/-- Pullback along a measure-preserving measurable embedding is surjective on Lp. -/
theorem compMeasurePreserving_surjective (hf : MeasurableEmbedding f)
    (hm : MeasurePreserving f μ ν) :
    Function.Surjective (Lp.compMeasurePreserving (E := E) (p := p) f hm) := by
  intro u
  let F := Function.extend f u (0 : B → E)
  have hcomp : F ∘ f = u := funext fun x => hf.injective.extend_apply u 0 x
  have hF : MemLp F p ν := by
    rw [← hm.map_eq]
    apply hf.memLp_map_measure_iff.mpr
    rw [hcomp]
    exact Lp.memLp u
  refine ⟨hF.toLp F, ?_⟩
  rw [Lp.toLp_compMeasurePreserving]
  apply Lp.ext
  exact (MemLp.coeFn_toLp _).trans (Filter.Eventually.of_forall fun x => congrFun hcomp x)

/-- The Lp isometry equivalence induced by a measure-preserving measurable embedding. -/
def lpEquiv [Fact (1 ≤ p)] (hf : MeasurableEmbedding f)
    (hm : MeasurePreserving f μ ν) : Lp E p ν ≃ₗᵢ[𝕜] Lp E p μ :=
  LinearIsometryEquiv.ofSurjective (Lp.compMeasurePreservingₗᵢ 𝕜 f hm)
    (hf.compMeasurePreserving_surjective hm)

/-- The forward equivalence is composition with the embedding, almost everywhere. -/
theorem coeFn_lpEquiv [Fact (1 ≤ p)] (hf : MeasurableEmbedding f)
    (hm : MeasurePreserving f μ ν) (u : Lp E p ν) :
    (hf.lpEquiv (𝕜 := 𝕜) hm u : A → E) =ᵐ[μ] u ∘ f :=
  Lp.coeFn_compMeasurePreserving u hm

/-- The inverse equivalence is zero extension along the embedding, almost everywhere. -/
theorem coeFn_lpEquiv_symm [Fact (1 ≤ p)] (hf : MeasurableEmbedding f)
    (hm : MeasurePreserving f μ ν) (u : Lp E p μ) :
    ((hf.lpEquiv (𝕜 := 𝕜) hm).symm u : B → E) =ᵐ[ν]
      Function.extend f u (0 : B → E) := by
  let e := hf.lpEquiv (𝕜 := 𝕜) (E := E) (p := p) hm
  have hco := hf.coeFn_lpEquiv (𝕜 := 𝕜) hm (e.symm u)
  change (e (e.symm u) : A → E) =ᵐ[μ] (e.symm u : B → E) ∘ f at hco
  rw [e.apply_symm_apply] at hco
  have hmap : (e.symm u : B → E) =ᵐ[Measure.map f μ] Function.extend f u (0 : B → E) := by
    apply hf.ae_map_iff.mpr
    filter_upwards [hco] with x hx
    exact hx.symm.trans (hf.injective.extend_apply u 0 x).symm
  simpa only [hm.map_eq] using hmap
end MeasurableEmbedding

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.MetricFlow.Basic
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Analysis.Normed.Lp.ProdLp

/-! # Completing a genuine ambient metric product chart

The input is an isometry for the ambient slice distance, with dense image.
A local Riemannian product chart alone does not imply this hypothesis.
The completion changes only the factor; the real coordinate is preserved
at every original product point. No transition-kernel identity is used here.
-/
noncomputable section
open Set Function UniformSpace Bamler
universe u v
namespace RicciFlow.VolumeDichotomy

private def closedLineDenseCompletionEquiv
    {A : Type u} {B : Type v} [MetricSpace A] [MetricSpace B] [CompleteSpace B]
    (f : A → B) (hf : Isometry f) (hd : DenseRange f) : Completion A ≃ᵢ B := by
  let F : Completion A → B := Completion.extension f
  have hF : Isometry F := hf.completion_extension
  have hs : Surjective F := by
    have hsub : range f ⊆ range F := by
      rintro _ ⟨x,rfl⟩
      exact ⟨(x : Completion A), Completion.extension_coe hf.uniformContinuous x⟩
    intro y
    exact closure_minimal hsub hF.isUniformInducing.isComplete_range.isClosed
      (hd.closure_range ▸ mem_univ y)
  exact
    { toEquiv := Equiv.ofBijective F ⟨hF.injective,hs⟩
      isometry_toFun := hF }

private theorem closedLineDenseCompletionEquiv_coe
    {A : Type u} {B : Type v} [MetricSpace A] [MetricSpace B] [CompleteSpace B]
    (f : A → B) (hf : Isometry f) (hd : DenseRange f) (x : A) :
    closedLineDenseCompletionEquiv f hf hd (x : Completion A) = f x :=
  Completion.extension_coe hf.uniformContinuous x

/-- The canonical inclusion completes the factor and leaves the real coordinate alone. -/
def closedLineProductCompletionInclusion (D : Type u) [MetricSpace D] :
    WithLp 2 (D × ℝ) → WithLp 2 (Completion D × ℝ) :=
  WithLp.map 2 (Prod.map ((↑) : D → Completion D) id)

theorem closedLineProductCompletionInclusion_isometry
    (D : Type u) [MetricSpace D] : Isometry (closedLineProductCompletionInclusion D) :=
  Completion.coe_isometry.withLpProdMap 2 isometry_id

theorem closedLineProductCompletionInclusion_denseRange
    (D : Type u) [MetricSpace D] : DenseRange (closedLineProductCompletionInclusion D) := by
  have hp : DenseRange (Prod.map ((↑) : D → Completion D) (id : ℝ → ℝ)) :=
    Completion.denseRange_coe.prodMap (surjective_id.denseRange)
  have hpre : DenseRange
      ((Prod.map ((↑) : D → Completion D) (id : ℝ → ℝ)) ∘
        (WithLp.homeomorphProd 2 D ℝ)) :=
    hp.comp (WithLp.homeomorphProd 2 D ℝ).surjective.denseRange
      (Continuous.prodMap (Completion.coe_isometry (α := D)).continuous continuous_id)
  exact ((WithLp.homeomorphProd 2 (Completion D) ℝ).symm.surjective.denseRange.comp
    hpre (WithLp.homeomorphProd 2 (Completion D) ℝ).symm.continuous)

/-- An actual dense ambient product isometry extends to the entire slice,
with factor exactly the metric completion of the supplied original factor. -/
def closedLineSpatialCompletionIsometry
    {D : Type u} {Y : Type v} [MetricSpace D] [MetricSpace Y] [CompleteSpace Y]
    (f : WithLp 2 (D × ℝ) → Y) (hf : Isometry f) (hd : DenseRange f) :
    WithLp 2 (Completion D × ℝ) ≃ᵢ Y :=
  (closedLineDenseCompletionEquiv (closedLineProductCompletionInclusion D)
    (closedLineProductCompletionInclusion_isometry D)
    (closedLineProductCompletionInclusion_denseRange D)).symm.trans
      (closedLineDenseCompletionEquiv f hf hd)

/-- Agreement holds at every original product point, including its literal real coordinate. -/
theorem closedLineSpatialCompletionIsometry_apply
    {D : Type u} {Y : Type v} [MetricSpace D] [MetricSpace Y] [CompleteSpace Y]
    (f : WithLp 2 (D × ℝ) → Y) (hf : Isometry f) (hd : DenseRange f)
    (x : D) (z : ℝ) :
    closedLineSpatialCompletionIsometry f hf hd
      (WithLp.toLp 2 ((x : Completion D),z)) = f (WithLp.toLp 2 (x,z)) := by
  let j := closedLineProductCompletionInclusion D
  let hj := closedLineProductCompletionInclusion_isometry D
  let dj := closedLineProductCompletionInclusion_denseRange D
  let E := closedLineDenseCompletionEquiv j hj dj
  have hE : E ((WithLp.toLp 2 (x,z) : WithLp 2 (D × ℝ)) :
      Completion (WithLp 2 (D × ℝ))) = WithLp.toLp 2 ((x : Completion D),z) :=
    closedLineDenseCompletionEquiv_coe j hj dj _
  change closedLineDenseCompletionEquiv f hf hd (E.symm _) = _
  rw [← hE,E.symm_apply_apply,closedLineDenseCompletionEquiv_coe]

/-- Slice-wise form for the same native flow and the same prescribed chart maps. -/
def closedLineSpatialCompletionSliceIsometry
    {I : Set ℝ} (P : MetricFlow.{u} I) (D : I → Type u) [∀ t, MetricSpace (D t)]
    (f : ∀ t, WithLp 2 (D t × ℝ) → P.Slice t)
    (hf : ∀ t, Isometry (f t)) (hd : ∀ t, DenseRange (f t)) (t : I) :
    WithLp 2 (Completion (D t) × ℝ) ≃ᵢ P.Slice t :=
  closedLineSpatialCompletionIsometry (f t) (hf t) (hd t)

@[simp] theorem closedLineSpatialCompletionSliceIsometry_apply
    {I : Set ℝ} (P : MetricFlow.{u} I) (D : I → Type u) [∀ t, MetricSpace (D t)]
    (f : ∀ t, WithLp 2 (D t × ℝ) → P.Slice t)
    (hf : ∀ t, Isometry (f t)) (hd : ∀ t, DenseRange (f t))
    (t : I) (x : D t) (z : ℝ) :
    closedLineSpatialCompletionSliceIsometry P D f hf hd t
      (WithLp.toLp 2 ((x : Completion (D t)),z)) = f t (WithLp.toLp 2 (x,z)) :=
  closedLineSpatialCompletionIsometry_apply (f t) (hf t) (hd t) x z

end RicciFlow.VolumeDichotomy

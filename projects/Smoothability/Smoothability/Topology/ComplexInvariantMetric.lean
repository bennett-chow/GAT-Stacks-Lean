/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
public import TauCeti.Geometry.Manifold.VectorBundle.Hom

/-! # Smooth metrics invariant under a bundle complex structure -/

public section
noncomputable section

open Bundle Set Bornology
open scoped Manifold ContDiff

namespace Smoothability

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [T2Space B] [IsManifold IB ∞ B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, TopologicalSpace (E x)] [∀ x, IsTopologicalAddGroup (E x)]
  [∀ x, ContinuousSMul ℝ (E x)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℝ F E] [ContMDiffVectorBundle ∞ F E IB]

/-- Averaging a positive metric with its pullback by a smooth endomorphism remains positive. -/
@[expose] def smoothMetricAverage (g : ContMDiffRiemannianMetric IB ∞ F E)
    (J : ∀ x, E x →L[ℝ] E x)
    (hJ : ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x => TotalSpace.mk' (F →L[ℝ] F) x (J x))) :
    ContMDiffRiemannianMetric IB ∞ F E where
  inner x := g.inner x + (ContinuousLinearMap.precomp ℝ (J x)).comp ((g.inner x).comp (J x))
  symm x v w := by
    change g.inner x v w + g.inner x (J x v) (J x w) =
      g.inner x w v + g.inner x (J x w) (J x v)
    rw [g.symm x v w, g.symm x (J x v) (J x w)]
  pos x v hv := by
    change 0 < g.inner x v v + g.inner x (J x v) (J x v)
    have hnonneg : 0 ≤ g.inner x (J x v) (J x v) := by
      by_cases h : J x v = 0
      · simp [h]
      · exact (g.pos x _ h).le
    exact add_pos_of_pos_of_nonneg (g.pos x v hv) hnonneg
  isVonNBounded x := (g.isVonNBounded x).subset (by
    intro v hv
    change g.inner x v v + g.inner x (J x v) (J x v) < 1 at hv
    change g.inner x v v < 1
    have hnonneg : 0 ≤ g.inner x (J x v) (J x v) := by
      by_cases h : J x v = 0
      · simp [h]
      · exact (g.pos x _ h).le
    linarith)
  contMDiff := by
    apply (TauCeti.Manifold.contMDiff_hom_iff _).mpr
    intro s hs
    apply (TauCeti.Manifold.contMDiff_hom_iff _).mpr
    intro t ht
    exact (g.contMDiff.clm_bundle_apply₂ hs ht).add_section
      (g.contMDiff.clm_bundle_apply₂ (hJ.clm_bundle_apply hs) (hJ.clm_bundle_apply ht))

/-- The constructed metric has exactly the sum-of-pullbacks formula. -/
theorem smoothMetricAverage_apply (g : ContMDiffRiemannianMetric IB ∞ F E)
    (J : ∀ x, E x →L[ℝ] E x)
    (hJ : ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x => TotalSpace.mk' (F →L[ℝ] F) x (J x))) (x : B) (v w : E x) :
    (smoothMetricAverage g J hJ).inner x v w =
      g.inner x v w + g.inner x (J x v) (J x w) := rfl

/-- When the original endomorphism squares to minus identity, the metric is invariant under it. -/
theorem smoothMetricAverage_invariant (g : ContMDiffRiemannianMetric IB ∞ F E)
    (J : ∀ x, E x →L[ℝ] E x)
    (hJ : ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x => TotalSpace.mk' (F →L[ℝ] F) x (J x)))
    (hJJ : ∀ x v, J x (J x v) = -v) (x : B) (v w : E x) :
    (smoothMetricAverage g J hJ).inner x (J x v) (J x w) =
      (smoothMetricAverage g J hJ).inner x v w := by
  simp only [smoothMetricAverage_apply, hJJ, map_neg, neg_apply, neg_neg]
  exact add_comm _ _

end Smoothability

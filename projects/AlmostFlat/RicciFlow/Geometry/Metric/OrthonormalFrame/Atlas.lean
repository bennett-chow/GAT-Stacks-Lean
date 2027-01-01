/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted for new contributions by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.OrthonormalFrame.Smooth

/-! # Smooth orthonormal coframe atlases

Open covers of smooth coframes use the existing vector bundle and its actual
fiber inner products. Finite orthogonal transition values force local constancy.
-/

noncomputable section
open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace FiberBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  (V : M → Type*) [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  (ι : Type*)

/-- An open cover equipped with smooth orthonormal coframes. Smoothness is
expressed by the inverse images of model vectors, as in the existing frame bundle. -/
structure SmoothCoframeAtlas where
  /-- The open domain of each local coframe. -/
  domain : ι → Set M
  isOpen_domain : ∀ i, IsOpen (domain i)
  exists_mem : ∀ x, ∃ i, x ∈ domain i
  /-- Coframes are extended arbitrarily outside their domains. -/
  coframe : ι → ∀ x, V x ≃ₗᵢ[ℝ] F
  smooth : ∀ i v, ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
    (fun x => (⟨x, (coframe i x).symm v⟩ : TotalSpace F V)) (domain i)

namespace SmoothCoframeAtlas

variable {I F V ι} [FiniteDimensional ℝ F]
  [IsContMDiffRiemannianBundle I ∞ F V]
  (A : SmoothCoframeAtlas I F V ι)

/-- Coordinate changes of an atlas are locally constant on every overlap. -/
def HasLocallyConstantTransitions : Prop :=
  ∀ i j x, x ∈ A.domain i → x ∈ A.domain j →
    ∀ᶠ y in 𝓝 x, (A.coframe i y).symm.trans (A.coframe j y) =
      (A.coframe i x).symm.trans (A.coframe j x)

/-- Smoothness and membership in a finite orthogonal subgroup imply locally
constant changes of coframe. No connectedness of the overlap is required. -/
theorem hasLocallyConstantTransitions_of_finite
    (K : Subgroup (F ≃ₗᵢ[ℝ] F)) (hK : (K : Set (F ≃ₗᵢ[ℝ] F)).Finite)
    (htrans : ∀ i j x, x ∈ A.domain i → x ∈ A.domain j →
      (A.coframe i x).symm.trans (A.coframe j x) ∈ K) :
    A.HasLocallyConstantTransitions := by
  intro i j x hi hj
  let f := fun y => (A.coframe i y).symm.trans (A.coframe j y)
  have hopen := (A.isOpen_domain i).inter (A.isOpen_domain j)
  have hf : ContinuousAt f x :=
    (LinearIsometryEquiv.contMDiffOn_coframe_transition
      (A.smooth i) (A.smooth j)).continuousOn.continuousAt
      (hopen.mem_nhds ⟨hi, hj⟩)
  have hc : IsClosed ((K : Set (F ≃ₗᵢ[ℝ] F)) \ {f x}) := hK.sdiff.isClosed
  have hn : ((K : Set (F ≃ₗᵢ[ℝ] F)) \ {f x})ᶜ ∈ 𝓝 (f x) :=
    hc.isOpen_compl.mem_nhds (by simp)
  filter_upwards [hf hn, hopen.mem_nhds ⟨hi, hj⟩] with y hy hyU
  have hym : f y ∈ K := htrans i j y hyU.1 hyU.2
  change f y ∉ (K : Set (F ≃ₗᵢ[ℝ] F)) \ {f x} at hy
  by_contra h
  exact hy ⟨hym, h⟩

end SmoothCoframeAtlas

end FiberBundle

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SmoothScalarExtension
import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.Basic

/-! # The actual scalar transported through a comparison map

This is a construction from the original model scalar and partial comparison
diffeomorphism. Common compact spatial support proves joint smoothness across
the image boundary on the same time neighborhood.
-/
noncomputable section
open Set Filter Function DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace H M] [ChartedSpace H N] [IsManifold I ∞ M] [IsManifold I ∞ N]
  [T2Space N]

/-- The genuine extension of the model scalar on the comparison image. -/
def transportedScalar (Φ : PartialDiffeomorph I I M N ∞) (v : ℝ → M → ℝ) : ℝ → N → ℝ :=
  spatialZeroExtension ⟨Φ.target, Φ.open_target⟩ (fun t y => v t (Φ.symm y))

omit [IsManifold I ∞ M] [IsManifold I ∞ N] [T2Space N] in
/-- Exact model values at every point in the original comparison domain. -/
theorem transportedScalar_apply (Φ : PartialDiffeomorph I I M N ∞) (v : ℝ → M → ℝ)
    {x : M} (hx : x ∈ Φ.source) (t : ℝ) : transportedScalar Φ v t (Φ x) = v t x := by
  rw [transportedScalar, spatialZeroExtension_apply _ _ (Φ.map_source' hx)]
  exact congrArg (v t) (Φ.left_inv' hx)

omit [IsManifold I ∞ M] [IsManifold I ∞ N] [T2Space N] in
/-- The complete spatial germ inside the image is the genuine inverse pullback.
Consequently every spatial differential operator can use native locality. -/
theorem transportedScalar_eventuallyEq (Φ : PartialDiffeomorph I I M N ∞)
    (v : ℝ → M → ℝ) {y : N} (hy : y ∈ Φ.target) (t : ℝ) :
    transportedScalar Φ v t =ᶠ[𝓝 y] (v t ∘ Φ.symm) := by
  filter_upwards [Φ.open_target.mem_nhds hy] with z hz
  exact spatialZeroExtension_apply _ _ hz t

omit [IsManifold I ∞ M] [IsManifold I ∞ N] [T2Space N] in
/-- Exact ordinary time jets at the same transported spatial point. -/
theorem transportedScalar_derivWithin (Φ : PartialDiffeomorph I I M N ∞)
    (v : ℝ → M → ℝ) {x : M} (hx : x ∈ Φ.source) (S : Set ℝ) (t : ℝ) :
    derivWithin (fun s => transportedScalar Φ v s (Φ x)) S t =
      derivWithin (fun s => v s x) S t := by
  congr 1
  funext s
  exact transportedScalar_apply Φ v hx s

omit [IsManifold I ∞ M] [IsManifold I ∞ N] in
/-- Joint smoothness on the actual time neighborhood and whole closed source.
The compact support is a model input, not a supplied smooth extension. -/
theorem transportedScalar_contMDiffOn
    (Φ : PartialDiffeomorph I I M N ∞) (v : ℝ → M → ℝ) {S : Set ℝ} {C : Set M}
    (hC : IsCompact C) (hCs : C ⊆ Φ.source)
    (hv : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (uncurry v) (S ×ˢ univ))
    (hzero : ∀ t ∈ S, ∀ x, x ∉ C → v t x = 0) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (uncurry (transportedScalar Φ v)) (S ×ˢ univ) := by
  have hCim : IsCompact (Φ '' C) :=
    hC.image_of_continuousOn (Φ.contMDiffOn_toFun.continuousOn.mono hCs)
  apply spatialZeroExtension_contMDiffOn _ _ hCim.isClosed
    (fun y hy => by obtain ⟨x, hx, rfl⟩ := hy; exact Φ.map_source' (hCs hx))
  · have hm : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
        (fun p : ℝ × N => (p.1, Φ.symm p.2)) (S ×ˢ Φ.target) :=
      contMDiffOn_fst.prodMk (Φ.symm.contMDiffOn_toFun.comp contMDiffOn_snd
        (fun _ hp => hp.2))
    exact hv.comp hm (fun _ hp => ⟨hp.1, mem_univ _⟩)
  · intro t ht y hy hnot
    apply hzero t ht (Φ.symm y)
    intro hx
    exact hnot ⟨Φ.symm y, hx, Φ.right_inv' hy⟩

omit [IsManifold I ∞ M] [IsManifold I ∞ N] [T2Space N] in
/-- The transported scalar has the actual compact image support at every time
in the controlled neighborhood. -/
theorem transportedScalar_eq_zero
    (Φ : PartialDiffeomorph I I M N ∞) (v : ℝ → M → ℝ) {S : Set ℝ} {C : Set M}
    (hzero : ∀ t ∈ S, ∀ x, x ∉ C → v t x = 0)
    {t : ℝ} (ht : t ∈ S) {y : N} (hy : y ∉ Φ '' C) : transportedScalar Φ v t y = 0 := by
  apply spatialZeroExtension_eq_zero _ _ (C := Φ '' C) ?_ ht hy
  intro t ht z hz hnot
  apply hzero t ht (Φ.symm z)
  intro hx
  exact hnot ⟨Φ.symm z, hx, Φ.right_inv' hz⟩

end RicciFlow.VolumeDichotomy

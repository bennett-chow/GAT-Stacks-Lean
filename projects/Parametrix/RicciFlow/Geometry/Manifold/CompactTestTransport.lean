/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.Algebra.Support

/-! # Transport a compact smooth test by a fixed partial diffeomorphism -/
set_option autoImplicit false
noncomputable section
open Set Filter Manifold
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Manifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [T2Space N]

/-- The explicit pushforward, extended by zero outside the target, remains
smooth and compactly supported. Its support is controlled by the image under
the same map, and its values agree with the original test on the source. -/
theorem compact_smooth_test_transport
    (e : PartialDiffeomorph I J M N ∞) (f : M → ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ e.source) :
    let q := e.target.indicator (fun y => f (e.symm y))
    ContMDiff J 𝓘(ℝ, ℝ) ∞ q ∧ HasCompactSupport q ∧
      tsupport q ⊆ e '' tsupport f ∧
      (∀ x ∈ e.source, q (e x) = f x) ∧
      EqOn q 0 e.targetᶜ := by
  classical
  let q := e.target.indicator (fun y => f (e.symm y))
  have hK : IsCompact (e '' tsupport f) :=
    hfc.image_of_continuousOn (e.contMDiffOn_toFun.continuousOn.mono hfs)
  have htarget : e '' tsupport f ⊆ e.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.map_source (hfs hx)
  have hs : tsupport q ⊆ e '' tsupport f := by
    apply closure_minimal _ hK.isClosed
    intro y hy
    have hqy : q y ≠ 0 := hy
    have hyt : y ∈ e.target := by
      by_contra h
      exact hqy (indicator_of_notMem h _)
    have hfy : f (e.symm y) ≠ 0 := by
      simpa only [q, indicator_of_mem hyt] using hqy
    exact ⟨e.symm y, subset_closure hfy, e.right_inv hyt⟩
  have hqd : ContMDiff J 𝓘(ℝ, ℝ) ∞ q := by
    intro y
    by_cases hyt : y ∈ e.target
    · have hd := (hf (e.symm y)).comp y
        ((e.contMDiffOn_invFun y hyt).contMDiffAt (e.open_target.mem_nhds hyt))
      apply hd.congr_of_eventuallyEq
      filter_upwards [e.open_target.mem_nhds hyt] with z hz
      exact indicator_of_mem hz _
    · have hyK : y ∉ e '' tsupport f := fun h => hyt (htarget h)
      have hz : q =ᶠ[𝓝 y] 0 := by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hyK] with z hz
        exact image_eq_zero_of_notMem_tsupport (fun h => hz (hs h))
      exact contMDiffAt_const.congr_of_eventuallyEq hz
  refine ⟨hqd, hK.of_isClosed_subset isClosed_closure hs, hs, ?_, ?_⟩
  · intro x hx
    rw [indicator_of_mem (e.map_source hx)]
    exact congrArg f (e.left_inv hx)
  · intro y hy
    exact indicator_of_notMem hy _

end RicciFlow.Geometry.Manifold

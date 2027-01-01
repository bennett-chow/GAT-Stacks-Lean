/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitFiberTubeChildren
import DifferentialGeometry.Geometry.Operator.Pullback

/-! # The chart identities on the slice manifold

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, line 7131 (`eq_y_infty_identities`) read
on the slice `ℛ_t`; journal Theorem 9.12(a). We prove the frozen generic
`SliceSplitIdentitiesStatement` (child 7a-3(i-a) of `CentredLimitFiberTubeChildren.lean`).

Every slice point `z` is `ι_φ(a)` for the chart `φ` chosen at `z`, with `t ∈ φ.openTimes`
(hence `t` interior) and `dim φ = n`. The slice map `ι_φ` is a local diffeomorphism
(`isLocalDiffeomorph_toSliceManifold`) along which the slice metric pulls back to `g'_{φ,t}`
(`localPullMetric_sliceMetric`), and `(f ∘ val) ∘ ι_φ = f ∘ φ(·, t)` definitionally. Gradients
and Hessians are natural under such local isometries (`gradientFun_localPull`,
`hessFun_localPull`), so the chart identities transfer to the slice metric at `z`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature (vec2)
open DifferentialGeometry.Geometry.Connection (hessTensorAt hessTensorAt_apply)
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle
open Bamler Bamler.MetricFlow
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.Bamler.Structure

namespace SliceSplitIdentities

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

/-- **Gradient pairings are natural under local isometries**: along a local diffeomorphism
`Φ : M → N`, the pairing of the gradients of `u ∘ Φ` and `v ∘ Φ` for `Φ^* g` at `x` is the
pairing of the gradients of `u` and `v` for `g` at `Φ x`. -/
theorem inner_gradientFun_localPull (g : SmoothRiemannianMetric J N) (Φ : M → N)
    (hΦ : IsLocalDiffeomorph I J ∞ Φ) (u v : N → ℝ) (x : M)
    (hu : MDifferentiableAt J 𝓘(ℝ, ℝ) u (Φ x)) (hv : MDifferentiableAt J 𝓘(ℝ, ℝ) v (Φ x)) :
    (localPullMetric g Φ hΦ).inner x (gradientFun (localPullMetric g Φ hΦ) (u ∘ Φ) x)
      (gradientFun (localPullMetric g Φ hΦ) (v ∘ Φ) x) =
        g.inner (Φ x) (gradientFun g u (Φ x)) (gradientFun g v (Φ x)) := by
  rw [gradientFun_localPull g Φ hΦ u x hu, gradientFun_localPull g Φ hΦ v x hv,
    localPullMetric_inner, ← hΦ.mfderivToContinuousLinearEquiv_coe (by simp)]
  simp

/-- **Vanishing Hessians descend along local isometries**: if `u` is smooth on `N` and the
Hessian of `u ∘ Φ` for `Φ^* g` vanishes at `x`, the Hessian of `u` for `g` vanishes at `Φ x`
(`DΦ(x)` is onto). -/
theorem hessFun_eq_zero_of_localPull [SigmaCompactSpace M] [I.Boundaryless] [SigmaCompactSpace N]
    [T2Space N] [J.Boundaryless] (g : SmoothRiemannianMetric J N) (Φ : M → N)
    (hΦ : IsLocalDiffeomorph I J ∞ Φ) (u : N → ℝ) (hu : ContMDiff J 𝓘(ℝ, ℝ) ∞ u) (x : M)
    (h : ∀ v w, hessFun (localPullMetric g Φ hΦ) (u ∘ Φ) x v w = 0)
    (v w : TangentSpace J (Φ x)) : hessFun g u (Φ x) v w = 0 := by
  have h2 := hessFun_localPull g Φ hΦ ⟨u, hu⟩ x
    ((hΦ.mfderivToContinuousLinearEquiv (by simp) x).symm v)
    ((hΦ.mfderivToContinuousLinearEquiv (by simp) x).symm w)
  rw [← hΦ.mfderivToContinuousLinearEquiv_coe (by simp)] at h2
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] at h2
  exact h2.symm.trans (h _ _)

end Generic

/-- The Hessian tensor vanishes at `x` if and only if the Hessian bilinear form does. -/
theorem hessTensorAt_eq_zero_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M] (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) (x : M) :
    hessTensorAt g f x = 0 ↔ ∀ v w, hessFun g f x v w = 0 := by
  constructor
  · intro h v w
    rw [← hessTensorAt_apply, h, Tensor0SSpace.zero_apply]
  · intro h
    ext V
    have hv : vec2 (I := I) (V 0) (V 1) = V := by
      ext i
      fin_cases i <;> simp [vec2]
    rw [← hv, hessTensorAt_apply, Tensor0SSpace.zero_apply]
    exact h _ _

end SliceSplitIdentities

open SliceSplitIdentities in
/-- **Child 7a-3(i-a): the chart identities on the slice manifold.** If `f ∘ c(·, t)` is smooth
with orthonormal gradients and vanishing Hessians for `g'_{c,t}` on every regular chart `c` of
dimension `n` with `t` an interior chart time, then `f ∘ val` has orthonormal gradients and
vanishing Hessians for the slice metric `SliceManifold.metric F t n`. -/
theorem sliceSplitIdentities : SliceSplitIdentitiesStatement.{u} := by
  intro I F hI hIn t n k _ hIt f hid hsm
  have := SliceManifold.sigmaCompactSpace (F := F) (t := t) (n := n) hI hIn
  have hn0 : n ≠ 0 := by
    have h := NeZero.ne (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))
    simpa using h
  -- smoothness of `f ∘ val` on the slice manifold
  have hu : ∀ a, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun z' : SliceManifold F t n => f a ((z' : F.regularPart) : F.SpaceTime)) := fun a =>
    contMDiff_sliceManifold_of_charts F hIt (f a) fun c hc hint hcd => hsm c hc hint hcd a
  -- every slice point is a chart point of its chosen chart
  have hpt : ∀ z : SliceManifold F t n, ∃ (φ : F.RegularChart) (ht : t ∈ φ.openTimes)
      (hn : φ.dim = n) (q : φ.Carrier), φ.toSliceManifold ht hn q = z := fun z =>
    ⟨_, _, _, _, z.toSliceManifold_pointAt⟩
  have hint : ∀ φ : F.RegularChart, t ∈ φ.openTimes → t ∈ interior φ.times := by
    intro φ ht
    rw [mem_interior_iff_mem_nhds, ← nhdsWithin_eq_nhds.2 hIt]
    exact ht.2
  -- `(f ∘ val) ∘ ι_φ` is `f ∘ φ(·, t)`
  have hcomp : ∀ (φ : F.RegularChart) (ht : t ∈ φ.openTimes) (hn : φ.dim = n) (c : Fin k),
      (fun z' : SliceManifold F t n => f c ((z' : F.regularPart) : F.SpaceTime)) ∘
        φ.toSliceManifold ht hn = fun q' => f c (φ.toSpaceTime (q', ⟨t, ht.1⟩)) :=
    fun _ _ _ _ => rfl
  refine ⟨fun a b z => ?_, fun a z => ?_⟩
  · obtain ⟨φ, ht, hn, q, rfl⟩ := hpt z
    have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin φ.dim))) := ⟨by simpa [hn] using hn0⟩
    have h1 := (hid φ ht.1 (hint φ ht) hn).1 a b q
    rw [← hcomp φ ht hn a, ← hcomp φ ht hn b, ← φ.localPullMetric_sliceMetric ht hn] at h1
    rw [← h1]
    exact (inner_gradientFun_localPull _ _ (φ.isLocalDiffeomorph_toSliceManifold ht hn) _ _ q
      ((hu a).mdifferentiableAt (by simp)) ((hu b).mdifferentiableAt (by simp))).symm
  · obtain ⟨φ, ht, hn, q, rfl⟩ := hpt z
    have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin φ.dim))) := ⟨by simpa [hn] using hn0⟩
    have h0 := (hessTensorAt_eq_zero_iff _ _ _).1 ((hid φ ht.1 (hint φ ht) hn).2 a q)
    rw [← hcomp φ ht hn a, ← φ.localPullMetric_sliceMetric ht hn] at h0
    exact (hessTensorAt_eq_zero_iff _ _ _).2
      (hessFun_eq_zero_of_localPull _ _ (φ.isLocalDiffeomorph_toSliceManifold ht hn) _ (hu a) q h0)

end RicciFlow.Bamler.Structure

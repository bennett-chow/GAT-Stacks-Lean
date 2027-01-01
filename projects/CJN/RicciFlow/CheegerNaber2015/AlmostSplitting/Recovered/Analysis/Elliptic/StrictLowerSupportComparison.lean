/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.DistanceCutoffViscosity
import Mathlib.Topology.Order.Compact

/-! Compact comparison using genuine smooth lower supports. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Strict lower Laplacian supports and boundary order imply comparison on a
compact domain. The smooth comparison function is required only on the open interior. -/
theorem le_on_compact_of_strict_laplacian_lower_supports
    (g : SmoothRiemannianMetric I M) {K U : Set M} (hK : IsCompact K)
    (hU : IsOpen U) (hUK : U ⊆ K) {u v : M → ℝ}
    (hu : ContinuousOn u K) (hv : ContinuousOn v K)
    (hvs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ v U)
    (hboundary : ∀ x ∈ K \ U, u x ≤ v x)
    (hsupport : ∀ x ∈ U, ∃ ψ : M → ℝ,
      ContMDiffAt I 𝓘(ℝ, ℝ) ∞ ψ x ∧ ψ x = u x ∧
        (∀ᶠ y in 𝓝 x, ψ y ≤ u y) ∧
        laplacian (LeviCivita g) g v x < laplacian (LeviCivita g) g ψ x) :
    ∀ x ∈ K, u x ≤ v x := by
  intro x hx
  by_contra hn
  have hxpos : 0 < u x - v x := sub_pos.mpr (lt_of_not_ge hn)
  obtain ⟨p, hpK, hpmax⟩ := hK.exists_isMaxOn ⟨x, hx⟩ (hu.sub hv)
  have hp : 0 < u p - v p := hxpos.trans_le (hpmax hx)
  have hpU : p ∈ U := by
    by_contra hnU
    exact (not_lt_of_ge (sub_nonpos.mpr (hboundary p ⟨hpK, hnU⟩))) hp
  obtain ⟨ψ, hψ, heq, hle, hstrict⟩ := hsupport p hpU
  have hvp : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ v p :=
    (hvs p hpU).contMDiffAt (hU.mem_nhds hpU)
  have hupper : ∀ᶠ y in 𝓝 p, ψ y ≤ (u p - v p) + v y := by
    filter_upwards [hle, hU.mem_nhds hpU] with y hy hyU
    have hmax : u y - v y ≤ u p - v p := hpmax (hUK hyU)
    linarith
  have hlap := laplacian_le_of_smooth_touching g hψ (contMDiffAt_const.add hvp)
    (show ψ p = (u p - v p) + v p by rw [heq]; ring) hupper
  have hnear : ∀ᶠ y in 𝓝 p, MDifferentiableAt I 𝓘(ℝ, ℝ) v y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by decide)).mp
      (hvp.of_le (by simp))).mono fun _ hy => hy.mdifferentiableAt (by simp)
  change laplacian (LeviCivita g) g ψ p ≤
    laplacian (LeviCivita g) g (fun y => (u p - v p) + v y) p at hlap
  rw [laplacian_add_const (LeviCivita g) g (u p - v p) hnear
    ((gradientFun_contMDiffAt g hvp).mdifferentiableAt (by simp))] at hlap
  exact (not_lt_of_ge hlap) hstrict
end DifferentialGeometry

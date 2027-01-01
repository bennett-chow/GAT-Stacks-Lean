/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularConvergence.EuclideanStrain
import DifferentialGeometry.Topology.Manifold.InverseFunction
import DifferentialGeometry.Geometry.Metric.Pullback.Chart

/-! Smoothness and metric control of the inverse comparison on a Euclidean region. -/
noncomputable section
open Manifold Metric Set Filter Function
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.HarmonicRadius
variable {n : ℕ}
local notation "E" => Coordinates n

theorem bijective_and_norm_le_of_strain {A : E →L[ℝ] E} {Q : E →L[ℝ] E →L[ℝ] ℝ}
    (hq : ∀ v, (1 / 2 : ℝ) ^ 2 * ‖v‖ ^ 2 ≤ Q v v)
    (h : ∀ v, |⟪A v, A v⟫_ℝ - Q v v| ≤ (1 / 16 : ℝ) * ‖v‖ * ‖v‖) :
    Bijective A ∧ ∀ v, ‖v‖ ≤ 4 * ‖A v‖ := by
  have hnorm (v : E) : ‖v‖ ≤ 4 * ‖A v‖ := by
    have h1 := (abs_le.mp (h v)).1
    rw [real_inner_self_eq_norm_sq] at h1
    by_contra! hn
    nlinarith [hq v, mul_self_lt_mul_self (by positivity : 0 ≤ 4 * ‖A v‖) hn, sq_nonneg ‖v‖]
  have hinj : Injective A := by
    intro v w hv
    have hh := hnorm (v - w)
    rw [map_sub, hv, sub_self, norm_zero, mul_zero] at hh
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hh)
  exact ⟨⟨hinj, (LinearMap.injective_iff_surjective (f := A.toLinearMap)).mp hinj⟩, hnorm⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M] [IsManifold (𝓡 n) ∞ M]

theorem isLocalDiffeomorphAt_of_surjective_param_deriv {p : M → E} {φ : E → M} {z : E}
    (hp : ContMDiff (𝓡 n) (𝓡 n) ∞ p) (hφ : ContMDiffAt (𝓡 n) (𝓡 n) ∞ φ z)
    (hs : Surjective (fderiv ℝ (p ∘ φ) z)) : IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ p (φ z) := by
  let B : E →L[ℝ] E := mfderiv (𝓡 n) (𝓡 n) p (φ z)
  have he := mfderiv_comp z (hp.contMDiffAt.mdifferentiableAt (by simp))
    (hφ.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at he
  have hsur : Surjective B := by
    intro w
    obtain ⟨v, hv⟩ := hs w
    exact ⟨mfderiv (𝓡 n) (𝓡 n) φ z v, (DFunLike.congr_fun he v).symm.trans hv⟩
  let e := (LinearEquiv.ofBijective B.toLinearMap
    ⟨LinearMap.injective_iff_surjective.mpr hsur, hsur⟩).toContinuousLinearEquiv
  exact Topology.isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv isOpen_univ
    (mem_univ _) hp.contMDiffOn ⟨e, rfl⟩

omit [IsManifold (𝓡 n) ∞ M] in
theorem contMDiffAt_inverse_of_localDiffeomorph {e : OpenPartialHomeomorph E M}
    {p : M → E} (hp : (e.symm : M → E) = p) {y : E} (hy : y ∈ e.source)
    (h : IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ p (e y)) : ContMDiffAt (𝓡 n) (𝓡 n) ∞ e y := by
  have heq (t : E) (ht : t ∈ e.source) : p (e t) = t := hp ▸ e.left_inv ht
  have hsm := h.contMDiffOn_localInverse.contMDiffAt
    (h.localInverse_open_source.mem_nhds h.localInverse_mem_source)
  rw [heq y hy] at hsm
  apply hsm.congr_of_eventuallyEq
  filter_upwards [(e.continuousAt hy).preimage_mem_nhds
    (h.localInverse.open_target.mem_nhds h.localInverse_mem_target), e.open_source.mem_nhds hy]
    with t ht hts
  exact (h.localInverse_left_inv ht).symm.trans (congrArg h.localInverse (heq t hts))

end DifferentialGeometry.HarmonicRadius

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.LocallyConstant.Basic

/-! # Gluing signed centers of Gaussian density germs on cylinder patches -/
noncomputable section
open Set Filter Topology
open scoped Topology
namespace BryantBlueprint.SphericalEnd
variable {X : Type*} [TopologicalSpace X]

/-- Compare the actual density on an ordinary open neighborhood in the
cylinder. This fixes the sign of the center using its global axial coordinate. -/
def HasAxialGaussianGerm (v : X × ℝ → ℝ) (C τ : ℝ) (x : X × ℝ) (a : ℝ) : Prop :=
  v =ᶠ[𝓝 x] fun y => C * Real.exp (-((y.2 - a) ^ 2 / (4 * τ)))

/-- An interval in the axial fiber determines the center of a nonzero Gaussian. -/
theorem HasAxialGaussianGerm.center_unique {v : X × ℝ → ℝ} {C τ a b : ℝ} (hC : C ≠ 0)
    (hτ : τ ≠ 0) {x : X × ℝ} (ha : HasAxialGaussianGerm v C τ x a)
    (hb : HasAxialGaussianGerm v C τ x b) : a = b := by
  have hc : ContinuousAt (fun z : ℝ => (x.1,z)) x.2 :=
    (continuous_const.prodMk continuous_id).continuousAt
  have heq : ∀ᶠ z : ℝ in 𝓝 x.2, (z-a)^2 = (z-b)^2 := by
    filter_upwards [hc.tendsto.eventually (ha.symm.trans hb)] with z hz
    have h := Real.exp_injective (mul_left_cancel₀ hC hz)
    exact (div_left_inj' (mul_ne_zero (by norm_num) hτ)).1 (neg_inj.mp h)
  have hx := heq.self_of_nhds
  obtain ⟨z,hz,hxz⟩ := ((heq.filter_mono (nhdsWithin_le_nhds : 𝓝[>] x.2 ≤ 𝓝 x.2)).and
    (self_mem_nhdsWithin : ∀ᶠ z : ℝ in 𝓝[>] x.2, x.2 < z)).exists
  have hp : (z-x.2) * (a-b) = 0 := by nlinarith only [hx,hz]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr hxz.ne'))

/-- Local descriptions sharing the same prefactor glue to one locally
constant center on their entire domain, possibly disconnected. -/
theorem exists_locallyConstant_center_of_gaussian_germs {v : X × ℝ → ℝ} {C τ : ℝ}
    (hC : C ≠ 0) (hτ : τ ≠ 0) (U : Set (X × ℝ))
    (hg : ∀ x : U, ∃ a, HasAxialGaussianGerm v C τ x a) :
    ∃ a : U → ℝ, IsLocallyConstant a ∧ ∀ x : U, HasAxialGaussianGerm v C τ x (a x) := by
  choose a ha using hg
  refine ⟨a,(IsLocallyConstant.iff_eventually_eq a).2 ?_,ha⟩
  intro x
  have hnear : ∀ᶠ y in 𝓝 (x : X × ℝ), HasAxialGaussianGerm v C τ y (a x) :=
    (eventually_eventually_nhds.mpr (ha x))
  filter_upwards [continuous_subtype_val.continuousAt.tendsto.eventually hnear] with y hy
  exact (ha y).center_unique hC hτ hy

end BryantBlueprint.SphericalEnd

/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted work on the two moment estimates in the regular measure normalization.
-/
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.LeftRight

/-! # A local matrix bound for a fixed projection

Positivity of the real part of the quadratic form persists uniformly on the
compact unit sphere. Hermitian symmetry makes the imaginary part zero.
-/

noncomputable section
open Filter Matrix Metric
open scoped ComplexOrder Matrix Topology

namespace MMPCheck

private theorem semidefinite_near {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ} (ha : A.PosDef) :
    ∀ᶠ B in 𝓝 A, B.IsHermitian → B.PosSemidef := by
  have hu : ∀ᶠ B in 𝓝 A, ∀ v ∈ sphere (0 : Fin m → ℂ) 1,
      0 < (star v ⬝ᵥ (B *ᵥ v)).re := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro v hv
    have hv0 : v ≠ 0 := by
      rintro rfl
      simp at hv
    have hc : Continuous (fun p : Matrix (Fin m) (Fin m) ℂ × (Fin m → ℂ) =>
        (star p.2 ⬝ᵥ (p.1 *ᵥ p.2)).re) := by fun_prop
    exact (hc.tendsto (A, v)).eventually_const_lt (ha.re_dotProduct_pos hv0)
  filter_upwards [hu] with B hB
  intro hH
  refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun v => ?_
  by_cases hv : v = 0
  · simp [hv]
  have hw := hB (NormedSpace.normalize v)
    (mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize hv))
  refine Complex.nonneg_iff.mpr ⟨?_, (hH.im_star_dotProduct_mulVec_self v).symm⟩
  rw [← NormedSpace.norm_smul_normalize v, star_smul, star_trivial, smul_dotProduct,
    mulVec_smul, dotProduct_smul, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]
  exact mul_nonneg (norm_nonneg v) (mul_nonneg (norm_nonneg v) hw.le)

/-- A continuous positive definite metric locally dominates a fixed positive
multiple of the form pulled back by any given linear map. -/
theorem metric_coercivity {X : Type*} [TopologicalSpace X] {x : X} {d m : ℕ}
    {H : X → Matrix (Fin m) (Fin m) ℂ} (ch : ContinuousAt H x)
    (hp : ∀ᶠ z in 𝓝 x, (H z).PosDef) (L : Matrix (Fin d) (Fin m) ℂ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ z in 𝓝 x, (H z - (c : ℂ) • (Lᴴ * L)).PosSemidef := by
  let B (p : ℝ × X) := H p.2 - (p.1 : ℂ) • (Lᴴ * L)
  have hs : Continuous (fun p : ℝ × X => (p.1 : ℂ) • (Lᴴ * L)) := by fun_prop
  have hb : ContinuousAt B (0, x) := ch.snd'.sub hs.continuousAt
  have h0 : (B (0, x)).PosDef := by simpa [B] using hp.self_of_nhds
  have he := hb.tendsto.eventually (semidefinite_near h0)
  rw [nhds_prod_eq] at he
  obtain ⟨c, hc, hz⟩ := he.curry.exists_gt
  refine ⟨c, hc, ?_⟩
  filter_upwards [hp, hz] with z hpz hm
  have hc' : IsSelfAdjoint (c : ℂ) := (Complex.im_eq_zero_iff_isSelfAdjoint _).mp rfl
  exact hm (hpz.isHermitian.sub ((isHermitian_conjTranspose_mul_self L).smul hc'))

end MMPCheck
end

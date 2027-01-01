/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu, Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.FCapacityPotentialEstimates

/-! # The spatial contact test for the outgoing upper barrier

Use the actual complex Hessian, volumes and real (1,1)-form order of #2176.
Only the pole coefficient may depend on the fixed positive slab.
-/

open Filter Set Manifold DifferentialGeometry DifferentialGeometry.ComplexDifferential
open FCapacityCanonicalApproximation
open scoped Manifold ContDiff Topology

namespace MMPCheck.Projective

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]

private local instance : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold

local notation "II" => 𝓘(ℝ, E)
local notation "JJ" => ComplexManifold.canonicalRealTangentJ (E := E) (M := N)

/-- At a maximum of u + δℓ the two form inequalities give
(1 − δ K) ω₁ ≤ D Θ. The determinant comparison uses complex dimension.
The number R is the density of the terminal volume against the adapted
incoming volume and W is the corresponding outgoing log density. -/
theorem outgoing_spatial_contact (ω₁ Θ : DifferentialForm II N 2) (x : N)
    {u ℓ : N → ℝ} (hu : ContMDiff II 𝓘(ℝ) ∞ u) (hl : ContMDiff II 𝓘(ℝ) ∞ ℓ)
    (hω : IsReal11 ω₁) (hΘ : IsReal11 Θ) (hp : PosAt ω₁ x) (hq : PosAt Θ x)
    {D K δ : ℝ} (hD : 0 < D) (hδ : 0 < δ) (hsmall : 0 < 1 - δ * K)
    (hback : SemiposAt (D • Θ - (ω₁ - manifoldDdc JJ u hu)) x)
    (hpole : SemiposAt (manifoldDdc JJ ℓ hl + K • ω₁) x)
    (hm : ∀ z, u z + δ * ℓ z ≤ u x + δ * ℓ x)
    {R R₀ W : ℝ} (hR : 0 ≤ R) (hbound : R ≤ R₀)
    (hvol : Real.exp W = volumeRatio ω₁ Θ x * R) :
    (1 - δ * K) ^ Module.finrank ℂ E * Real.exp W ≤ D ^ Module.finrank ℂ E * R₀ := by
  have ha := contMDiff_affine hu hl δ 0
  have hm' : IsLocalMax (fun y => u y + δ * ℓ y + 0) x :=
    Eventually.of_forall fun y => by simpa only [add_zero] using hm y
  have hh := manifoldDdc_nonpos_of_isLocalMax E N _ ha x hm'
  have hd : SemiposAt (D • Θ - (1 - δ * K) • ω₁) x := by
    intro v
    have h₁ := hback v
    have h₂ := hpole v
    have h₃ := hh v
    rw [manifoldDdc_affine_apply hu hl δ 0 ha] at h₃
    rw [form_sub_apply, form_smul_apply, form_sub_apply] at h₁
    rw [form_add_apply, form_smul_apply] at h₂
    rw [form_sub_apply, form_smul_apply, form_smul_apply]
    linarith only [h₁, mul_nonneg hδ.le h₂, h₃]
  have hv := (form_trace_volume E N _ _ Θ Θ x (isReal11_smul _ hω)
    (isReal11_smul D hΘ) hΘ hΘ (posAt_smul hsmall hp) (posAt_smul hD hq) hq).2.1 hd
  rw [(pointwise_scaling E N ω₁ Θ Θ x _ hsmall).1,
    (pointwise_scaling E N Θ Θ Θ x D hD).1,
    ((pointwise_scaling E N Θ Θ Θ x 1 one_pos).2.2 hΘ hq).1, mul_one] at hv
  rw [hvol, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hv hR).trans
    (mul_le_mul_of_nonneg_left hbound (pow_nonneg hD.le _))

/-- The determinant bound required in the spacetime maximum argument.
The estimate on the barrier form has a single factor D on the entire
interval. The loss K in the logarithmic pole estimate is local in time. -/
theorem outgoing_contact_estimate (ω₁ : ℝ → DifferentialForm II N 2)
    (Θ : DifferentialForm II N 2) (u V : ℝ → N → ℝ) (P ℓ R : N → ℝ)
    {T D R₀ : ℝ} (hD : 0 < D) (hl : ContMDiff II 𝓘(ℝ) ∞ ℓ)
    (hu : ∀ s ∈ Ioo 0 T, ContMDiff II 𝓘(ℝ) ∞ (u s))
    (hΘ : IsReal11 Θ) (hq : ∀ y, PosAt Θ y)
    (hω : ∀ s ∈ Ioo 0 T, IsReal11 (ω₁ s) ∧ ∀ y, PosAt (ω₁ s) y)
    (hR : ∀ y, 0 ≤ R y ∧ R y ≤ R₀)
    (hvol : ∀ s ∈ Ioo 0 T, ∀ y,
      Real.exp (V s y / 2 - P y) = volumeRatio (ω₁ s) Θ y * R y)
    (hback : ∀ s (hs : s ∈ Ioo 0 T), ∀ y,
      SemiposAt (D • Θ - (ω₁ s - manifoldDdc JJ (u s) (hu s hs))) y)
    (hpole : ∀ a t, 0 < a → a < t → t < T → ∃ K : ℝ,
      ∀ s ∈ Ioc a t, ∀ y, SemiposAt (manifoldDdc JJ ℓ hl + K • ω₁ s) y) :
    ∀ a t, 0 < a → a < t → t < T → ∃ K : ℝ, ∀ᶠ δ : ℝ in 𝓝[>] 0,
      ∀ s ∈ Ioc a t, ∀ y, (∀ z, u s z + δ * ℓ z ≤ u s y + δ * ℓ y) →
        (1 - δ * K) ^ Module.finrank ℂ E * Real.exp (V s y / 2 - P y) ≤
          D ^ Module.finrank ℂ E * R₀ := by
  intro a t ha hat ht
  obtain ⟨K, hK⟩ := hpole a t ha hat ht
  refine ⟨K, ?_⟩
  have pos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  have hid : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun δ => 1 - δ * K) (𝓝[>] 0) (𝓝 1) := by
    simpa only [zero_mul, sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (hid.mul_const K)
  filter_upwards [pos, hlim.eventually (lt_mem_nhds zero_lt_one)] with δ hδ hsmall
  intro s hs y hm
  have hst : s ∈ Ioo 0 T := ⟨ha.trans hs.1, hs.2.trans_lt ht⟩
  exact outgoing_spatial_contact (ω₁ s) Θ y (hu s hst) hl (hω s hst).1 hΘ
    ((hω s hst).2 y) (hq y) hD hδ hsmall (hback s hst y) (hK s hs y) hm
    (hR y).1 (hR y).2 (hvol s hst y)

end MMPCheck.Projective

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelMovingIncrement
import RicciFlow.Analysis.Heat.Evolving.ParabolicResidualWithin

/-!
# Uniform first and second order heat expectation bounds

The estimates use the actual heat propagator and the actual residual
`partial_r - Delta_{g_r}`. Endpoint derivatives are within the closed slab.
Compactness supplies constants uniform in both times and the source point.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped Topology Manifold ContDiff
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]

/-- A bound on the second actual parabolic residual gives a quadratic
remainder for the moving heat expectation, uniformly through the endpoints. -/
theorem kernelEvolution_moving_second_order_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t C : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hab : a < b) (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Icc a b ×ˢ univ))
    (hC : 0 ≤ C)
    (hres : ∀ r ∈ Ioo a b, ∀ y : M,
      ‖parabolicResidualWithin g (Icc a b)
        (parabolicResidualWithin g (Icc a b) u) r y‖ ≤ C)
    (x : M) :
    ‖kernelEvolution g K s (u s) t x - u t x +
      (t-s) * parabolicResidualWithin g (Icc a b) u t x‖ ≤ C * (t-s)^2 := by
  rcases hst.eq_or_lt with he | hst
  · subst t
    simp only [kernelEvolution_self, sub_self, zero_mul, add_zero, norm_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, le_refl]
  let R := parabolicResidualWithin g (Icc a b) u
  have hR : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry R) (Icc a b ×ˢ univ) :=
    contMDiffOn_parabolicResidualWithin g hg.contMDiffOn (uniqueDiffOn_Icc hab) u hu
  let F : ℝ → ℝ := fun r => kernelEvolution g K r (u r) t x - r * R t x
  let D : ℝ → ℝ := fun r => kernelEvolution g K r (R r) t x - R t x
  have hsub : Icc s t ×ˢ (univ : Set M) ⊆ Icc a b ×ˢ univ :=
    prod_mono (Icc_subset_Icc has htb) Subset.rfl
  have hui := hu.mono (show Ioo s t ×ˢ (univ : Set M) ⊆ Icc a b ×ˢ univ from
    fun p hp => hsub ⟨Ioo_subset_Icc_self hp.1, hp.2⟩)
  have hc : ContinuousOn F (Icc s t) := by
    have hk := hK.continuousOn_conjugate_moving_integral hg (has.trans_lt hst) htb x
      (Icc_subset_Icc has le_rfl) u (hu.continuousOn.mono hsub)
    have hk' : ContinuousOn (fun r => kernelEvolution g K r (u r) t x) (Icc s t) := by
      apply hk.congr
      intro r hr
      exact hK.kernelEvolution_eq_integral (has.trans hr.1) hr.2 htb x (u r)
    exact hk'.sub (continuousOn_id.mul continuousOn_const)
  have hd : ∀ r ∈ Ioo s t, HasDerivAt F (D r) r := by
    intro r hr
    have h := kernelEvolution_moving_hasDerivAt hK hg has htb hr u hui x
    have heq : (fun y => deriv (fun q => u q y) r -
        laplacian (LeviCivita (g r)) (g r) (u r) y) = R r := by
      funext y
      exact (parabolicResidualWithin_eq g (Icc a b) u
        (Icc_mem_nhds (has.trans_lt hr.1) (hr.2.trans_le htb)) y).symm
    rw [heq] at h
    simpa only [F, D, one_mul, Pi.sub_apply, id_eq] using!
      h.sub ((hasDerivAt_id r).mul_const (R t x))
  have hb : ∀ r ∈ Ioo s t, ‖D r‖ ≤ C * (t-s) := by
    intro r hr
    have hsubr : Icc r t ×ˢ (univ : Set M) ⊆ Icc a b ×ˢ univ :=
      prod_mono (Icc_subset_Icc (has.trans hr.1.le) htb) Subset.rfl
    have hbound := kernelEvolution_moving_increment_le hK hg
      (has.trans hr.1.le) hr.2.le htb R
      (hR.mono (fun p hp => hsubr ⟨Ioo_subset_Icc_self hp.1, hp.2⟩))
      (hR.continuousOn.mono hsubr) (C := C) (fun q hq y => ?_) x
    · exact hbound.trans (mul_le_mul_of_nonneg_left (by linarith only [hr.1]) hC)
    · rw [← parabolicResidualWithin_eq g (Icc a b) R
        (Icc_mem_nhds ((has.trans hr.1.le).trans_lt hq.1) (hq.2.trans_le htb)) y]
      exact hres q ⟨(has.trans hr.1.le).trans_lt hq.1, hq.2.trans_le htb⟩ y
  obtain ⟨r, hr, he⟩ := exists_hasDerivAt_eq_slope F D hst hc hd
  have hh := hb r hr
  rw [he, norm_div, Real.norm_of_nonneg (sub_nonneg.mpr hst.le)] at hh
  have hh' := (div_le_iff₀ (sub_pos.mpr hst)).mp hh
  rw [norm_sub_rev] at hh'
  have heq : F s - F t = kernelEvolution g K s (u s) t x - u t x +
      (t-s) * R t x := by
    dsimp only [F]
    rw [kernelEvolution_self]
    ring
  rw [heq] at hh'
  convert hh' using 1
  ring

/-- Smooth moving data have one linear heat-expectation bound valid for all
ordered times in the closed slab and all source points. -/
theorem exists_uniform_kernelEvolution_moving_increment_bound
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hab : a < b) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Icc a b ×ˢ univ)) :
    ∃ C ≥ 0, ∀ s t : ℝ, a ≤ s → s ≤ t → t ≤ b → ∀ x : M,
      ‖kernelEvolution g K s (u s) t x - u t x‖ ≤ C * (t-s) := by
  obtain ⟨C, hC, hbound⟩ := exists_bound_parabolicResidualWithin g hg.contMDiffOn
    (uniqueDiffOn_Icc hab) isCompact_Icc u hu
  refine ⟨C, hC, fun s t has hst htb x => ?_⟩
  have hsub : Icc s t ×ˢ (univ : Set M) ⊆ Icc a b ×ˢ univ :=
    prod_mono (Icc_subset_Icc has htb) Subset.rfl
  apply kernelEvolution_moving_increment_le hK hg has hst htb u
    (hu.mono (fun p hp => hsub ⟨Ioo_subset_Icc_self hp.1, hp.2⟩))
    (hu.continuousOn.mono hsub) _ x
  intro r hr y
  rw [← parabolicResidualWithin_eq g (Icc a b) u
    (Icc_mem_nhds (has.trans_lt hr.1) (hr.2.trans_le htb)) y]
  exact hbound r ⟨has.trans hr.1.le, hr.2.le.trans htb⟩ y

/-- Smooth moving data have one quadratic remainder bound valid for all
ordered times in the closed slab and all source points. -/
theorem exists_uniform_kernelEvolution_moving_second_order_bound
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hab : a < b) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Icc a b ×ˢ univ)) :
    ∃ C ≥ 0, ∀ s t : ℝ, a ≤ s → s ≤ t → t ≤ b → ∀ x : M,
      ‖kernelEvolution g K s (u s) t x - u t x +
        (t-s) * parabolicResidualWithin g (Icc a b) u t x‖ ≤ C * (t-s)^2 := by
  have hR := contMDiffOn_parabolicResidualWithin g hg.contMDiffOn
    (uniqueDiffOn_Icc hab) u hu
  obtain ⟨C, hC, hbound⟩ := exists_bound_parabolicResidualWithin g hg.contMDiffOn
    (uniqueDiffOn_Icc hab) isCompact_Icc (parabolicResidualWithin g (Icc a b) u) hR
  exact ⟨C, hC, fun s t has hst htb x =>
    kernelEvolution_moving_second_order_le hK hg hab has hst htb u hu hC
      (fun r hr y => hbound r (Ioo_subset_Icc_self hr) y) x⟩

/-- Uniform Taylor estimate for a fixed smooth scalar observable. The first
order term uses the terminal metric Laplacian, with the Brownian normalization
corresponding to generator `Delta`, not `Delta/2`. -/
theorem exists_uniform_kernelEvolution_taylor_bound
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hab : a < b) (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) :
    ∃ C ≥ 0, ∀ s t : ℝ, a ≤ s → s ≤ t → t ≤ b → ∀ x : M,
      ‖kernelEvolution g K s φ t x - φ x - (t-s) * sliceLaplacian g t φ x‖ ≤
        C * (t-s)^2 := by
  have hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (fun _ : ℝ => φ)) (Icc a b ×ˢ univ) :=
    (hφ.comp contMDiff_snd).contMDiffOn
  obtain ⟨C, hC, hbound⟩ := exists_uniform_kernelEvolution_moving_second_order_bound
    hK hg hab (fun _ => φ) hu
  refine ⟨C, hC, fun s t has hst htb x => ?_⟩
  simpa only [parabolicResidualWithin, derivWithin_fun_const, Pi.zero_apply, zero_sub, zero_add,
    mul_neg, sub_eq_add_neg]
    using hbound s t has hst htb x

end RicciFlow.Analysis.Heat.Evolving

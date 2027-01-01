/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.GaussianJetLimit

/-! # Uniform Gaussian concentration for continuous compact parameter families -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace DifferentialGeometry.Analysis
variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [TopologicalSpace P] [CompactSpace P]

/-- A jointly continuous amplitude with common compact support concentrates
uniformly over every compact parameter space. No parameter derivative is needed. -/
theorem gaussianSpatialAverage_tendstoUniformly
    {h₀ : ℝ} (hh₀ : 0 < h₀) (B : Icc (0 : ℝ) h₀ → P → V → ℝ)
    (hB : Continuous (fun z : (Icc (0 : ℝ) h₀ × P) × V => B z.1.1 z.1.2 z.2))
    {L : Set V} (hL : IsCompact L) (hs : ∀ h p v, v ∉ L → B h p v = 0) :
    TendstoUniformly (fun h : Icc (0 : ℝ) h₀ => fun p => gaussianSpatialAverage h.val (B h p))
      (fun p => B ⟨0, ⟨le_rfl, hh₀.le⟩⟩ p 0)
      (𝓝[{h : Icc (0 : ℝ) h₀ | 0 < h.val}] ⟨0, ⟨le_rfl, hh₀.le⟩⟩) := by
  let K : Set ℝ := {0}
  let : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_singleton
  let B' (h : Icc (0 : ℝ) h₀) (p : P) (_x : ℝ) (v : V) := B h p v
  have hjets : ∀ q ≤ (0 : ℕ), ContinuousOn
      (fun z : ((Icc (0 : ℝ) h₀ × P) × ℝ) × V =>
        iteratedFDeriv ℝ q (fun x => B' z.1.1.1 z.1.1.2 x z.2) z.1.2)
      ((univ ×ˢ univ) ×ˢ univ) := by
    intro q hq
    have hq0 : q = 0 := Nat.eq_zero_of_le_zero hq
    subst q
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact ((continuousMultilinearCurryFin0 ℝ ℝ ℝ).symm.continuous.comp
      (hB.comp (continuous_fst.fst.prodMk continuous_snd))).continuousOn
  obtain ⟨_, _, hj⟩ := gaussianSpatialAverage_contDiffOn_and_tendsto_jets hh₀
    isOpen_univ (K := K) (subset_univ _) B' (m := 0)
    (fun _ _ _ => contDiffOn_const) hjets hL (fun h p _ _ v hv => hs h p v hv)
  obtain ⟨J, hJ, hlim⟩ := hj 0 le_rfl
  let hzero : Icc (0 : ℝ) h₀ := ⟨0, ⟨le_rfl, hh₀.le⟩⟩
  let xzero : K := ⟨0, mem_singleton 0⟩
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp hlim) ε hε] with h hh
  intro p
  have hb := (J h - J hzero).norm_coe_le_norm (p, xzero)
  rw [ContinuousMap.sub_apply, hJ, hJ] at hb
  simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, ← map_sub,
    LinearIsometryEquiv.norm_map] at hb
  have hzeroeq : gaussianSpatialAverage hzero.val (B' hzero p xzero.val) = B hzero p 0 := by
    simp only [hzero, gaussianSpatialAverage, ite_true, B']
  rw [hzeroeq] at hb
  have hh' : ‖J h - J hzero‖ < ε := by simpa only [dist_eq_norm] using hh
  simpa only [B', dist_eq_norm, Real.norm_eq_abs, abs_sub_comm] using hb.trans_lt hh'

/-- The same compact-parameter concentration in the ordinary positive-gap
filter, with no artificial compact-subtype parameter in the conclusion. -/
theorem gaussianSpatialAverage_tendstoUniformly_nhdsGT
    {h₀ : ℝ} (hh₀ : 0 < h₀) (B : ℝ → P → V → ℝ)
    (hB : ContinuousOn (fun z : (ℝ × P) × V => B z.1.1 z.1.2 z.2)
      ((Icc 0 h₀ ×ˢ univ) ×ˢ univ))
    {L : Set V} (hL : IsCompact L)
    (hs : ∀ h ∈ Icc (0 : ℝ) h₀, ∀ p v, v ∉ L → B h p v = 0) :
    TendstoUniformly (fun h p => gaussianSpatialAverage h (B h p))
      (fun p => B 0 p 0) (𝓝[>] 0) := by
  have hc : Continuous (fun z : (Icc (0 : ℝ) h₀ × P) × V => B z.1.1.val z.1.2 z.2) := by
    apply hB.comp_continuous
      (f := fun z : (Icc (0 : ℝ) h₀ × P) × V => ((z.1.1.val, z.1.2), z.2))
    · fun_prop
    · intro z
      exact ⟨⟨z.1.1.property, mem_univ _⟩, mem_univ _⟩
  have ht := gaussianSpatialAverage_tendstoUniformly hh₀
    (fun h p v => B h.val p v) hc hL (fun h p v hv => hs h.val h.property p v hv)
  have hsmall : ∀ᶠ h : ℝ in 𝓝[>] 0, h ∈ Ioc (0 : ℝ) h₀ := by
    filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds hh₀).filter_mono nhdsWithin_le_nhds]
      with h hh hcap
    exact ⟨hh, hcap.le⟩
  have hp : Tendsto (projIcc (0 : ℝ) h₀ hh₀.le) (𝓝[>] 0)
      (𝓝[{h : Icc (0 : ℝ) h₀ | 0 < h.val}] ⟨0, ⟨le_rfl, hh₀.le⟩⟩) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [projIcc_of_mem hh₀.le ⟨le_rfl, hh₀.le⟩] using
        (continuous_projIcc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
          Tendsto (projIcc (0 : ℝ) h₀ hh₀.le) (𝓝[>] 0) (𝓝 (projIcc 0 h₀ hh₀.le 0)))
    · filter_upwards [hsmall] with h hh
      simpa only [projIcc_of_mem hh₀.le ⟨hh.1.le, hh.2⟩, mem_ofPred_eq] using hh.1
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [hp.eventually (Metric.tendstoUniformly_iff.mp ht ε hε), hsmall]
    with h hh hcap p
  simpa only [projIcc_of_mem hh₀.le ⟨hcap.1.le, hcap.2⟩] using hh p

end DifferentialGeometry.Analysis

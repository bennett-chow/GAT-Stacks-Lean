/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Sobolev.SupportedMultiplierEnergy
import RicciFlow.Analysis.Sobolev.CompactCheegerRecovery
import RicciFlow.MeasureTheory.Function.L2MultiplierConvergence

/-!
# Local-to-global Cheeger energy

Actual supported cutoffs with vanishing Lipschitz constants turn uniformly
bounded local energies into a global energy bound without loss. Consequently
the full energy is the supremum over every directed open cover, in particular
expanding balls. Initially infinite-energy classes are included, and no finite
total measure or quadraticity assumption is used.
-/

noncomputable section
open Set Filter Metric
open scoped Topology ENNReal NNReal BoundedContinuousFunction
namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [ProperSpace X] [Nonempty X]
  [MeasurableSpace X] [BorelSpace X]

/-- Uniform local energy bounds and actual expanding supported cutoffs give
finite global energy, with no loss in the bound. -/
theorem cheegerEnergy_le_of_supported_cutoff_restrictions {μ : Measure X}
    (u : Lp ℝ 2 μ) (S : ℕ → Set X) (hS : ∀ n, IsOpen (S n))
    (ψ : ℕ → X →ᵇ ℝ) (K : ℕ → ℝ≥0)
    (hψ : ∀ n, LipschitzWith (K n) (ψ n))
    (hsupp : ∀ n, tsupport (ψ n : X → ℝ) ⊆ S n)
    (h01 : ∀ n x, ψ n x ∈ Icc (0 : ℝ) 1)
    (hpoint : ∀ᵐ x ∂μ, Tendsto (fun n => ψ n x) atTop (𝓝 1))
    (hK : Tendsto (fun n => (K n : ℝ)) atTop (𝓝 0))
    {C : ℝ} (hC : 0 ≤ C)
    (hE : ∀ n, cheegerEnergy (μ.restrict (S n)) (Lp.restrictL2 μ (S n) u) ≤
      ENNReal.ofReal C) :
    cheegerEnergy μ u ≤ ENNReal.ofReal C := by
  have hu (n : ℕ) : cheegerEnergy (μ.restrict (S n)) (Lp.restrictL2 μ (S n) u) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hE n)
  choose v hv hrepr _ _ hnorm using fun n =>
    exists_global_supported_lipschitz_product (hS n) (Lp.restrictL2 μ (S n) u)
      (hu n) (ψ n) (hψ n) (hsupp n)
  have heq (n : ℕ) : v n = (ψ n).mulL2 μ u := by
    apply Lp.ext
    filter_upwards [hrepr n, BoundedContinuousFunction.coeFn_mulL2 (ψ n) μ u,
      (ae_restrict_iff' (hS n).measurableSet).mp (Lp.coeFn_restrictL2 μ (S n) u)]
      with x hx hy hz
    rw [hx, hy]
    by_cases hxs : x ∈ S n
    · rw [indicator_of_mem hxs, hz hxs]
    · rw [indicator_of_notMem hxs,
        image_eq_zero_of_notMem_tsupport (fun ht => hxs (hsupp n ht)), zero_mul]
  have hvlim : Tendsto v atTop (𝓝 u) := by
    rw [show v = (fun n => (ψ n).mulL2 μ u) from funext heq]
    exact BoundedContinuousFunction.tendsto_mulL2_of_pointwise_one ψ h01 hpoint u
  have hlocalNorm (n : ℕ) :
      ‖minimalRelaxedSlope (Lp.restrictL2 μ (S n) u) (hu n)‖ ≤ Real.sqrt (2*C) := by
    apply (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr
    rw [minimalRelaxedSlope_norm_sq]
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hE n)
    rw [ENNReal.toReal_ofReal hC] at hh
    linarith
  have hψnorm (n : ℕ) : ‖ψ n‖ ≤ 1 := by
    apply (BoundedContinuousFunction.norm_le (by norm_num)).mpr
    intro x
    simpa only [Real.norm_eq_abs, abs_of_nonneg (h01 n x).1] using (h01 n x).2
  have hbound (n : ℕ) : cheegerEnergy μ (v n) ≤
      (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((Real.sqrt (2*C) + (K n : ℝ) * ‖u‖)^2) := by
    rw [(minimalRelaxedSlope_spec (v n) (hv n)).2]
    apply mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr
    have hru : ‖Lp.restrictL2 μ (S n) u‖ ≤ ‖u‖ :=
      ((Lp.restrictL2 μ (S n)).le_opNorm u).trans
        ((mul_le_mul_of_nonneg_right (Lp.norm_restrictL2_le μ (S n)) (norm_nonneg u)).trans_eq
          (one_mul _))
    apply (hnorm n).trans
    have ha := mul_le_mul (hψnorm n) (hlocalNorm n) (norm_nonneg _) (by norm_num : (0:ℝ)≤1)
    simpa only [one_mul] using add_le_add ha
      (mul_le_mul_of_nonneg_left hru (K n).coe_nonneg)
  have hb : Tendsto (fun n => (Real.sqrt (2*C) + (K n : ℝ)*‖u‖)^2)
      atTop (𝓝 (2*C)) := by
    simpa only [zero_mul, add_zero, Real.sq_sqrt (by positivity : 0 ≤ 2*C)] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => Real.sqrt (2*C)) atTop
        (𝓝 (Real.sqrt (2*C)))).add (hK.mul_const ‖u‖)).pow 2
  have hb' := ENNReal.Tendsto.const_mul ((ENNReal.continuous_ofReal.tendsto _).comp hb)
    (a := (2 : ℝ≥0∞)⁻¹) (Or.inr (by norm_num))
  have hb'' : Tendsto (fun n => (2 : ℝ≥0∞)⁻¹ *
      ENNReal.ofReal ((Real.sqrt (2*C) + (K n : ℝ)*‖u‖)^2)) atTop
      (𝓝 (ENNReal.ofReal C)) := by
    simpa only [Function.comp_def, ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),
      ENNReal.ofReal_ofNat, ← mul_assoc,
      ENNReal.inv_mul_cancel (by norm_num : (2:ℝ≥0∞)≠0) (by norm_num : (2:ℝ≥0∞)≠∞),
      one_mul] using hb'
  exact (cheegerEnergy_le_liminf hvlim).trans
    ((liminf_le_liminf (Eventually.of_forall hbound)).trans hb''.liminf_eq.le)



/-- Directed open covers recover the entire global Cheeger energy, including
infinite-energy classes, without a finite total measure assumption. -/
theorem cheegerEnergy_eq_iSup_open_cover {ι : Type*} [Nonempty ι]
    {μ : Measure X} (u : Lp ℝ 2 μ) (S : ι → Set X) (hS : ∀ i, IsOpen (S i))
    (hcover : ⋃ i, S i = univ) (hdir : Directed (· ⊆ ·) S) :
    cheegerEnergy μ u = ⨆ i, cheegerEnergy (μ.restrict (S i)) (Lp.restrictL2 μ (S i) u) := by
  classical
  let E := ⨆ i, cheegerEnergy (μ.restrict (S i)) (Lp.restrictL2 μ (S i) u)
  apply le_antisymm _ (iSup_le fun i => cheegerEnergy_restrict_le_self u _)
  by_cases hE : E = ∞
  · change cheegerEnergy μ u ≤ E
    rw [hE]
    exact le_top
  let o : X := Classical.choice inferInstance
  obtain ⟨ψ, hψ, hψc, h01, hone⟩ := Metric.exists_compact_lipschitz_cutoff_sequence o
  have hcover' (n : ℕ) : tsupport (ψ n : X → ℝ) ⊆ ⋃ i, S i := by
    rw [hcover]
    exact subset_univ _
  choose j hj using fun n => (hψc n).elim_directed_cover S hS (hcover' n) hdir
  have hpoint : ∀ᵐ x ∂μ, Tendsto (fun n => ψ n x) atTop (𝓝 1) := by
    apply Eventually.of_forall
    intro x
    apply tendsto_const_nhds.congr'
    obtain ⟨N, hN⟩ := exists_nat_ge (dist x o)
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (hone n x (hN.trans (by exact_mod_cast hn))).symm
  have hK : Tendsto (fun n : ℕ => (((n + 1 : ℝ≥0)⁻¹) : ℝ)) atTop (𝓝 0) := by
    simpa only [NNReal.coe_inv, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one, one_div]
      using (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
  have he (n : ℕ) : cheegerEnergy (μ.restrict (S (j n)))
      (Lp.restrictL2 μ (S (j n)) u) ≤ ENNReal.ofReal E.toReal := by
    rw [ENNReal.ofReal_toReal hE]
    exact le_iSup (fun i => cheegerEnergy (μ.restrict (S i)) (Lp.restrictL2 μ (S i) u)) (j n)
  have hh := cheegerEnergy_le_of_supported_cutoff_restrictions u
    (fun n => S (j n)) (fun n => hS (j n)) ψ (fun n => (n+1 : ℝ≥0)⁻¹)
    hψ hj h01 hpoint hK ENNReal.toReal_nonneg he
  simpa only [ENNReal.ofReal_toReal hE] using hh

/-- Expanding open balls determine the full Cheeger energy. -/
theorem cheegerEnergy_eq_iSup_ball_restrict (o : X) {μ : Measure X} (u : Lp ℝ 2 μ) :
    cheegerEnergy μ u = ⨆ n : ℕ,
      cheegerEnergy (μ.restrict (ball o (n : ℝ))) (Lp.restrictL2 μ (ball o (n : ℝ)) u) := by
  apply cheegerEnergy_eq_iSup_open_cover u (fun n : ℕ => ball o (n : ℝ))
    (fun _ => isOpen_ball)
  · apply iUnion_eq_univ_iff.mpr
    intro x
    obtain ⟨n, hn⟩ := exists_nat_gt (dist x o)
    exact ⟨n, hn⟩
  · intro i j
    refine ⟨max i j, ball_subset_ball ?_, ball_subset_ball ?_⟩
    · exact_mod_cast le_max_left i j
    · exact_mod_cast le_max_right i j

end MeasureTheory

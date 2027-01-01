/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Manifold.PullbackMetricTransfer

/-! # Proof of the pullback metric transfer

This file proves `PullbackMetricTransferStatement`. Near a point `p` of the compact set `K`,
write `Φ = c.symm ∘ ψ` with `c` the chart at `Φ p` and `ψ = c ∘ Φ`. By the chain rule both
quadratic forms at `v` are the chart forms at `w = dψ v`; the chart hypothesis on unit vectors
scales to the bound `ε' ‖w‖²`, and `‖w‖ ≤ C ‖v‖` on a compact ball. Compactness of `K`
(`IsCompact.induction_on`) then gives the uniform statement.
-/

set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry
open scoped Manifold ContDiff Topology

namespace RicciFlow.Analysis.Manifold

/-- A quadratic function bounded by `ε` on the closed unit ball is bounded by `ε ‖w‖²`. -/
theorem abs_le_mul_norm_sq_of_quadratic {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Q : V → ℝ) (ε : ℝ) (hQ : ∀ (t : ℝ) (u : V), Q (t • u) = t ^ 2 * Q u)
    (hB : ∀ u : V, ‖u‖ ≤ 1 → |Q u| ≤ ε) (w : V) : |Q w| ≤ ε * ‖w‖ ^ 2 := by
  by_cases hw : w = 0
  · subst hw
    have h0 : Q 0 = 0 := by
      have := hQ 0 0
      rw [zero_smul] at this
      simpa using this
    simp [h0]
  · have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hu : ‖‖w‖⁻¹ • w‖ ≤ 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    have hQw : Q w = ‖w‖ ^ 2 * Q (‖w‖⁻¹ • w) := by
      rw [← hQ, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
    rw [hQw, abs_mul, abs_of_nonneg (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right (hB _ hu) (by positivity)

/-- **Pullback metric transfer** (proof of `PullbackMetricTransferStatement`). -/
theorem pullbackMetricTransfer : PullbackMetricTransferStatement := by
  intro F _ _ _ G _ _ _ n N _ _ _ g M _ _ _ h φ D hDo hDex hφ hchart Φ U hU hΦ K hKU hK ε hε
  have hΦc : ContinuousOn Φ U := hΦ.continuousOn
  have hDK : ∀ᶠ i in atTop, Φ '' K ⊆ D i :=
    hDex _ (hK.image_of_continuousOn (hΦc.mono hKU))
  refine hK.induction_on (p := fun S => ∀ᶠ i in atTop, ∀ p ∈ S, ∀ v : F,
      |(h i).inner (φ i (Φ p)) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, G) (φ i ∘ Φ) p v)
          (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, G) (φ i ∘ Φ) p v) -
        g.inner (Φ p) (mfderiv 𝓘(ℝ, F) (𝓡 n) Φ p v) (mfderiv 𝓘(ℝ, F) (𝓡 n) Φ p v)| ≤
        ε * ‖v‖ ^ 2) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun _ p hp => absurd hp (notMem_empty p)
  · intro s t hst ht
    exact ht.mono fun i hi q hq => hi q (hst hq)
  · intro s t hs ht
    exact (hs.and ht).mono fun i hi q hq => hq.elim (hi.1 q) (hi.2 q)
  intro p hp
  set c := chartAt (EuclideanSpace ℝ (Fin n)) (Φ p) with hc_def
  have hcA : c ∈ atlas (EuclideanSpace ℝ (Fin n)) N := chart_mem_atlas _ _
  set W : Set F := U ∩ Φ ⁻¹' c.source with hW_def
  have hW : IsOpen W := hΦc.isOpen_inter_preimage hU c.open_source
  have hpW : p ∈ W := ⟨hKU hp, mem_chart_source _ _⟩
  obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.mp hW p hpW
  set B : Set F := Metric.closedBall p (r / 2) with hB_def
  have hBW : B ⊆ W := (Metric.closedBall_subset_ball (by linarith)).trans hrW
  have hBc : IsCompact B := isCompact_closedBall p _
  set ψ : F → EuclideanSpace ℝ (Fin n) := fun q => c (Φ q) with hψ_def
  have hψ : ContDiffOn ℝ ∞ ψ W := by
    have h1 : ContMDiffOn 𝓘(ℝ, F) (𝓡 n) ∞ ψ W :=
      (contMDiffOn_chart (I := 𝓡 n) (x := Φ p)).comp (hΦ.mono inter_subset_left)
        (fun q hq => hq.2)
    exact contMDiffOn_iff_contDiffOn.mp h1
  have hψd : ContinuousOn (fderiv ℝ ψ) W := hψ.continuousOn_fderiv_of_isOpen hW (by simp)
  obtain ⟨C, hC⟩ := hBc.exists_bound_of_continuousOn (hψd.mono hBW)
  have hK' : IsCompact (ψ '' B) := hBc.image_of_continuousOn (hψ.continuousOn.mono hBW)
  have hK't : ψ '' B ⊆ c.target := by
    rintro _ ⟨q, hq, rfl⟩
    exact c.map_source (hBW hq).2
  set ε' : ℝ := ε / (C ^ 2 + 1) with hε'_def
  have hε' : 0 < ε' := by positivity
  refine ⟨K ∩ B, inter_mem_nhdsWithin K (Metric.closedBall_mem_nhds p (by linarith)), ?_⟩
  filter_upwards [hchart c hcA (ψ '' B) hK't hK' ε' hε', hDK] with i hi hiD q hq v
  have hqW : q ∈ W := hBW hq.2
  have hqc : Φ q ∈ c.source := hqW.2
  have hWn : W ∈ 𝓝 q := hW.mem_nhds hqW
  have hΦq : MDifferentiableAt 𝓘(ℝ, F) (𝓡 n) Φ q :=
    (hΦ.contMDiffAt (hU.mem_nhds hqW.1)).mdifferentiableAt (by simp)
  have hψq : MDifferentiableAt 𝓘(ℝ, F) (𝓡 n) ψ q :=
    MDifferentiableAt.comp q (mdifferentiableAt_atlas hcA hqc) hΦq
  have hzt : ψ q ∈ c.target := c.map_source hqc
  have hcs : c.symm (ψ q) = Φ q := c.left_inv hqc
  have hsymm : MDifferentiableAt (𝓡 n) (𝓡 n) c.symm (ψ q) :=
    mdifferentiableAt_atlas_symm hcA hzt
  have hφq : MDifferentiableAt (𝓡 n) 𝓘(ℝ, G) (φ i) (c.symm (ψ q)) := by
    rw [hcs]
    exact ((hφ i).contMDiffAt ((hDo i).mem_nhds (hiD ⟨q, hq.1, rfl⟩))).mdifferentiableAt
      (by simp)
  have hφc : MDifferentiableAt (𝓡 n) 𝓘(ℝ, G) (φ i ∘ c.symm) (ψ q) :=
    MDifferentiableAt.comp (ψ q) hφq hsymm
  have hEq1 : Φ =ᶠ[𝓝 q] c.symm ∘ ψ :=
    Filter.mem_of_superset hWn fun q' hq' => (c.left_inv hq'.2).symm
  have hEq2 : φ i ∘ Φ =ᶠ[𝓝 q] (φ i ∘ c.symm) ∘ ψ :=
    Filter.mem_of_superset hWn fun q' hq' => congrArg (φ i) (c.left_inv hq'.2).symm
  have hd1 : mfderiv 𝓘(ℝ, F) (𝓡 n) Φ q v =
      mfderiv (𝓡 n) (𝓡 n) c.symm (ψ q) (mfderiv 𝓘(ℝ, F) (𝓡 n) ψ q v) := by
    rw [hEq1.mfderiv_eq, mfderiv_comp q hsymm hψq]
    rfl
  have hd2 : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, G) (φ i ∘ Φ) q v =
      mfderiv (𝓡 n) 𝓘(ℝ, G) (φ i ∘ c.symm) (ψ q) (mfderiv 𝓘(ℝ, F) (𝓡 n) ψ q v) := by
    rw [hEq2.mfderiv_eq, mfderiv_comp q hφc hψq]
    rfl
  have hdψ : (mfderiv 𝓘(ℝ, F) (𝓡 n) ψ q v : EuclideanSpace ℝ (Fin n)) =
      fderiv ℝ ψ q v := by
    rw [mfderiv_eq_fderiv]
    rfl
  rw [hd1, hd2, hdψ]
  -- the plain bilinear data at the point
  set A : EuclideanSpace ℝ (Fin n) →L[ℝ] G := mfderiv (𝓡 n) 𝓘(ℝ, G) (φ i ∘ c.symm) (ψ q)
    with hA_def
  set Bm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    mfderiv (𝓡 n) (𝓡 n) c.symm (ψ q) with hBm_def
  set P1 : G →L[ℝ] G →L[ℝ] ℝ := (h i).inner (φ i (Φ q)) with hP1_def
  set P2 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    g.inner (Φ q) with hP2_def
  let Q : EuclideanSpace ℝ (Fin n) → ℝ := fun u => P1 (A u) (A u) - P2 (Bm u) (Bm u)
  have hQs : ∀ (t : ℝ) (u : EuclideanSpace ℝ (Fin n)), Q (t • u) = t ^ 2 * Q u := by
    intro t u
    simp only [Q, map_smul, smul_apply, smul_eq_mul]
    ring
  have hQu : ∀ u : EuclideanSpace ℝ (Fin n), ‖u‖ ≤ 1 → |Q u| ≤ ε' := by
    intro u hu
    have h1 := hi (ψ q) ⟨q, hq.2, rfl⟩ u u hu hu
    rw [hcs] at h1
    exact h1
  have hQw := abs_le_mul_norm_sq_of_quadratic Q ε' hQs hQu (fderiv ℝ ψ q v)
  have hwC : ‖fderiv ℝ ψ q v‖ ≤ C * ‖v‖ :=
    ((fderiv ℝ ψ q).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hC q hq.2) (norm_nonneg v))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC q hq.2)
  have hw2 : ‖fderiv ℝ ψ q v‖ ^ 2 ≤ C ^ 2 * ‖v‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hwC 2
  have hεC : ε' * C ^ 2 ≤ ε := by
    rw [hε'_def, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg C]
  have key : |Q (fderiv ℝ ψ q v)| ≤ ε * ‖v‖ ^ 2 :=
    calc |Q (fderiv ℝ ψ q v)| ≤ ε' * ‖fderiv ℝ ψ q v‖ ^ 2 := hQw
      _ ≤ ε' * (C ^ 2 * ‖v‖ ^ 2) := mul_le_mul_of_nonneg_left hw2 hε'.le
      _ = (ε' * C ^ 2) * ‖v‖ ^ 2 := by ring
      _ ≤ ε * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hεC (by positivity)
  exact key

end RicciFlow.Analysis.Manifold

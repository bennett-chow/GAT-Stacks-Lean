/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.ODE.Stability.Tube
import DifferentialGeometry.Analysis.ODE.Flow.ParamTangent
import Mathlib.Topology.MetricSpace.Thickening

/-! Arbitrary-filter stability in a compact tube contained in an open ODE domain. -/
noncomputable section
open Filter Metric Set Topology
open scoped ContDiff NNReal

namespace ParametricODE

/-- Local compact convergence of a field and its derivative controls actual solution families.
The nearby curves are not assumed to remain in the limiting state domain. -/
theorem integralCurve_tendstoUniformlyOn_of_local_compact
    {ι P X : Type*} [TopologicalSpace P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {l : Filter ι} {J : Set ℝ} {V : Set X}
    (hJ : IsOpen J) (hV : IsOpen V)
    {t₀ t₁ : ℝ} (ht₀₁ : t₀ ≤ t₁) (hI : Icc t₀ t₁ ⊆ J)
    {v : ι → ℝ → X → X} {vInf : ℝ → X → X}
    (hv_diff : ∀ i q, q ∈ J ×ˢ V → DifferentiableAt ℝ (Function.uncurry (v i)) q)
    (hvInf_cd : ContDiffOn ℝ 1 (Function.uncurry vInf) (J ×ˢ V))
    (hv_convergence : ∀ C, IsCompact C → C ⊆ J ×ˢ V →
      TendstoUniformlyOn (fun i q => v i q.1 q.2) (Function.uncurry vInf) l C)
    (hd_convergence : ∀ C, IsCompact C → C ⊆ J ×ˢ V →
      TendstoUniformlyOn (fun i q => fderiv ℝ (Function.uncurry (v i)) q)
        (fderiv ℝ (Function.uncurry vInf)) l C)
    {γ : ι → P → ℝ → X} {γInf : P → ℝ → X} {K : Set P}
    (hK : IsCompact K)
    (hγ : ∀ i p, p ∈ K → IsIntegralCurveOn (γ i p) (v i) (Icc t₀ t₁))
    (hγInf : ∀ p, p ∈ K → IsIntegralCurveOn (γInf p) vInf (Icc t₀ t₁))
    (hγInf_cont : ContinuousOn (Function.uncurry γInf) (K ×ˢ Icc t₀ t₁))
    (hstayInf : ∀ p ∈ K, ∀ t ∈ Icc t₀ t₁, γInf p t ∈ V)
    (hinit : TendstoUniformlyOn (fun i p => γ i p t₀) (fun p => γInf p t₀) l K) :
    TendstoUniformlyOn (fun i (q : P × ℝ) => γ i q.1 q.2)
        (Function.uncurry γInf) l (K ×ˢ Icc t₀ t₁) ∧
      ∀ᶠ i in l, ∀ p ∈ K, ∀ t ∈ Icc t₀ t₁, γ i p t ∈ V := by
  by_cases hKne : K.Nonempty
  · let G : Set (ℝ × X) :=
      (fun q : P × ℝ => (q.2, γInf q.1 q.2)) ''
        (K ×ˢ Set.Icc t₀ t₁)
    have hKI : IsCompact (K ×ˢ Set.Icc t₀ t₁) :=
      hK.prod isCompact_Icc
    have hgraph_cont : ContinuousOn
        (fun q : P × ℝ => (q.2, γInf q.1 q.2))
        (K ×ˢ Set.Icc t₀ t₁) :=
      continuousOn_snd.prodMk hγInf_cont
    have hG : IsCompact G := hKI.image_of_continuousOn hgraph_cont
    have hGU : G ⊆ J ×ˢ V := by
      rintro _ ⟨q, hq, rfl⟩
      exact ⟨hI hq.2, hstayInf q.1 hq.1 q.2 hq.2⟩
    obtain ⟨r, hr, hrU⟩ :=
      hG.exists_cthickening_subset_open (hJ.prod hV) hGU
    let ρ : ℝ := r / 2
    have hρ : 0 < ρ := by
      dsimp [ρ]
      positivity
    have hρr : ρ ≤ r := by
      dsimp [ρ]
      linarith
    let Q : Set (ℝ × X) := cthickening ρ G
    have hQ : IsCompact Q := by
      dsimp [Q]
      exact hG.cthickening
    have hQU : Q ⊆ J ×ˢ V := by
      dsimp [Q]
      exact (cthickening_mono hρr G).trans hrU
    have ht₀I : t₀ ∈ Set.Icc t₀ t₁ := left_mem_Icc.mpr ht₀₁
    obtain ⟨p₀, hp₀⟩ := hKne
    have hGne : G.Nonempty := by
      refine ⟨(t₀, γInf p₀ t₀), ?_⟩
      exact ⟨(p₀, t₀), ⟨hp₀, ht₀I⟩, rfl⟩
    have hQne : Q.Nonempty := by
      exact hGne.mono (self_subset_cthickening G)
    have hfield : TendstoUniformlyOn
        (fun n (q : P × ℝ) => v n q.2 (γInf q.1 q.2))
        (fun q : P × ℝ => vInf q.2 (γInf q.1 q.2))
        l (K ×ˢ Set.Icc t₀ t₁) := by
      have hfieldG :=
        hv_convergence G hG hGU
      rw [Metric.tendstoUniformlyOn_iff] at hfieldG ⊢
      intro ε hε
      filter_upwards [hfieldG ε hε] with n hn
      intro q hq
      exact hn (q.2, γInf q.1 q.2) ⟨q, hq, rfl⟩
    have hderiv_uniform := hd_convergence Q hQ hQU
    have hlimit_deriv_cont : ContinuousOn
        (fun q : ℝ × X =>
          ‖fderiv ℝ (fun z : ℝ × X => vInf z.1 z.2) q‖) Q := by
      exact continuous_norm.comp_continuousOn
        ((hvInf_cd.continuousOn_fderiv_of_isOpen (hJ.prod hV) (by simp)).mono hQU)
    obtain ⟨qmax, hqmax, hmax⟩ :=
      hQ.exists_isMaxOn hQne hlimit_deriv_cont
    let M : ℝ :=
      ‖fderiv ℝ (fun z : ℝ × X => vInf z.1 z.2) qmax‖ + 1
    have hM : 0 ≤ M := by
      dsimp [M]
      positivity
    have hstage_deriv : ∀ᶠ n in l,
        ∀ q ∈ Q,
          ‖fderiv ℝ (fun z : ℝ × X => v n z.1 z.2) q‖ ≤ M := by
      rw [Metric.tendstoUniformlyOn_iff] at hderiv_uniform
      filter_upwards [hderiv_uniform 1 one_pos] with n hn
      intro q hq
      have hdist := hn q hq
      have hlim_le :
          ‖fderiv ℝ (fun z : ℝ × X => vInf z.1 z.2) q‖ ≤
            ‖fderiv ℝ (fun z : ℝ × X => vInf z.1 z.2) qmax‖ :=
        hmax hq
      calc
        ‖fderiv ℝ (fun z : ℝ × X => v n z.1 z.2) q‖
            ≤ ‖fderiv ℝ (fun z : ℝ × X => v n z.1 z.2) q -
                fderiv ℝ (fun z : ℝ × X => vInf z.1 z.2) q‖ +
              ‖fderiv ℝ (fun z : ℝ × X => vInf z.1 z.2) q‖ := by
                simpa only [sub_add_cancel] using
                  norm_add_le
                    (fderiv ℝ (fun z : ℝ × X => v n z.1 z.2) q -
                      fderiv ℝ (fun z : ℝ × X => vInf z.1 z.2) q)
                    (fderiv ℝ (fun z : ℝ × X => vInf z.1 z.2) q)
        _ ≤ 1 + ‖fderiv ℝ (fun z : ℝ × X => vInf z.1 z.2) q‖ := by
              rw [← dist_eq_norm]
              have hdist' :
                  dist
                    (fderiv ℝ (fun z : ℝ × X => v n z.1 z.2) q)
                    (fderiv ℝ (fun z : ℝ × X => vInf z.1 z.2) q) ≤ 1 := by
                change dist (fderiv ℝ (Function.uncurry (v n)) q)
                    (fderiv ℝ (Function.uncurry vInf) q) ≤ 1
                rw [dist_comm]
                exact hdist.le
              linarith
        _ ≤ M := by
              dsimp [M]
              linarith
    let L : NNReal := ⟨M, hM⟩
    have hLip : ∃ L : NNReal, ∀ᶠ n in l,
        ∀ p ∈ K, ∀ t ∈ Set.Ico t₀ t₁,
          LipschitzOnWith L (v n t)
            (closedBall (γInf p t) ρ) := by
      refine ⟨L, ?_⟩
      filter_upwards [hstage_deriv] with n hn
      intro p hp t ht
      have htI : t ∈ Set.Icc t₀ t₁ := Ico_subset_Icc_self ht
      have hballQ : ∀ z ∈ closedBall (γInf p t) ρ, (t, z) ∈ Q := by
        intro z hz
        apply mem_cthickening_of_dist_le (t, z) (t, γInf p t) ρ G
          ⟨(p, t), ⟨hp, htI⟩, rfl⟩
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
        exact hz
      have hdiff : ∀ z ∈ closedBall (γInf p t) ρ,
          DifferentiableAt ℝ (v n t) z := by
        intro z hz
        have hqU : (t, z) ∈ J ×ˢ V := hQU (hballQ z hz)
        have hjoint : DifferentiableAt ℝ
            (fun q : ℝ × X => v n q.1 q.2) (t, z) :=
          hv_diff n (t, z) hqU
        exact hjoint.comp z ((differentiableAt_const t).prodMk differentiableAt_id)
      apply Convex.lipschitzOnWith_of_nnnorm_fderiv_le hdiff ?_
        (convex_closedBall _ _)
      intro z hz
      have hqQ : (t, z) ∈ Q := hballQ z hz
      have hqU : (t, z) ∈ J ×ˢ V := hQU hqQ
      have hjoint : DifferentiableAt ℝ
          (fun q : ℝ × X => v n q.1 q.2) (t, z) :=
        hv_diff n (t, z) hqU
      have hpartial :=
        DifferentialGeometry.Analysis.ODE.fderiv_eq_comp_inr
          (f := v n) (p := (t, z)) hjoint
      rw [hpartial]
      rw [← NNReal.coe_le_coe]
      change ‖(fderiv ℝ (fun q : ℝ × X => v n q.1 q.2) (t, z)).comp
          (ContinuousLinearMap.inr ℝ ℝ X)‖ ≤ M
      calc
        ‖(fderiv ℝ (fun q : ℝ × X => v n q.1 q.2) (t, z)).comp
            (ContinuousLinearMap.inr ℝ ℝ X)‖
            ≤ ‖fderiv ℝ (fun q : ℝ × X => v n q.1 q.2) (t, z)‖ *
                ‖ContinuousLinearMap.inr ℝ ℝ X‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖fderiv ℝ (fun q : ℝ × X => v n q.1 q.2) (t, z)‖ := by
              calc
                ‖fderiv ℝ (fun q : ℝ × X => v n q.1 q.2) (t, z)‖ *
                    ‖ContinuousLinearMap.inr ℝ ℝ X‖
                    ≤ ‖fderiv ℝ (fun q : ℝ × X => v n q.1 q.2) (t, z)‖ * 1 :=
                  mul_le_mul_of_nonneg_left
                    (ContinuousLinearMap.norm_inr_le_one ℝ ℝ X)
                    (norm_nonneg _)
                _ = ‖fderiv ℝ (fun q : ℝ × X => v n q.1 q.2) (t, z)‖ := mul_one _
        _ ≤ M := hn (t, z) hqQ
    have hsol :=
      DifferentialGeometry.Analysis.ODE.integralCurve_tendstoUniformlyOn_of_limit_tube
        (K := K) ht₀₁ hρ
        hγ
        hγInf
        hinit hfield hLip
    refine ⟨hsol, ?_⟩
    rw [Metric.tendstoUniformlyOn_iff] at hsol
    filter_upwards [hsol ρ hρ] with n hn
    intro p hp t ht
    have hdist := hn (p, t) ⟨hp, ht⟩
    have hmemQ : (t, γ n p t) ∈ Q := by
      apply mem_cthickening_of_dist_le (t, γ n p t) (t, γInf p t) ρ G
        ⟨(p, t), ⟨hp, ht⟩, rfl⟩
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
      simpa only [dist_comm, Function.uncurry_def] using hdist.le
    exact (hQU hmemQ).2
  · have hKempty : K = ∅ := not_nonempty_iff_eq_empty.mp hKne
    subst K
    constructor
    · simpa only [empty_prod, Function.uncurry_def] using
        (tendstoUniformlyOn_empty : TendstoUniformlyOn
          (fun n (q : P × ℝ) => γ n q.1 q.2)
          (fun q : P × ℝ => γInf q.1 q.2) l ∅)
    · simp


end ParametricODE

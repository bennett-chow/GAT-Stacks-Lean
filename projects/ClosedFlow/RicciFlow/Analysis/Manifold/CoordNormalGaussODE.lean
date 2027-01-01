/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Manifold.CoordNormalGaussLemma
import Mathlib.Analysis.ODE.ExistUnique

/-! # Two calculus facts for the normal-coordinate child

* `eqOn_Icc_of_contDiffOn`: uniqueness on `[0, 1]` for an autonomous ODE with a `C¹` field on
  an open set, for curves with derivatives within `[0, 1]`.
* `exists_coercive_near`: a continuous family of positive definite forms on a
  finite-dimensional space is uniformly coercive and bounded near a point.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ContDiff Topology

namespace RicciFlow.Analysis.Manifold

namespace CoordNormalGauss

/-- **Uniqueness on `[0, 1]`** for an autonomous ODE with a `C¹` field on an open set, for curves
with derivatives within `[0, 1]`. -/
theorem eqOn_Icc_of_contDiffOn {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : Z → Z} {U : Set Z} (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) {α β : ℝ → Z}
    (hα : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt α (f (α t)) (Icc 0 1) t ∧ α t ∈ U)
    (hβ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt β (f (β t)) (Icc 0 1) t ∧ β t ∈ U)
    (h0 : α 0 = β 0) : EqOn α β (Icc 0 1) := by
  set A : Set ℝ := {t | α t = β t} with hA
  have hαc : ContinuousOn α (Icc 0 1) := fun t ht => (hα t ht).1.continuousWithinAt
  have hβc : ContinuousOn β (Icc 0 1) := fun t ht => (hβ t ht).1.continuousWithinAt
  have hcl : IsClosed (A ∩ Icc 0 1) := by
    have h := (hαc.prodMk hβc).preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_diagonal (X := Z))
    convert h using 1
    ext t
    simp [hA, and_comm]
  have hIci : ∀ t ∈ Ico (0 : ℝ) 1, Icc (0 : ℝ) 1 ∈ 𝓝[Ici t] t := fun t ht =>
    mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)
  refine fun t ht => (IsClosed.Icc_subset_of_forall_mem_nhdsWithin hcl h0 ?_ ht)
  rintro x ⟨hxA, hx⟩
  have hx01 : x ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hx
  obtain ⟨K, N, hN, hK⟩ :=
    (hf.contDiffAt (hU.mem_nhds (hα x hx01).2)).exists_lipschitzOnWith (𝕂 := ℝ)
  have hNβ : N ∈ 𝓝 (β x) := by rw [← show α x = β x from hxA]; exact hN
  have hev : α ⁻¹' N ∩ β ⁻¹' N ∈ 𝓝[Icc 0 1] x :=
    inter_mem ((hαc x hx01).preimage_mem_nhdsWithin hN)
      ((hβc x hx01).preimage_mem_nhdsWithin hNβ)
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhdsWithin_iff.1 hev
  set δ := min (ε / 2) (1 - x) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (by linarith [hx.2])
  have hsub : Icc x (x + δ) ⊆ Icc 0 1 :=
    Icc_subset_Icc hx.1 (by linarith [min_le_right (ε / 2) (1 - x)])
  have hmem : ∀ t ∈ Icc x (x + δ), α t ∈ N ∧ β t ∈ N := by
    intro t ht
    refine hεs ⟨?_, hsub ht⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]
    linarith [ht.2, min_le_left (ε / 2) (1 - x)]
  have hIco : ∀ t ∈ Ico x (x + δ), t ∈ Ico (0 : ℝ) 1 := fun t ht =>
    ⟨hx.1.trans ht.1, lt_of_lt_of_le ht.2 (by linarith [min_le_right (ε / 2) (1 - x)])⟩
  have heq := ODE_solution_unique_of_mem_Icc_right (v := fun _ => f) (s := fun _ => N)
    (fun _ _ => hK) (hαc.mono hsub)
    (fun t ht => ((hα t (Ico_subset_Icc_self (hIco t ht))).1).mono_of_mem_nhdsWithin
      (hIci t (hIco t ht)))
    (fun t ht => (hmem t (Ico_subset_Icc_self ht)).1) (hβc.mono hsub)
    (fun t ht => ((hβ t (Ico_subset_Icc_self (hIco t ht))).1).mono_of_mem_nhdsWithin
      (hIci t (hIco t ht)))
    (fun t ht => (hmem t (Ico_subset_Icc_self ht)).2) hxA
  exact mem_of_superset (Ioo_mem_nhdsGT (by linarith)) fun t ht => heq (Ioo_subset_Icc_self ht)

/-- **Uniform coercivity.** A family `G` of symmetric bilinear forms on a finite-dimensional `E`,
continuous at `q₀`, with `G q₀` positive definite, satisfies
`c ‖v‖² ≤ G q v v ≤ C ‖v‖²` for `q` near `q₀`, with `0 < c ≤ C`. -/
theorem exists_coercive_near {X E : Type*} [MetricSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {G : X → E →L[ℝ] E →L[ℝ] ℝ} {q₀ : X}
    (hG : ContinuousAt G q₀) (hpos : ∀ v : E, v ≠ 0 → 0 < G q₀ v v) :
    ∃ r > (0 : ℝ), ∃ c > (0 : ℝ), ∃ C : ℝ, c ≤ C ∧ ∀ q ∈ Metric.ball q₀ r, ∀ v : E,
      c * ‖v‖ ^ 2 ≤ G q v v ∧ G q v v ≤ C * ‖v‖ ^ 2 := by
  -- coercivity at `q₀`
  obtain ⟨m, hm, hmv⟩ : ∃ m > (0 : ℝ), ∀ v : E, m * ‖v‖ ^ 2 ≤ G q₀ v v := by
    rcases (Metric.sphere (0 : E) 1).eq_empty_or_nonempty with he | hne
    · refine ⟨1, one_pos, fun v => ?_⟩
      by_cases hv : v = 0
      · simp [hv]
      · have : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : E) 1 := by
          simp [norm_smul, norm_ne_zero_iff.2 hv]
        rw [he] at this
        exact absurd this (notMem_empty _)
    · have hcont : ContinuousOn (fun v : E => G q₀ v v) (Metric.sphere 0 1) :=
        (by fun_prop : Continuous fun v : E => G q₀ v v).continuousOn
      obtain ⟨v₀, hv₀, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hne hcont
      have hv₀0 : v₀ ≠ 0 := by
        intro h; simp [h] at hv₀
      refine ⟨G q₀ v₀ v₀, hpos v₀ hv₀0, fun v => ?_⟩
      by_cases hv : v = 0
      · simp [hv]
      · have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
        have hs : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : E) 1 := by
          simp [norm_smul, norm_ne_zero_iff.2 hv]
        have h := hmin hs
        simp only [mem_ofPred_eq, map_smul, smul_apply, smul_eq_mul] at h
        have e : G q₀ v v = ‖v‖ ^ 2 * (‖v‖⁻¹ * (‖v‖⁻¹ * G q₀ v v)) := by
          field_simp
        rw [e]
        exact mul_comm (G q₀ v₀ v₀) (‖v‖ ^ 2) ▸ mul_le_mul_of_nonneg_left h (by positivity)
  obtain ⟨r, hr, hrG⟩ := Metric.continuousAt_iff.1 hG (m / 2) (by positivity)
  refine ⟨r, hr, m / 2, by positivity, ‖G q₀‖ + m / 2, by
    linarith [norm_nonneg (G q₀)], fun q hq v => ?_⟩
  have hd : ‖G q - G q₀‖ < m / 2 := by rw [← dist_eq_norm]; exact hrG hq
  have h1 : |G q v v - G q₀ v v| ≤ m / 2 * ‖v‖ ^ 2 := by
    have := (G q - G q₀).le_opNorm₂ v v
    rw [← Real.norm_eq_abs]
    calc ‖G q v v - G q₀ v v‖ = ‖(G q - G q₀) v v‖ := by simp
      _ ≤ ‖G q - G q₀‖ * ‖v‖ * ‖v‖ := this
      _ ≤ m / 2 * ‖v‖ ^ 2 := by rw [mul_assoc, ← sq]; gcongr
  have h2 : G q₀ v v ≤ ‖G q₀‖ * ‖v‖ ^ 2 := by
    have := (G q₀).le_opNorm₂ v v
    rw [mul_assoc, ← sq] at this
    exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans this)
  have h3 := hmv v
  constructor
  · nlinarith [abs_le.1 h1]
  · nlinarith [abs_le.1 h1]

end CoordNormalGauss

end RicciFlow.Analysis.Manifold

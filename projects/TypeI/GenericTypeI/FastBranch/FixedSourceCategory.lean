/-
Copyright (c) 2026 GenericTypeI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GenericTypeI.Statements.Section15
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Proof of Section 15 unnumbered theorem: category deduction with the source fixed

This file proves `GenericTypeI.sec15_fixed_source_category`, establishing
`Sec15FixedSourceCategoryStatement` (`paper/generic-type-i.tex`, lines 17842–17922).

Following the manuscript's proof verbatim:
1. For each `k : ℕ` (`m = k + 3`), let `W_k` be the closure in `Met(M)` of the metrics admitting a
   marked witness `w` that has no violating target witness `w'` and `L > 0` within scale `1 / m`,
   `C^m` secant error `< 1 / m`, and (on a signed axis) `|y' - y| < γ log(1/γ) / m`.
2. By contradiction with the fixed-source exclusion hypothesis `_hseq`,
   `markedMetricSet X L ⊆ ⋃ k, W_k`.
3. Along every affine line `t ↦ g + t • v`, each point `x` of the section of `W_k` comes with
   subsequential limit parameters `t_x ∈ [T_-, T_+]` and (on a signed axis) `y_x ∈ [arcLo, arcHi]`.
4. Any two points `x < x'` with `Γ = (x' - x) + |t_{x'} - t_x| < 1 / m` contradict the reflected
   exclusion (yielding countability of the section), and on a signed axis satisfy
   `Γ log(1/Γ) / m ≤ |y_{x'} - y_x|` (yielding one-dimensional Lebesgue measure zero).
5. Continuity of `t ↦ g + t • v` at `0` then forces `interior (W_k) = ∅`, hence each `W_k` is
   nowhere dense and `markedMetricSet X L` is meagre.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set Topology
open DifferentialGeometry DifferentialGeometry.SpaceOfMetrics
open scoped ENNReal Topology BigOperators Manifold ContDiff

namespace GenericTypeI

universe u

private lemma real_exp_neg_one_gt_third : (1 : ℝ) / 3 < Real.exp (-1) := by
  have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h2 := one_div_lt_one_div_of_lt (Real.exp_pos 1) h1
  simpa [Real.exp_neg, one_div] using h2

private lemma u_mul_log_inv_mono {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (hv : v ≤ Real.exp (-1)) :
    u * Real.log (1 / u) ≤ v * Real.log (1 / v) := by
  have hmono : MonotoneOn (fun t : ℝ => t * Real.log (1 / t)) (Ioc 0 (Real.exp (-1))) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 (Real.exp (-1)))
    · intro t ht
      have hne : t ≠ 0 := ne_of_gt ht.1
      have hcont : ContinuousAt (fun s : ℝ => s * Real.log (1 / s)) t :=
        continuousAt_id.mul
          ((Real.continuousAt_log (one_div_ne_zero hne)).comp (continuousAt_const.div
            continuousAt_id hne))
      exact hcont.continuousWithinAt
    · intro t ht
      rw [interior_Ioc] at ht
      have hne : t ≠ 0 := ne_of_gt ht.1
      have hd1 : HasDerivAt (fun s : ℝ => 1 / s) (-(1 / t ^ 2)) t := by
        simpa [one_div] using hasDerivAt_inv hne
      have hdlog : HasDerivAt (fun s : ℝ => Real.log (1 / s)) (-(1 / t)) t := by
        have h := hd1.log (one_div_ne_zero hne)
        have heq : -(1 / t ^ 2) / (1 / t) = -(1 / t) := by field_simp [hne]
        rwa [heq] at h
      exact ((hasDerivAt_id t).mul hdlog).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ioc] at ht
      have hne : t ≠ 0 := ne_of_gt ht.1
      have hd1 : HasDerivAt (fun s : ℝ => 1 / s) (-(1 / t ^ 2)) t := by
        simpa [one_div] using hasDerivAt_inv hne
      have hdlog : HasDerivAt (fun s : ℝ => Real.log (1 / s)) (-(1 / t)) t := by
        have h := hd1.log (one_div_ne_zero hne)
        have heq : -(1 / t ^ 2) / (1 / t) = -(1 / t) := by field_simp [hne]
        rwa [heq] at h
      have hprod : HasDerivAt (fun s : ℝ => s * Real.log (1 / s))
          (1 * Real.log (1 / t) + t * -(1 / t)) t :=
        (hasDerivAt_id t).mul hdlog
      rw [hprod.deriv]
      have hsimp : 1 * Real.log (1 / t) + t * -(1 / t) = Real.log (1 / t) - 1 := by
        field_simp [hne]; ring
      rw [hsimp]
      have hgt : Real.exp 1 ≤ 1 / t := by
        have hle : t ≤ (Real.exp 1)⁻¹ := by simpa [Real.exp_neg] using ht.2.le
        have h1 := one_div_le_one_div_of_le ht.1 hle
        simpa [one_div] using h1
      have hlog1 : 1 ≤ Real.log (1 / t) := by
        have h := Real.log_le_log (Real.exp_pos 1) hgt
        rwa [Real.log_exp] at h
      linarith
  exact hmono ⟨hu, le_trans huv hv⟩ ⟨lt_of_lt_of_le hu huv, hv⟩ huv

private lemma le_div_log_of_mul_log_le {u d : ℝ}
    (hu0 : 0 < u) (hu1 : u < Real.exp (-1)) (hd0 : 0 < d) (hd1 : d < Real.exp (-1))
    (h : u * Real.log (1 / u) ≤ d) :
    u ≤ d / Real.log (1 / d) := by
  have hlog_u_gt1 : 1 < Real.log (1 / u) := by
    have h1 : Real.exp 1 < 1 / u := by
      have hu' : u < (Real.exp 1)⁻¹ := by simpa [Real.exp_neg] using hu1
      simpa [one_div] using one_div_lt_one_div_of_lt hu0 hu'
    have h2 := Real.log_lt_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  have hu_le_d : u ≤ d := by
    calc u = u * 1 := (mul_one u).symm
      _ ≤ u * Real.log (1 / u) := mul_le_mul_of_nonneg_left hlog_u_gt1.le hu0.le
      _ ≤ d := h
  have hlog_d_gt1 : 1 < Real.log (1 / d) := by
    have h1 : Real.exp 1 < 1 / d := by
      have hd' : d < (Real.exp 1)⁻¹ := by simpa [Real.exp_neg] using hd1
      simpa [one_div] using one_div_lt_one_div_of_lt hd0 hd'
    have h2 := Real.log_lt_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  have hlog_le : Real.log (1 / d) ≤ Real.log (1 / u) :=
    Real.log_le_log (one_div_pos.mpr hd0) (one_div_le_one_div_of_le hu0 hu_le_d)
  have hmul : u * Real.log (1 / d) ≤ d :=
    le_trans (mul_le_mul_of_nonneg_left hlog_le hu0.le) h
  exact (le_div_iff₀ (lt_trans zero_lt_one hlog_d_gt1)).mpr hmul

private lemma volume_eq_zero_of_log_separated
    {A : Set ℝ} {y : ℝ → ℝ} {lo hi : ℝ} {m : ℕ} (hm : 3 ≤ m)
    (hA_diam : ∀ x ∈ A, ∀ x' ∈ A, x < x' → x' - x < Real.exp (-1))
    (hy_mem : ∀ x ∈ A, y x ∈ Icc lo hi)
    (hsep : ∀ x ∈ A, ∀ x' ∈ A, x < x' →
      (x' - x) * Real.log (1 / (x' - x)) ≤ (m : ℝ) * |y x' - y x|) :
    volume A = 0 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  let Llen : ℝ := max 1 (hi - lo)
  have hLlen_pos : 0 < Llen := lt_of_lt_of_le zero_lt_one (le_max_left 1 (hi - lo))
  have hhi_le : hi ≤ lo + Llen := by
    have : hi - lo ≤ Llen := le_max_right 1 (hi - lo)
    linarith
  have hle_eps : ∀ ε : ℝ, 0 < ε → volume A ≤ ENNReal.ofReal ε := by
    intro ε hε
    let K0 : ℝ := Real.exp (max 2 (2 * (m : ℝ) * Llen / ε + 1))
    obtain ⟨N, hN⟩ := exists_nat_gt ((m : ℝ) * Llen * K0)
    have hK0_gt1 : 1 < K0 := by
      dsimp [K0]
      have : (0 : ℝ) < max 2 (2 * (m : ℝ) * Llen / ε + 1) :=
        lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      exact Real.one_lt_exp_iff.mpr this
    have hN_pos : (0 : ℝ) < (N : ℝ) := lt_trans (by positivity) hN
    let δ : ℝ := Llen / (N : ℝ)
    let d : ℝ := (m : ℝ) * δ
    have hδ_pos : 0 < δ := div_pos hLlen_pos hN_pos
    have hd_pos : 0 < d := mul_pos hm_pos hδ_pos
    have h1div_d : K0 < 1 / d := by
      dsimp [d, δ]
      have hprod : (m : ℝ) * Llen * K0 < (N : ℝ) := hN
      have hdiv : K0 < (N : ℝ) / ((m : ℝ) * Llen) :=
        (lt_div_iff₀ (mul_pos hm_pos hLlen_pos)).mpr (by linarith)
      have heq : 1 / ((m : ℝ) * (Llen / (N : ℝ))) = (N : ℝ) / ((m : ℝ) * Llen) := by
        field_simp [hm_pos.ne', hLlen_pos.ne', hN_pos.ne']
      rwa [heq]
    have hlog_gt : max 2 (2 * (m : ℝ) * Llen / ε + 1) < Real.log (1 / d) := by
      have h := Real.log_lt_log (lt_trans zero_lt_one hK0_gt1) h1div_d
      dsimp [K0] at h
      rwa [Real.log_exp] at h
    have hd_lt_einv : d < Real.exp (-1) := by
      have h1 : (1 : ℝ) < Real.log (1 / d) :=
        lt_of_le_of_lt (le_trans (by norm_num) (le_max_left _ _)) hlog_gt
      have h2 := Real.exp_lt_exp.mpr h1
      rw [Real.exp_log (one_div_pos.mpr hd_pos)] at h2
      have h3 := one_div_lt_one_div_of_lt (Real.exp_pos 1) h2
      simpa [Real.exp_neg, one_div] using h3
    have hlog_pos : 0 < Real.log (1 / d) :=
      lt_of_le_of_lt (le_trans (by norm_num) (le_max_left _ _)) hlog_gt
    let rad : ℝ := d / Real.log (1 / d)
    have hrad_pos : 0 < rad := div_pos hd_pos hlog_pos
    let B : Fin N → Set ℝ := fun j =>
      {x ∈ A | y x ∈ Icc (lo + (j : ℝ) * δ) (lo + ((j : ℕ) + 1 : ℝ) * δ)}
    have hcover : A ⊆ ⋃ j : Fin N, B j := by
      intro x hx
      have hyx := hy_mem x hx
      have hratio_nn : 0 ≤ (y x - lo) / δ := div_nonneg (sub_nonneg.mpr hyx.1) hδ_pos.le
      have hratio_le : (y x - lo) / δ ≤ (N : ℝ) := by
        dsimp [δ]
        rw [div_div_eq_mul_div, div_le_iff₀ hLlen_pos]
        have : y x - lo ≤ Llen := by linarith [hyx.2, hhi_le]
        nlinarith
      by_cases htop : y x = lo + Llen
      · have hN_ge1 : 1 ≤ N := by
          by_contra h0
          have : N = 0 := by omega
          subst this; simp at hN_pos
        refine mem_iUnion.mpr ⟨⟨N - 1, by omega⟩, hx, ?_, ?_⟩
        · have hcast : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show N - 1 ≤ N by omega)
          have hNd : (N : ℝ) * δ = Llen := by
            dsimp [δ]; exact mul_div_cancel₀ Llen hN_pos.ne'
          nlinarith [hδ_pos]
        · have hcast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
            have : (N - 1) + 1 = N := by omega
            exact_mod_cast this
          have hNd : (N : ℝ) * δ = Llen := by
            dsimp [δ]; exact mul_div_cancel₀ Llen hN_pos.ne'
          rw [htop, hcast, hNd]
      · have hlt_N : (y x - lo) / δ < (N : ℝ) := by
          dsimp [δ]
          rw [div_div_eq_mul_div, div_lt_iff₀ hLlen_pos]
          have : y x - lo < Llen := lt_of_le_of_ne (by linarith [hyx.2, hhi_le])
            (fun heq => htop (by linarith))
          nlinarith
        let j : ℕ := Nat.floor ((y x - lo) / δ)
        have hj_lt : j < N := (Nat.floor_lt hratio_nn).mpr hlt_N
        refine mem_iUnion.mpr ⟨⟨j, hj_lt⟩, hx, ?_, ?_⟩
        · have hj_le : (j : ℝ) ≤ (y x - lo) / δ := Nat.floor_le hratio_nn
          have := (le_div_iff₀ hδ_pos).mp hj_le
          linarith
        · have hlt_j1 : (y x - lo) / δ < (j : ℝ) + 1 := Nat.lt_floor_add_one _
          have := (div_lt_iff₀ hδ_pos).mp hlt_j1
          linarith
    have hB_vol : ∀ j : Fin N, volume (B j) ≤ ENNReal.ofReal (2 * rad) := by
      intro j
      by_cases hne : (B j).Nonempty
      · obtain ⟨x₀, hx₀⟩ := hne
        have hsub : B j ⊆ Icc (x₀ - rad) (x₀ + rad) := by
          intro x hx
          have hy_diff : |y x - y x₀| ≤ δ := by
            rw [abs_le]
            constructor <;> linarith [hx.2.1, hx.2.2, hx₀.2.1, hx₀.2.2]
          have hdist : |x - x₀| ≤ rad := by
            rcases lt_trichotomy x x₀ with hlt | rfl | hgt
            · have hsep' := hsep x hx.1 x₀ hx₀.1 hlt
              have hle_d : (x₀ - x) * Real.log (1 / (x₀ - x)) ≤ d := by
                have hsym : |y x₀ - y x| ≤ δ := by rwa [abs_sub_comm]
                calc (x₀ - x) * Real.log (1 / (x₀ - x)) ≤ (m : ℝ) * |y x₀ - y x| := hsep'
                  _ ≤ (m : ℝ) * δ := mul_le_mul_of_nonneg_left hsym hm_pos.le
              have hle_r := le_div_log_of_mul_log_le (sub_pos.mpr hlt)
                (hA_diam x hx.1 x₀ hx₀.1 hlt) hd_pos hd_lt_einv hle_d
              rw [abs_of_neg (sub_neg.mpr hlt)]
              linarith
            · rw [sub_self, abs_zero]; exact hrad_pos.le
            · have hsep' := hsep x₀ hx₀.1 x hx.1 hgt
              have hle_d : (x - x₀) * Real.log (1 / (x - x₀)) ≤ d :=
                le_trans hsep' (mul_le_mul_of_nonneg_left hy_diff hm_pos.le)
              have hle_r := le_div_log_of_mul_log_le (sub_pos.mpr hgt)
                (hA_diam x₀ hx₀.1 x hx.1 hgt) hd_pos hd_lt_einv hle_d
              rwa [abs_of_pos (sub_pos.mpr hgt)]
          rw [abs_le] at hdist
          exact ⟨by linarith, by linarith⟩
        calc volume (B j) ≤ volume (Icc (x₀ - rad) (x₀ + rad)) := measure_mono hsub
          _ = ENNReal.ofReal ((x₀ + rad) - (x₀ - rad)) := Real.volume_Icc
          _ = ENNReal.ofReal (2 * rad) := by ring_nf
      · rw [not_nonempty_iff_eq_empty.mp hne, measure_empty]
        exact bot_le
    have hsum_le : (N : ℝ) * (2 * rad) ≤ ε := by
      have heq : (N : ℝ) * (2 * rad) = 2 * (m : ℝ) * Llen / Real.log (1 / d) := by
        dsimp [rad, d, δ]
        field_simp [hN_pos.ne', hlog_pos.ne']
      rw [heq, div_le_iff₀ hlog_pos]
      have h2 : 2 * (m : ℝ) * Llen / ε < Real.log (1 / d) :=
        lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) hlog_gt.le)
      have h3 := (div_lt_iff₀ hε).mp h2
      linarith
    calc volume A ≤ volume (⋃ j : Fin N, B j) := measure_mono hcover
      _ ≤ ∑ j : Fin N, volume (B j) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _j : Fin N, ENNReal.ofReal (2 * rad) := Finset.sum_le_sum fun j _ => hB_vol j
      _ = (N : ℝ≥0∞) * ENNReal.ofReal (2 * rad) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ENNReal.ofReal ((N : ℝ) * (2 * rad)) := by
            rw [ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hsum_le
  by_contra hne
  have hpos : 0 < volume A := pos_iff_ne_zero.mpr hne
  by_cases htop : volume A = ⊤
  · have h1 := hle_eps 1 zero_lt_one
    rw [htop] at h1
    exact absurd h1 (not_le.mpr ENNReal.ofReal_lt_top)
  · have hr_pos : 0 < (volume A).toReal := ENNReal.toReal_pos hne htop
    have hhalf := hle_eps ((volume A).toReal / 2) (by linarith)
    have hback := ENNReal.toReal_mono ENNReal.ofReal_ne_top hhalf
    rw [ENNReal.toReal_ofReal (by linarith)] at hback
    linarith

section MainProof

variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M]

local instance fixedSourceOne : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M :=
  IsManifold.of_le (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) (n := (∞ : ℕ∞ω))
    (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))

local instance fixedSourceMeas : MeasurableSpace M := borel M

local instance fixedSourceBorel : BorelSpace M := ⟨rfl⟩

omit [ConnectedSpace M] in
private lemma tensorCNormSup_le_tensor02Seminorm
    (gRef : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    {k m : ℕ} (hkm : k ≤ m)
    (A : SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) :
    tensorCNormSup gRef k A ≤ tensor02Seminorm gRef isCompact_univ m A := by
  unfold tensorCNormSup
  rw [tensor02Seminorm_apply]
  refine Real.sSup_le ?_ (tensor02SeminormFun_nonneg gRef Set.univ m A)
  rintro r ⟨x, rfl⟩
  exact tensor02CovDerivNormWith_le_tensor02SeminormFun gRef isCompact_univ hkm (Set.mem_univ x) A

omit [CompactSpace M] [T2Space M] [ConnectedSpace M] in
private lemma fastSecant_sub_eq_smul
    (g0 g1 g2 v : SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    {x x' : ℝ} (hxx' : x < x') :
    fastSecant g1 g2 (x' - x) - v =
      (x' - x)⁻¹ • ((g2 - (g0 + x' • v)) - (g1 - (g0 + x • v))) := by
  have hne : x' - x ≠ 0 := sub_ne_zero.mpr hxx'.ne'
  unfold fastSecant
  have hdiff : (g2 - (g0 + x' • v)) - (g1 - (g0 + x • v)) = (g2 - g1) - (x' - x) • v := by
    rw [sub_smul]
    abel
  rw [hdiff]
  rw [smul_sub (x' - x)⁻¹ (g2 - g1) ((x' - x) • v), smul_smul, inv_mul_cancel₀ hne, one_smul]

/-- Good source witnesses at level `k` (`m = k + 3`): those having no violating target witness
at scale `< 1 / m`, `C^m` secant error `< 1 / m`, and (on a signed axis) arc gap
`< γ log(1/γ) / m`. -/
private def WitnessGood (X : CylinderExponents)
    (L : Marking X (M := M))
    (k : ℕ) (w : MarkedWitness X L) : Prop :=
  let m : ℕ := k + 3
  ¬ ∃ (w' : MarkedWitness X L) (ell : ℝ), 0 < ell ∧
      let γ : ℝ := ell + |w'.T - w.T|
      γ < 1 / (m : ℝ) ∧
      tensor02Seminorm L.background isCompact_univ m
        (fastSecant w.metric.toSymmTensor02Field w'.metric.toSymmTensor02Field ell - L.tensor) <
        1 / (m : ℝ) ∧
      (¬ L.kind.isReflected →
        ∀ y y' : ℝ, w.mark_arc = some y → w'.mark_arc = some y' →
          |y' - y| < γ * Real.log (1 / γ) / (m : ℝ))

private def closedPiece (X : CylinderExponents)
    (L : Marking X (M := M))
    (k : ℕ) : Set (Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) :=
  closure {g | ∃ w : MarkedWitness X L, WitnessGood X L k w ∧ w.metric = g}

private lemma markedMetricSet_subset_iUnion_closedPiece (X : CylinderExponents)
    (L : Marking X (M := M))
    (hseq : ∀ w : MarkedWitness X L,
      ¬ ∃ (w_i : ℕ → MarkedWitness X L) (Li : ℕ → ℝ), IsSourceSequence X L w w_i Li) :
    markedMetricSet X L ⊆ ⋃ k : ℕ, closedPiece X L k := by
  rintro g ⟨w, rfl⟩
  by_contra hnot
  have hbad : ∀ k : ℕ, ¬ WitnessGood X L k w := by
    intro k hgood
    exact hnot (mem_iUnion.mpr ⟨k, subset_closure ⟨w, hgood, rfl⟩⟩)
  have hex : ∀ k : ℕ, ∃ (w' : MarkedWitness X L) (ell : ℝ), 0 < ell ∧
      let m : ℕ := k + 3
      let γ : ℝ := ell + |w'.T - w.T|
      γ < 1 / (m : ℝ) ∧
      tensor02Seminorm L.background isCompact_univ m
        (fastSecant w.metric.toSymmTensor02Field w'.metric.toSymmTensor02Field ell - L.tensor) <
        1 / (m : ℝ) ∧
      (¬ L.kind.isReflected →
        ∀ y y' : ℝ, w.mark_arc = some y → w'.mark_arc = some y' →
          |y' - y| < γ * Real.log (1 / γ) / (m : ℝ)) := by
    intro k
    have hk := hbad k
    unfold WitnessGood at hk
    exact not_not.mp hk
  choose w_i Li hLi_pos hγ_lt hsec_lt harc_lt using hex
  refine hseq w ⟨w_i, Li, hLi_pos, ?_, ?_, ?_, ?_⟩
  · refine squeeze_zero (fun k => add_nonneg (hLi_pos k).le (abs_nonneg _))
      (fun k => (hγ_lt k).le) ?_
    have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 3)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [Nat.cast_add, Nat.cast_ofNat] using h1
  · intro d eps heps
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / eps)
    refine Filter.eventually_atTop.mpr ⟨max d N, fun k hk => ?_⟩
    have hdk : d ≤ k + 3 := by omega
    have h1 : 1 / ((k + 3 : ℕ) : ℝ) ≤ eps := by
      have hkN : (N : ℝ) ≤ ((k + 3 : ℕ) : ℝ) := by exact_mod_cast (show N ≤ k + 3 by omega)
      have hlt : 1 / eps < ((k + 3 : ℕ) : ℝ) := lt_of_lt_of_le hN hkN
      have hpos : (0 : ℝ) < ((k + 3 : ℕ) : ℝ) := by positivity
      exact (div_le_iff₀ hpos).mpr (by have := (div_lt_iff₀ heps).mp hlt; linarith)
    exact le_trans (tensorCNormSup_le_tensor02Seminorm L.background hdk _)
      (le_trans (hsec_lt k).le h1)
  · intro hnotref eps heps
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / eps)
    refine Filter.eventually_atTop.mpr ⟨N, fun k hk => ?_⟩
    intro y y' hy' hy
    have hlt := harc_lt k hnotref y y' hy hy'
    have hγ_pos : 0 < Li k + |(w_i k).T - w.T| :=
      lt_of_lt_of_le (hLi_pos k) (le_add_of_nonneg_right (abs_nonneg _))
    have hγ_lt1 : Li k + |(w_i k).T - w.T| < 1 := by
      have hm1 : (1 : ℝ) / ((k + 3 : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity : (0 : ℝ) < ((k + 3 : ℕ) : ℝ))]
        exact_mod_cast (show 1 ≤ k + 3 by omega)
      exact lt_of_lt_of_le (hγ_lt k) hm1
    have hlog_nn : 0 ≤ Real.log (1 / (Li k + |(w_i k).T - w.T|)) :=
      Real.log_nonneg ((one_le_div hγ_pos).mpr hγ_lt1.le)
    have h1 : 1 / ((k + 3 : ℕ) : ℝ) ≤ eps := by
      have hkN : (N : ℝ) ≤ ((k + 3 : ℕ) : ℝ) := by exact_mod_cast (show N ≤ k + 3 by omega)
      have hlt' : 1 / eps < ((k + 3 : ℕ) : ℝ) := lt_of_lt_of_le hN hkN
      have hpos : (0 : ℝ) < ((k + 3 : ℕ) : ℝ) := by positivity
      exact (div_le_iff₀ hpos).mpr (by have := (div_lt_iff₀ heps).mp hlt'; linarith)
    calc |y' - y| ≤ (Li k + |(w_i k).T - w.T|) * Real.log (1 / (Li k + |(w_i k).T - w.T|)) /
          ((k + 3 : ℕ) : ℝ) := hlt.le
      _ = (1 / ((k + 3 : ℕ) : ℝ)) *
          ((Li k + |(w_i k).T - w.T|) * Real.log (1 / (Li k + |(w_i k).T - w.T|))) := by ring
      _ ≤ eps * ((Li k + |(w_i k).T - w.T|) * Real.log (1 / (Li k + |(w_i k).T - w.T|))) :=
          mul_le_mul_of_nonneg_right h1 (mul_nonneg hγ_pos.le hlog_nn)
      _ = eps * (Li k + |(w_i k).T - w.T|) * Real.log (1 / (Li k + |(w_i k).T - w.T|)) := by ring
  · intro _ r hr
    exact Filter.Eventually.of_forall fun k => (w_i k).reflected_mark r hr

private lemma exists_approx_limits (X : CylinderExponents)
    (L : Marking X (M := M))
    (k : ℕ) {g₀ : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M} (hg₀ : g₀ ∈ closedPiece X L k) :
    ∃ (wseq : ℕ → MarkedWitness X L) (tLim : ℝ),
      (∀ j, WitnessGood X L k (wseq j)) ∧
      Tendsto (fun j => (wseq j).metric) atTop (𝓝 g₀) ∧
      tLim ∈ Icc (L.Tminus : ℝ) (L.Tplus : ℝ) ∧
      Tendsto (fun j => (wseq j).T) atTop (𝓝 tLim) ∧
      ∀ s : SignedAxisData M, L.signed = some s →
        ∃ (yseq : ℕ → ℝ) (yLim : ℝ),
          (∀ j, (wseq j).mark_arc = some (yseq j)) ∧
          yLim ∈ Icc (s.arcLo : ℝ) (s.arcHi : ℝ) ∧
          Tendsto yseq atTop (𝓝 yLim) := by
  obtain ⟨gseq, hg_mem, hg_lim⟩ := mem_closure_iff_seq_limit.mp hg₀
  choose w0 hw0_good hw0_eq using fun j => hg_mem j
  have hw0_lim : Tendsto (fun j => (w0 j).metric) atTop (𝓝 g₀) := by
    simpa [hw0_eq] using hg_lim
  obtain ⟨tLim, htLim_mem, φ₁, hφ₁_mono, ht_lim⟩ :=
    isCompact_Icc.tendsto_subseq (fun j => (w0 j).T_mem)
  cases hs_eq : L.signed with
  | none =>
    refine ⟨fun j => w0 (φ₁ j), tLim, fun j => hw0_good (φ₁ j),
      hw0_lim.comp hφ₁_mono.tendsto_atTop, htLim_mem, ht_lim, fun s hs => by cases hs⟩
  | some s =>
    have hy0_ex : ∀ j, ∃ y : ℝ,
        (w0 (φ₁ j)).mark_arc = some y ∧ y ∈ Icc (s.arcLo : ℝ) (s.arcHi : ℝ) := by
      intro j
      obtain ⟨_, ⟨_, y, _, hy_arc, _, hlo, hhi, _⟩, _⟩ := (w0 (φ₁ j)).signed_mark s hs_eq
      exact ⟨y, hy_arc, hlo, hhi⟩
    choose y0 hy0_arc hy0_mem using hy0_ex
    obtain ⟨yLim, hyLim_mem, φ₂, hφ₂_mono, hy_lim⟩ := isCompact_Icc.tendsto_subseq hy0_mem
    refine ⟨fun j => w0 (φ₁ (φ₂ j)), tLim, fun j => hw0_good (φ₁ (φ₂ j)),
      (hw0_lim.comp hφ₁_mono.tendsto_atTop).comp hφ₂_mono.tendsto_atTop,
      htLim_mem, ht_lim.comp hφ₂_mono.tendsto_atTop, fun s' hs' => ?_⟩
    cases hs'
    exact ⟨fun j => y0 (φ₂ j), yLim, fun j => hy0_arc (φ₂ j), hyLim_mem, hy_lim⟩

private lemma pair_exclusion_on_line (X : CylinderExponents)
    (L : Marking X (M := M))
    (k : ℕ) (g : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    {x x' t₁ t₂ : ℝ} (hxx' : x < x')
    (hx : IsPosDefTensor02 (g.toSymmTensor02Field + x • L.tensor))
    (hx' : IsPosDefTensor02 (g.toSymmTensor02Field + x' • L.tensor))
    {w₁ w₂ : ℕ → MarkedWitness X L}
    (hw₁_good : ∀ j, WitnessGood X L k (w₁ j))
    (hw₁_lim : Tendsto (fun j => (w₁ j).metric) atTop (𝓝 (Met.addSmul g L.tensor x hx)))
    (hw₂_lim : Tendsto (fun j => (w₂ j).metric) atTop (𝓝 (Met.addSmul g L.tensor x' hx')))
    (ht₁ : Tendsto (fun j => (w₁ j).T) atTop (𝓝 t₁))
    (ht₂ : Tendsto (fun j => (w₂ j).T) atTop (𝓝 t₂))
    (hΓ : (x' - x) + |t₂ - t₁| < 1 / ((k + 3 : ℕ) : ℝ)) :
    (L.kind.isReflected → False) ∧
    (∀ s : SignedAxisData M, L.signed = some s →
      ∀ (y₁s y₂s : ℕ → ℝ) (y₁ y₂ : ℝ),
        (∀ j, (w₁ j).mark_arc = some (y₁s j)) →
        (∀ j, (w₂ j).mark_arc = some (y₂s j)) →
        Tendsto y₁s atTop (𝓝 y₁) → Tendsto y₂s atTop (𝓝 y₂) →
        ((x' - x) + |t₂ - t₁|) * Real.log (1 / ((x' - x) + |t₂ - t₁|)) / ((k + 3 : ℕ) : ℝ) ≤
          |y₂ - y₁|) := by
  let m : ℕ := k + 3
  let ell : ℝ := x' - x
  have hell_pos : 0 < ell := sub_pos.mpr hxx'
  let Γ : ℝ := ell + |t₂ - t₁|
  have hΓ_pos : 0 < Γ := lt_of_lt_of_le hell_pos (le_add_of_nonneg_right (abs_nonneg _))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  -- Convergence of γ_j = ell + |T(w₂ j) - T(w₁ j)| → Γ < 1/m
  have hγ_lim : Tendsto (fun j => ell + |(w₂ j).T - (w₁ j).T|) atTop (𝓝 Γ) :=
    tendsto_const_nhds.add ((ht₂.sub ht₁).abs)
  have hγ_ev : ∀ᶠ j in atTop, ell + |(w₂ j).T - (w₁ j).T| < 1 / (m : ℝ) :=
    hγ_lim.eventually (Iio_mem_nhds hΓ)
  -- Convergence of C^m seminorm of (w₂ j - w₁ j)/ell - v to 0
  have hsym₁ : Tendsto (fun j => (w₁ j).metric.toSymmTensor02Field) atTop
      (𝓝 (g.toSymmTensor02Field + x • L.tensor)) := by
    have h := (Met.isEmbedding_toSymmTensor02Field.continuous.tendsto _).comp hw₁_lim
    simpa [Function.comp_def, Met.toSymmTensor02Field_addSmul] using h
  have hsym₂ : Tendsto (fun j => (w₂ j).metric.toSymmTensor02Field) atTop
      (𝓝 (g.toSymmTensor02Field + x' • L.tensor)) := by
    have h := (Met.isEmbedding_toSymmTensor02Field.continuous.tendsto _).comp hw₂_lim
    simpa [Function.comp_def, Met.toSymmTensor02Field_addSmul] using h
  have hnorm₁ := (SymmTensor02Field.tendsto_iff_compact L.background).mp hsym₁ m
  have hnorm₂ := (SymmTensor02Field.tendsto_iff_compact L.background).mp hsym₂ m
  have hsec_lim : Tendsto (fun j =>
      tensor02Seminorm L.background isCompact_univ m
        (fastSecant (w₁ j).metric.toSymmTensor02Field (w₂ j).metric.toSymmTensor02Field ell -
          L.tensor)) atTop (𝓝 0) := by
    let ub : ℕ → ℝ := fun j =>
      ell⁻¹ * (tensor02Seminorm L.background isCompact_univ m
          ((w₂ j).metric.toSymmTensor02Field - (g.toSymmTensor02Field + x' • L.tensor)) +
        tensor02Seminorm L.background isCompact_univ m
          ((w₁ j).metric.toSymmTensor02Field - (g.toSymmTensor02Field + x • L.tensor)))
    have hub_lim : Tendsto ub atTop (𝓝 0) := by
      have h0 : Tendsto (fun j =>
          ell⁻¹ * (tensor02SeminormFun L.background Set.univ m
              ((w₂ j).metric.toSymmTensor02Field - (g.toSymmTensor02Field + x' • L.tensor)) +
            tensor02SeminormFun L.background Set.univ m
              ((w₁ j).metric.toSymmTensor02Field - (g.toSymmTensor02Field + x • L.tensor))))
          atTop (𝓝 (ell⁻¹ * (0 + 0))) :=
        (hnorm₂.add hnorm₁).const_mul ell⁻¹
      simpa [ub, tensor02Seminorm_apply] using h0
    refine squeeze_zero (fun j => apply_nonneg _ _) (fun j => ?_) hub_lim
    rw [fastSecant_sub_eq_smul g.toSymmTensor02Field _ _ L.tensor hxx',
      map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hell_pos)]
    exact mul_le_mul_of_nonneg_left
      (map_sub_le_add (tensor02Seminorm L.background isCompact_univ m) _ _)
      (inv_pos.mpr hell_pos).le
  have hsec_ev : ∀ᶠ j in atTop,
      tensor02Seminorm L.background isCompact_univ m
        (fastSecant (w₁ j).metric.toSymmTensor02Field (w₂ j).metric.toSymmTensor02Field ell -
          L.tensor) < 1 / (m : ℝ) :=
    hsec_lim.eventually (Iio_mem_nhds (one_div_pos.mpr hm_pos))
  constructor
  · intro href
    obtain ⟨j, hjγ, hjsec⟩ := (hγ_ev.and hsec_ev).exists
    exact hw₁_good j ⟨w₂ j, ell, hell_pos, hjγ, hjsec, fun hnr => absurd href hnr⟩
  · intro s hs y₁s y₂s y₁ y₂ hy₁ hy₂ hy₁_lim hy₂_lim
    by_contra hlt
    push Not at hlt
    have hnotref : ¬ L.kind.isReflected := by
      intro href
      have hnone := (L.kind_consistent.1 href).1
      rw [hs] at hnone
      cases hnone
    have hrhs_lim : Tendsto (fun j =>
        (ell + |(w₂ j).T - (w₁ j).T|) *
          Real.log (1 / (ell + |(w₂ j).T - (w₁ j).T|)) / (m : ℝ)) atTop
        (𝓝 (Γ * Real.log (1 / Γ) / (m : ℝ))) := by
      have hlog : Tendsto (fun j => Real.log (1 / (ell + |(w₂ j).T - (w₁ j).T|))) atTop
          (𝓝 (Real.log (1 / Γ))) :=
        (Real.continuousAt_log (one_div_ne_zero hΓ_pos.ne')).tendsto.comp
          (tendsto_const_nhds.div hγ_lim hΓ_pos.ne')
      exact (hγ_lim.mul hlog).div_const (m : ℝ)
    have hgap_lim : Tendsto (fun j =>
        |y₂s j - y₁s j| - (ell + |(w₂ j).T - (w₁ j).T|) *
          Real.log (1 / (ell + |(w₂ j).T - (w₁ j).T|)) / (m : ℝ)) atTop
        (𝓝 (|y₂ - y₁| - Γ * Real.log (1 / Γ) / (m : ℝ))) :=
      (hy₂_lim.sub hy₁_lim).abs.sub hrhs_lim
    have hgap_ev : ∀ᶠ j in atTop,
        |y₂s j - y₁s j| < (ell + |(w₂ j).T - (w₁ j).T|) *
          Real.log (1 / (ell + |(w₂ j).T - (w₁ j).T|)) / (m : ℝ) := by
      filter_upwards [hgap_lim.eventually (Iio_mem_nhds (sub_neg.mpr hlt))] with j hj
      linarith
    obtain ⟨j, ⟨hjγ, hjsec⟩, hjgap⟩ := ((hγ_ev.and hsec_ev).and hgap_ev).exists
    refine hw₁_good j ⟨w₂ j, ell, hell_pos, hjγ, hjsec, fun _ y y' hya hya' => ?_⟩
    rw [hy₁ j] at hya
    rw [hy₂ j] at hya'
    cases hya
    cases hya'
    exact hjgap

private lemma section_props (X : CylinderExponents)
    (L : Marking X (M := M))
    (k : ℕ) (g : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) :
    let S := {t : ℝ | ∃ h : IsPosDefTensor02 (g.toSymmTensor02Field + t • L.tensor),
      Met.addSmul g L.tensor t h ∈ closedPiece X L k}
    volume S = 0 ∧ (L.kind = CylinderType.reflected → S.Countable) := by
  classical
  intro S
  let m : ℕ := k + 3
  have hm3 : 3 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  let r : ℝ := 1 / (4 * (m : ℝ))
  have hr_pos : 0 < r := by positivity
  have h2r_lt : 2 * r < 1 / (m : ℝ) := by
    dsimp [r]
    have : (2 : ℝ) * (1 / (4 * (m : ℝ))) = 1 / (2 * (m : ℝ)) := by field_simp [hm_pos.ne']; ring
    rw [this]
    exact one_div_lt_one_div_of_lt hm_pos (by linarith)
  have h1m_lt_einv : 1 / (m : ℝ) < Real.exp (-1) := by
    have hle : (1 : ℝ) / (m : ℝ) ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm3)
    exact lt_of_le_of_lt hle real_exp_neg_one_gt_third
  have hchoice : ∀ x : S,
      ∃ (hx : IsPosDefTensor02 (g.toSymmTensor02Field + x.1 • L.tensor))
        (wseq : ℕ → MarkedWitness X L) (tLim : ℝ),
        (∀ j, WitnessGood X L k (wseq j)) ∧
        Tendsto (fun j => (wseq j).metric) atTop (𝓝 (Met.addSmul g L.tensor x.1 hx)) ∧
        tLim ∈ Icc (L.Tminus : ℝ) (L.Tplus : ℝ) ∧
        Tendsto (fun j => (wseq j).T) atTop (𝓝 tLim) ∧
        ∀ s : SignedAxisData M, L.signed = some s →
          ∃ (yseq : ℕ → ℝ) (yLim : ℝ),
            (∀ j, (wseq j).mark_arc = some (yseq j)) ∧
            yLim ∈ Icc (s.arcLo : ℝ) (s.arcHi : ℝ) ∧
            Tendsto yseq atTop (𝓝 yLim) := by
    intro x
    obtain ⟨hx, hmem⟩ := x.2
    obtain ⟨wseq, tLim, h1, h2, h3, h4, h5⟩ := exists_approx_limits X L k hmem
    exact ⟨hx, wseq, tLim, h1, h2, h3, h4, h5⟩
  choose hx wseq tLim hw_good hw_lim ht_mem ht_lim hy_ex using hchoice
  let tVal : ℝ → ℝ := fun x => if hxS : x ∈ S then tLim ⟨x, hxS⟩ else 0
  let A : ℤ × ℤ → Set ℝ := fun pq =>
    {x ∈ S | x ∈ Ico ((pq.1 : ℝ) * r) (((pq.1 : ℝ) + 1) * r) ∧
      tVal x ∈ Ico ((pq.2 : ℝ) * r) (((pq.2 : ℝ) + 1) * r)}
  have hS_eq : S = ⋃ pq : ℤ × ℤ, A pq := by
    ext x
    constructor
    · intro hxS
      refine mem_iUnion.mpr ⟨(⌊x / r⌋, ⌊tVal x / r⌋), hxS, ?_, ?_⟩
      · constructor
        · have h := Int.floor_le (x / r)
          exact (le_div_iff₀ hr_pos).mp h
        · have h := Int.lt_floor_add_one (x / r)
          exact (div_lt_iff₀ hr_pos).mp h
      · constructor
        · have h := Int.floor_le (tVal x / r)
          exact (le_div_iff₀ hr_pos).mp h
        · have h := Int.lt_floor_add_one (tVal x / r)
          exact (div_lt_iff₀ hr_pos).mp h
    · intro hxU
      obtain ⟨pq, hxA⟩ := mem_iUnion.mp hxU
      exact hxA.1
  have hA_gamma : ∀ (pq : ℤ × ℤ) {x x' : ℝ} (hxA : x ∈ A pq) (hx'A : x' ∈ A pq), x < x' →
      (x' - x) + |tLim ⟨x', hx'A.1⟩ - tLim ⟨x, hxA.1⟩| < 1 / (m : ℝ) := by
    intro pq x x' hxA hx'A hxx'
    have hx_diff : x' - x < r := by linarith [hxA.2.1.1, hx'A.2.1.2]
    have ht_eq1 : tVal x = tLim ⟨x, hxA.1⟩ := dite_eq_left hxA.1
    have ht_eq2 : tVal x' = tLim ⟨x', hx'A.1⟩ := dite_eq_left hx'A.1
    have ht_diff : |tLim ⟨x', hx'A.1⟩ - tLim ⟨x, hxA.1⟩| < r := by
      rw [← ht_eq1, ← ht_eq2, abs_lt]
      constructor <;> linarith [hxA.2.2.1, hxA.2.2.2, hx'A.2.2.1, hx'A.2.2.2]
    linarith
  by_cases href : L.kind.isReflected
  · have hA_cnt : ∀ pq : ℤ × ℤ, (A pq).Countable := by
      intro pq
      refine Set.Subsingleton.countable ?_
      intro x hxA x' hx'A
      rcases lt_trichotomy x x' with hlt | rfl | hgt
      · exfalso
        have hΓ := hA_gamma pq hxA hx'A hlt
        exact (pair_exclusion_on_line X L k g hlt (hx ⟨x, hxA.1⟩) (hx ⟨x', hx'A.1⟩)
          (hw_good ⟨x, hxA.1⟩) (hw_lim ⟨x, hxA.1⟩) (hw_lim ⟨x', hx'A.1⟩)
          (ht_lim ⟨x, hxA.1⟩) (ht_lim ⟨x', hx'A.1⟩) hΓ).1 href
      · rfl
      · exfalso
        have hΓ := hA_gamma pq hx'A hxA hgt
        exact (pair_exclusion_on_line X L k g hgt (hx ⟨x', hx'A.1⟩) (hx ⟨x, hxA.1⟩)
          (hw_good ⟨x', hx'A.1⟩) (hw_lim ⟨x', hx'A.1⟩) (hw_lim ⟨x, hxA.1⟩)
          (ht_lim ⟨x', hx'A.1⟩) (ht_lim ⟨x, hxA.1⟩) hΓ).1 href
    have hS_cnt : S.Countable := by
      rw [hS_eq]
      exact Set.countable_iUnion hA_cnt
    exact ⟨hS_cnt.measure_zero volume, fun _ => hS_cnt⟩
  · have hsigned_some : L.signed.isSome := L.kind_consistent.2 href
    cases hs_eq : L.signed with
    | none => rw [hs_eq] at hsigned_some; simp at hsigned_some
    | some s =>
      choose yseq yLim hy_arc hy_mem hy_lim using fun x : S => hy_ex x s hs_eq
      let yVal : ℝ → ℝ := fun x => if hxS : x ∈ S then yLim ⟨x, hxS⟩ else (s.arcLo : ℝ)
      have hA_vol : ∀ pq : ℤ × ℤ, volume (A pq) = 0 := by
        intro pq
        refine volume_eq_zero_of_log_separated (y := yVal) (lo := (s.arcLo : ℝ))
          (hi := (s.arcHi : ℝ)) hm3 ?_ ?_ ?_
        · intro x hxA x' hx'A hlt
          have hΓ := hA_gamma pq hxA hx'A hlt
          have hle : x' - x ≤ (x' - x) + |tLim ⟨x', hx'A.1⟩ - tLim ⟨x, hxA.1⟩| :=
            le_add_of_nonneg_right (abs_nonneg _)
          exact lt_trans (lt_of_le_of_lt hle hΓ) h1m_lt_einv
        · intro x hxA
          have : yVal x = yLim ⟨x, hxA.1⟩ := dite_eq_left hxA.1
          rw [this]
          exact hy_mem ⟨x, hxA.1⟩
        · intro x hxA x' hx'A hlt
          have hΓ := hA_gamma pq hxA hx'A hlt
          have hp := (pair_exclusion_on_line X L k g hlt (hx ⟨x, hxA.1⟩) (hx ⟨x', hx'A.1⟩)
            (hw_good ⟨x, hxA.1⟩) (hw_lim ⟨x, hxA.1⟩) (hw_lim ⟨x', hx'A.1⟩)
            (ht_lim ⟨x, hxA.1⟩) (ht_lim ⟨x', hx'A.1⟩) hΓ).2 s hs_eq
            (yseq ⟨x, hxA.1⟩) (yseq ⟨x', hx'A.1⟩) (yLim ⟨x, hxA.1⟩) (yLim ⟨x', hx'A.1⟩)
            (hy_arc ⟨x, hxA.1⟩) (hy_arc ⟨x', hx'A.1⟩) (hy_lim ⟨x, hxA.1⟩) (hy_lim ⟨x', hx'A.1⟩)
          have hΓ_le_einv : (x' - x) + |tLim ⟨x', hx'A.1⟩ - tLim ⟨x, hxA.1⟩| ≤ Real.exp (-1) :=
            (lt_trans hΓ h1m_lt_einv).le
          have hmono := u_mul_log_inv_mono (sub_pos.mpr hlt)
            (le_add_of_nonneg_right (abs_nonneg _)) hΓ_le_einv
          have hy1 : yVal x = yLim ⟨x, hxA.1⟩ := dite_eq_left hxA.1
          have hy2 : yVal x' = yLim ⟨x', hx'A.1⟩ := dite_eq_left hx'A.1
          rw [hy1, hy2]
          have hmul := (div_le_iff₀ hm_pos).mp hp
          linarith
      have hS_vol : volume S = 0 := by
        rw [hS_eq]
        exact measure_iUnion_null hA_vol
      refine ⟨hS_vol, fun hkind => ?_⟩
      exfalso
      apply href
      rw [hkind]
      trivial

private lemma interior_closedPiece_eq_empty (X : CylinderExponents)
    (L : Marking X (M := M)) (k : ℕ) :
    interior (closedPiece X L k) = ∅ := by
  classical
  by_contra hne
  obtain ⟨g, hg⟩ := Set.nonempty_iff_ne_empty.mpr hne
  obtain ⟨δ₁, hδ₁, hpd⟩ := Met.exists_pos_ball_isPosDef g L.tensor
  let f : ℝ → Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M := fun t =>
    if ht : IsPosDefTensor02 (g.toSymmTensor02Field + t • L.tensor) then
      Met.addSmul g L.tensor t ht
    else g
  have hf_eq : ∀ t ∈ Metric.ball (0 : ℝ) δ₁,
      (f t).toSymmTensor02Field = g.toSymmTensor02Field + t • L.tensor := by
    intro t ht
    have hpt : IsPosDefTensor02 (g.toSymmTensor02Field + t • L.tensor) := hpd t ht
    dsimp [f]
    rw [dite_eq_left hpt, Met.toSymmTensor02Field_addSmul]
  have hf_cont : ContinuousOn f (Metric.ball (0 : ℝ) δ₁) :=
    Met.continuousOn_of_eq_addSmul g L.tensor f hf_eq
  have hf0 : f 0 = g := by
    apply Met.toSymmTensor02Field_injective
    rw [hf_eq 0 (Metric.mem_ball_self hδ₁), zero_smul, add_zero]
  have hf_cont0 : ContinuousAt f 0 :=
    hf_cont.continuousAt (Metric.ball_mem_nhds 0 hδ₁)
  have hmem0 : f 0 ∈ interior (closedPiece X L k) := by rw [hf0]; exact hg
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), f t ∈ interior (closedPiece X L k) :=
    hf_cont0.eventually (isOpen_interior.mem_nhds hmem0)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ₂, hδ₂, h2⟩ := hev
  let δ : ℝ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁ hδ₂
  let S := {t : ℝ | ∃ h : IsPosDefTensor02 (g.toSymmTensor02Field + t • L.tensor),
    Met.addSmul g L.tensor t h ∈ closedPiece X L k}
  have hIoo_sub : Ioo (-δ) δ ⊆ S := by
    intro t ht
    have hdist : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_lt]
      exact ht
    have h1 : t ∈ Metric.ball (0 : ℝ) δ₁ := lt_of_lt_of_le hdist (min_le_left _ _)
    have hpt : IsPosDefTensor02 (g.toSymmTensor02Field + t • L.tensor) := hpd t h1
    have hmem_int : f t ∈ interior (closedPiece X L k) :=
      h2 (lt_of_lt_of_le hdist (min_le_right _ _))
    refine ⟨hpt, ?_⟩
    have hft : f t = Met.addSmul g L.tensor t hpt := by dsimp [f]; rw [dite_eq_left hpt]
    rw [← hft]
    exact interior_subset hmem_int
  have hvol0 : volume S = 0 := (section_props X L k g).1
  have hvol_le : volume (Ioo (-δ) δ) ≤ 0 := by
    rw [← hvol0]
    exact measure_mono hIoo_sub
  rw [Real.volume_Ioo] at hvol_le
  have hpos_vol : (0 : ℝ≥0∞) < ENNReal.ofReal (δ - -δ) :=
    ENNReal.ofReal_pos.mpr (by linarith)
  exact absurd hvol_le (not_le.mpr hpos_vol)

end MainProof

/-- Unconditional proof of the Section 15 stand-alone theorem (`paper/generic-type-i.tex`,
lines 17842–17922): category deduction with the source fixed. -/
theorem sec15_fixed_source_category : Sec15FixedSourceCategoryStatement.{u} := by
  intro M _ _ _ _ _ _ X L _hv hseq
  refine ⟨fun k => closedPiece X L k, fun k => isClosed_closure,
    markedMetricSet_subset_iUnion_closedPiece X L hseq,
    fun k g => (section_props X L k g).1,
    fun hkind k g => (section_props X L k g).2 hkind, ?_⟩
  have hnd : ∀ k : ℕ, IsNowhereDense (closedPiece X L k) := fun k => by
    have hcl : IsClosed (closedPiece X L k) := isClosed_closure
    rw [hcl.isNowhereDense_iff]
    exact interior_closedPiece_eq_empty X L k
  have hmeagre_union : IsMeagre (⋃ k : ℕ, closedPiece X L k) :=
    isMeagre_iUnion fun k => (hnd k).isMeagre
  exact hmeagre_union.mono (markedMetricSet_subset_iUnion_closedPiece X L hseq)

end GenericTypeI

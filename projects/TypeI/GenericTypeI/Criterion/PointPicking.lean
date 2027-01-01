module

public import GenericTypeI.Criterion.Defs
public import DGExt.Geometry.Flow.RicciFlow.Extension.Maximal.SingularityType
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.CurvatureContinuity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extension.Maximal.Flow

/-!
# Type II point picking

This file proves the point-picking step in the proof of Theorem `thm:criterion`(1),
`paper/generic-type-i.tex`, lines 380-389: for a Type II first singularity and times
`T_j ↑ T`, the maximizers `(p_j, t_j)` of `(T_j - t) |Rm|` on `M × [0, T_j]` satisfy
`Q_j = |Rm|(p_j, t_j) → ∞`, `A_j = (T_j - t_j) Q_j → ∞`, `t_j ↑ T`, `Q_j t_j → ∞`, and
the rescaled curvature bound `|Rm_{Q_j g(t_j + s/Q_j)}| ≤ A_j/(A_j - s)`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open Set Filter
open scoped Manifold ContDiff Topology ENNReal

namespace GenericTypeI

open Criterion (E3 I3)

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M]
  [IsManifold I3 ∞ M] [IsManifold I3 1 M] [CompactSpace M] [T2Space M]

/-- The curvature norm is jointly continuous in time and space on the maximal flow domain. -/
theorem continuousOn_curvatureNormAt_joint
    (g0 : SmoothRiemannianMetric I3 M) (hfin : maximalTime g0 < ⊤) :
    ContinuousOn (fun z : ℝ × M => curvatureNormAt g0 z.1 z.2)
      (Ico 0 (maximalTime g0).toReal ×ˢ (univ : Set M)) := by
  obtain ⟨P, -⟩ := exists_flowTo_at_maximalTime_of_lt_top (I := I3) (M := M) g0 hfin
  refine (P.isSolution.continuousOn_riemannNorm).congr ?_
  intro z hz
  exact (curvatureNormAt_eq_flow (I := I3) (M := M) g0 P hz.1.1 hz.1.2 z.2)

/-- On a time interval contained in the maximal flow domain, the parabolic expression
`(b - t) |Rm|` attains its maximum on the compact set `[0, b] × M`. -/
theorem exists_isMaxOn_curvatureNormAt [Nonempty M]
    (g0 : SmoothRiemannianMetric I3 M) (hfin : maximalTime g0 < ⊤)
    {b : ℝ} (hb0 : 0 ≤ b) (hb : b < (maximalTime g0).toReal) :
    ∃ z : ℝ × M, z ∈ Icc 0 b ×ˢ (univ : Set M) ∧
      IsMaxOn (fun z : ℝ × M => (b - z.1) * curvatureNormAt g0 z.1 z.2)
        (Icc 0 b ×ˢ (univ : Set M)) z := by
  have hcont : ContinuousOn (fun z : ℝ × M => (b - z.1) * curvatureNormAt g0 z.1 z.2)
      (Icc 0 b ×ˢ (univ : Set M)) := by
    refine ContinuousOn.mul (continuous_const.sub continuous_fst).continuousOn ?_
    exact (continuousOn_curvatureNormAt_joint g0 hfin).mono fun z hz =>
      ⟨⟨hz.1.1, lt_of_le_of_lt hz.1.2 hb⟩, hz.2⟩
  exact IsCompact.exists_isMaxOn (isCompact_Icc.prod isCompact_univ)
    (Set.Nonempty.prod ⟨0, le_rfl, hb0⟩ Set.univ_nonempty) hcont

/-- The curvature norm is bounded on every compact time interval contained in the maximal
flow domain. -/
theorem exists_curvatureNormAt_bound
    (g0 : SmoothRiemannianMetric I3 M) (hfin : maximalTime g0 < ⊤)
    {b : ℝ} (hb : b < (maximalTime g0).toReal) :
    ∃ K : ℝ, ∀ z : ℝ × M, 0 ≤ z.1 → z.1 ≤ b → curvatureNormAt g0 z.1 z.2 ≤ K := by
  by_cases hb0 : 0 ≤ b
  · have hcont : ContinuousOn (fun z : ℝ × M => curvatureNormAt g0 z.1 z.2)
        (Icc 0 b ×ˢ (univ : Set M)) :=
      (continuousOn_curvatureNormAt_joint g0 hfin).mono fun z hz =>
        ⟨⟨hz.1.1, lt_of_le_of_lt hz.1.2 hb⟩, hz.2⟩
    obtain ⟨K, hK⟩ := IsCompact.exists_bound_of_continuousOn
      (isCompact_Icc.prod isCompact_univ) hcont
    refine ⟨K, fun z hz0 hzb => ?_⟩
    have h := hK z ⟨⟨hz0, hzb⟩, mem_univ _⟩
    simpa [Real.norm_eq_abs, abs_of_nonneg (curvatureNormAt_nonneg g0 z.1 z.2)] using h
  · exact ⟨0, fun z hz0 hzb => absurd (le_trans hz0 hzb) hb0⟩

/-- **Type II point picking** (`paper/generic-type-i.tex`, lines 382-389).

For a finite-time Type II singularity and any sequence `T_j ↑ T` of regular times, the
maximizers `(p_j, t_j)` of `(T_j - t) |Rm|` on `M × [0, T_j]` satisfy all the properties
used in the paper: `Q_j = |Rm|(p_j, t_j) → ∞`, `A_j = (T_j - t_j) Q_j → ∞`, `t_j → T`,
`Q_j t_j → ∞`, and the rescaled curvature bound. -/
theorem typeII_point_picking [Nonempty M]
    (g0 : SmoothRiemannianMetric I3 M)
    (hII : HasTypeIISingularity (I := I3) (M := M) g0)
    (Tj : ℕ → ℝ) (hTj0 : ∀ j, 0 ≤ Tj j)
    (hTjT : ∀ j, Tj j < (maximalTime g0).toReal)
    (hTj : Tendsto Tj atTop (𝓝 (maximalTime g0).toReal)) :
    ∃ (p : ℕ → M) (t : ℕ → ℝ) (Q A : ℕ → ℝ),
      (∀ j, 0 ≤ t j ∧ t j ≤ Tj j) ∧
      (∀ j, Q j = curvatureNormAt g0 (t j) (p j)) ∧
      (∀ j, A j = (Tj j - t j) * Q j) ∧
      (∀ j, ∀ z : ℝ × M, 0 ≤ z.1 → z.1 ≤ Tj j →
        (Tj j - z.1) * curvatureNormAt g0 z.1 z.2 ≤ A j) ∧
      (∀ j, 0 ≤ Q j) ∧
      Tendsto Q atTop atTop ∧
      Tendsto A atTop atTop ∧
      Tendsto t atTop (𝓝 (maximalTime g0).toReal) ∧
      Tendsto (fun j => Q j * t j) atTop atTop ∧
      (∀ j, ∀ s : ℝ, -Q j * t j ≤ s → s < A j →
        (Q j)⁻¹ * curvatureNormAt g0 (t j + s / Q j) (p j) ≤ A j / (A j - s)) := by
  classical
  have hfin : maximalTime g0 < ⊤ := hII.1
  let T : ℝ := (maximalTime g0).toReal
  have hTpos : 0 < T := by
    dsimp only [T]
    exact ENNReal.toReal_pos (maximalTime_pos g0).ne' hfin.ne
  have hTjT' : ∀ j, Tj j < T := hTjT
  have hTj' : Tendsto Tj atTop (𝓝 T) := hTj
  choose z hzmem hzmax using fun j =>
    exists_isMaxOn_curvatureNormAt (M := M) g0 hfin (hTj0 j) (hTjT' j)
  let t : ℕ → ℝ := fun j => (z j).1
  let p : ℕ → M := fun j => (z j).2
  let Q : ℕ → ℝ := fun j => curvatureNormAt g0 (t j) (p j)
  let A : ℕ → ℝ := fun j => (Tj j - t j) * Q j
  have ht0 : ∀ j, 0 ≤ t j := fun j => (hzmem j).1.1
  have htle : ∀ j, t j ≤ Tj j := fun j => (hzmem j).1.2
  have hQnn : ∀ j, 0 ≤ Q j := fun j => curvatureNormAt_nonneg g0 (t j) (p j)
  have hAeq : ∀ j, A j = (Tj j - t j) * Q j := fun j => rfl
  have hmax : ∀ j, ∀ w : ℝ × M, 0 ≤ w.1 → w.1 ≤ Tj j →
      (Tj j - w.1) * curvatureNormAt g0 w.1 w.2 ≤ A j := by
    intro j w hw0 hwT
    exact hzmax j ⟨⟨hw0, hwT⟩, mem_univ _⟩
  have hAnn : ∀ j, 0 ≤ A j := by
    intro j
    have h : 0 ≤ (Tj j - t j) * Q j := mul_nonneg (by linarith [htle j]) (hQnn j)
    simpa only [A] using h
  have hTj_ub : ∀ᶠ j in atTop, Tj j ≤ T + 1 := by
    have h := hTj'.eventually (eventually_lt_nhds (show T < T + 1 by linarith))
    exact h.mono fun j hj => le_of_lt hj
  have hA : Tendsto A atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    rcases le_total B 0 with hB | hB
    · exact ⟨0, fun j _ => le_trans hB (hAnn j)⟩
    obtain ⟨tB, htB0, htBT, hBlt⟩ := hII.2 (2 * B)
    obtain ⟨xB, hxB, -⟩ := curvatureMax_attained (M := M) g0 tB
    have hbig : 2 * B < (T - tB) * curvatureNormAt g0 tB xB := by
      have h := hBlt
      rw [hxB] at h
      exact h
    have hxBnn : 0 ≤ curvatureNormAt g0 tB xB := curvatureNormAt_nonneg g0 tB xB
    have hev : ∀ᶠ j in atTop, (T + tB) / 2 ≤ Tj j :=
      (hTj'.eventually (eventually_gt_nhds (show (T + tB) / 2 < T by linarith))).mono
        fun j hj => le_of_lt hj
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
    refine ⟨N, fun j hj => ?_⟩
    have hTjbig : (T + tB) / 2 ≤ Tj j := hN j hj
    have hTt : (T - tB) / 2 ≤ Tj j - tB := by linarith
    have hmono : (T - tB) / 2 * curvatureNormAt g0 tB xB ≤
        (Tj j - tB) * curvatureNormAt g0 tB xB :=
      mul_le_mul_of_nonneg_right hTt hxBnn
    have hhalf : B ≤ (T - tB) / 2 * curvatureNormAt g0 tB xB := by
      have h1 : ((T - tB) * curvatureNormAt g0 tB xB) / 2 > B := by linarith
      have h2 : (T - tB) / 2 * curvatureNormAt g0 tB xB =
          ((T - tB) * curvatureNormAt g0 tB xB) / 2 := by ring
      linarith
    have hTB : tB ≤ Tj j := by linarith
    exact le_trans hhalf (le_trans hmono (hmax j (tB, xB) htB0 hTB))
  have hQ : Tendsto Q atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
      ((hA.eventually (eventually_ge_atTop ((T + 1) * (B + 1)))).and hTj_ub)
    refine ⟨N, fun j hj => ?_⟩
    obtain ⟨hAj, hTjle⟩ := hN j hj
    by_contra hle
    push Not at hle
    have ht0j := ht0 j
    have hAle : A j ≤ (T + 1) * B := by
      calc A j = (Tj j - t j) * Q j := hAeq j
        _ ≤ (T + 1) * B :=
            mul_le_mul (by linarith) (le_of_lt hle) (hQnn j) (by linarith)
    nlinarith
  have hdist_eq : ∀ j, dist (t j) T = T - t j := by
    intro j
    rw [Real.dist_eq, abs_of_neg (by linarith [htle j, hTjT' j])]
    ring
  have ht : Tendsto t atTop (𝓝 T) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases le_total T (ε / 2) with hTle | hTlt
    · refine ⟨0, fun j _ => ?_⟩
      rw [hdist_eq j]
      have ht0j := ht0 j
      linarith
    · obtain ⟨K, hK⟩ := exists_curvatureNormAt_bound (M := M) g0 hfin
        (b := T - ε / 4) (by linarith)
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
        (hA.eventually (eventually_ge_atTop (T * max K 0 + 1)))
      refine ⟨N, fun j hj => ?_⟩
      rw [hdist_eq j]
      by_contra hcon
      push Not at hcon
      have htj : t j ≤ T - ε := by linarith
      have hK' : curvatureNormAt g0 (t j) (p j) ≤ max K 0 := by
        by_cases hcase : t j ≤ T - ε / 4
        · exact le_trans (hK (t j, p j) (ht0 j) hcase) (le_max_left _ _)
        · push Not at hcase
          exfalso
          linarith
      have hAle : A j ≤ T * max K 0 := by
        have hTle : Tj j - t j ≤ T := by
          have h1 := hTjT' j
          have h2 := ht0 j
          linarith
        rw [hAeq]
        exact mul_le_mul hTle hK' (hQnn j) hTpos.le
      linarith [hN j hj]
  have hQt : Tendsto (fun j => Q j * t j) atTop atTop := by
    have hhalf : ∀ᶠ j in atTop, T / 2 ≤ t j :=
      (ht.eventually (eventually_gt_nhds (show T / 2 < T by linarith))).mono
        fun j hj => le_of_lt hj
    have hmain : Tendsto (fun j => Q j * (T / 2)) atTop atTop :=
      hQ.atTop_mul_const (by linarith)
    exact tendsto_atTop_mono' atTop (hhalf.mono fun j hj =>
      mul_le_mul_of_nonneg_left hj (hQnn j)) hmain
  refine ⟨p, t, Q, A, fun j => ⟨ht0 j, htle j⟩, fun j => rfl, hAeq, hmax, hQnn, hQ, hA,
    ht, hQt, ?_⟩
  intro j s hs_low hs_high
  by_cases hQ0 : Q j = 0
  · have hA0 : A j = 0 := by
      rw [hAeq, hQ0, mul_zero]
    rw [hQ0, hA0, inv_zero, zero_mul, zero_div]
  have hQpos : 0 < Q j := lt_of_le_of_ne (hQnn j) (Ne.symm hQ0)
  have hsA : 0 < A j - s := by linarith [hAnn j]
  have hkey : (Tj j - (t j + s / Q j)) * curvatureNormAt g0 (t j + s / Q j) (p j) ≤ A j := by
    refine hmax j (t j + s / Q j, p j) ?_ ?_
    · have hdiv : -t j ≤ s / Q j := by
        rw [le_div_iff₀ hQpos]
        nlinarith
      linarith
    · have hdiv : s / Q j < Tj j - t j := by
        rw [div_lt_iff₀ hQpos]
        have h2 : s < (Tj j - t j) * Q j := by rw [← hAeq j]; exact hs_high
        nlinarith
      linarith
  have hfac : Tj j - (t j + s / Q j) = (A j - s) / Q j := by
    rw [hAeq j]
    field_simp [hQpos.ne']; ring
  rw [hfac] at hkey
  have hstep : curvatureNormAt g0 (t j + s / Q j) (p j) ≤ A j * Q j / (A j - s) := by
    have h2 : curvatureNormAt g0 (t j + s / Q j) (p j) =
        (Q j / (A j - s)) * ((A j - s) / Q j *
          curvatureNormAt g0 (t j + s / Q j) (p j)) := by
      field_simp [hQpos.ne', hsA.ne']
    rw [h2]
    calc (Q j / (A j - s)) * ((A j - s) / Q j *
          curvatureNormAt g0 (t j + s / Q j) (p j))
        ≤ (Q j / (A j - s)) * A j :=
          mul_le_mul_of_nonneg_left hkey (by positivity)
      _ = A j * Q j / (A j - s) := by
          field_simp [hsA.ne']
  calc (Q j)⁻¹ * curvatureNormAt g0 (t j + s / Q j) (p j)
      ≤ (Q j)⁻¹ * (A j * Q j / (A j - s)) :=
        mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr (hQnn j))
    _ = A j / (A j - s) := by
        field_simp [hQpos.ne', hsA.ne']

end GenericTypeI

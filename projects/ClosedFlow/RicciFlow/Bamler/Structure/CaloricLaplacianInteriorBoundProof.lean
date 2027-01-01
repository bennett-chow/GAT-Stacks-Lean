/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPolePastLaplacianBoundProof
import RicciFlow.Bamler.Structure.SliceChartInteriorDerivativeChildren
import RicciFlow.Bamler.MetricFlow.HeatHessianEvolutionAssembly
import RicciFlow.Geometry.Operator.Hessian.GradientNorm

/-! # The interior Laplacian bound for caloric functions under `r_Rm ≥ 1`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, TeX lines 7128–7129 (proof of
`Lem_improve_rrm_10`). We prove `CaloricLaplacianInteriorBoundStatement`
(`CentredPolePastLaplacianBoundProof.lean`) with no child, from the proved interior standard
parabolic estimate at order two, `Bamler.StdParabolic.stdParabolicInteriorModelAt_two`
(Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023,
Lemma 9.15(b), `τ = r²`): if `|Rm| ≤ r⁻²` and `|u| ≤ A` on `P(x; r, -r²)` for a heat solution
`u`, then `|∇²u| ≤ C₂(n) A r⁻²` on `P(x; r/2, -r²/4)`.

No chart is used. Put `n = dim`, `r = e^{-n²/2}/4 ≤ 1/4`.

* **Curvature.** `r_Rm(p, T) ≥ 1` makes `1/2` an admissible radius, so `|Rm| ≤ 4` on
  `B(p, T, 1/2) × [T - 1/4, T + 1/4]`, and `|Ric| ≤ 4 n²` there.
* **Balls.** For `s ∈ [T - 1/16, T]` the local distance distortion
  (`ball_subset_of_local_ricci_norm`, slab `[T - 1/8, T + 1/8]`) gives
  `B(p, s, r) ⊆ B(p, T, 1/4)`.
* **The estimate.** If `s < b`, `HypB` holds at `(p, s)` with scale `r`, bound `K`, volume
  constant `0` and the heat interval `[a, b]`: `|Rm| ≤ 4 ≤ r⁻²` and `|u| ≤ K` on
  `B(p, s, r) × [s - r², s] ⊆ B(p, T, 1/4) × [T - 1/8, T]`. Hence `|∇²u|(p, s) ≤ C₂ K r⁻²` and
  `|Δu| ≤ √n |∇²u|`.
* **The top time `s = b`.** Then `s = T`, and the bound at earlier times passes to `s` through
  the one-sided time derivative `∂ₜu = Δu` (mean value inequality and the limit of slopes,
  `abs_le_of_hasDerivWithinAt_left`).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving Bamler.StdParabolic
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-- A derivative at the right end `b` of `[a, b]`, within `[a, b]`, is bounded by any bound of
the derivatives on `[a, b)`: the mean value inequality bounds the slopes, and the derivative is
their limit. -/
theorem abs_le_of_hasDerivWithinAt_left {f f' : ℝ → ℝ} {a b B : ℝ} (hab : a < b)
    (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t)
    (hB : ∀ t ∈ Ico a b, |f' t| ≤ B) : |f' b| ≤ B := by
  have hslope : ∀ t ∈ Ico a b, |slope f b t| ≤ B := by
    intro t ht
    have hsub : Icc t b ⊆ Icc a b := Icc_subset_Icc ht.1 le_rfl
    have hmv := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun x hx => (hf x (hsub hx)).mono hsub)
      (fun x hx => hB x ⟨ht.1.trans hx.1, hx.2⟩) b ⟨ht.2.le, le_rfl⟩
    rw [Real.norm_eq_abs] at hmv
    have hbt : 0 < b - t := sub_pos.mpr ht.2
    rw [slope_def_field, abs_div, abs_sub_comm (f t), abs_sub_comm t,
      abs_of_pos hbt, div_le_iff₀ hbt]
    exact hmv
  have hd : HasDerivWithinAt f (f' b) (Ico a b) b :=
    (hf b ⟨hab.le, le_rfl⟩).mono Ico_subset_Icc_self
  have ht := ((hasDerivWithinAt_iff_tendsto_slope' (fun h => (lt_irrefl b h.2))).1 hd).abs
  have := right_nhdsWithin_Ico_neBot hab
  exact le_of_tendsto ht (eventually_nhdsWithin_of_forall hslope)

section Heat

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- A time slice of a function jointly smooth on `J × M` is smooth. -/
theorem caloricLap_slice_contMDiff {u : ℝ → M → ℝ} {J : Set ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) (J ×ˢ univ))
    {t : ℝ} (ht : t ∈ J) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (u t) :=
  hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) (fun y => ⟨ht, mem_univ y⟩)

/-- A function jointly smooth on `[a, b] × M` with `∂ₜu = Δu` (one-sided at the ends) is a
heat solution on the closed interval `[a, b]` along the flow. -/
theorem caloricLap_isHeatOn_closed {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) {a b : ℝ} (hab : a < b) {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) (Icc a b ×ˢ univ))
    (hdu : ∀ s ∈ Icc a b, ∀ x, HasDerivWithinAt (fun s' => u s' x)
      (sliceLaplacian S.base.metric s (u s) x) (Icc a b) s) :
    IsHeatOn (RealTimeInterval.closed a b hab.le) (flowG S) u where
  jointSmooth := hu.mono (prod_mono Ioo_subset_Icc_self subset_rfl)
  jointCont := hu.continuousOn
  sliceSmooth _ ht := caloricLap_slice_contMDiff hu ht
  equation t ht x := by
    have ht' : t ∈ Ioo a b := ht
    have h := (hdu t (Ioo_subset_Icc_self ht') x).hasDerivAt (Icc_mem_nhds ht'.1 ht'.2)
    refine h.congr_deriv ?_
    simp only [zero_mul, add_zero]
    rfl

end Heat

/-- The scale `r = e^{-n²/2}/4` of the interior estimate. -/
def caloricLapRadius (n : ℝ) : ℝ := Real.exp (-(4 * n ^ 2 * (1 / 8))) * (1 / 4)

theorem caloricLapRadius_pos (n : ℝ) : 0 < caloricLapRadius n := by
  unfold caloricLapRadius
  positivity

theorem caloricLapRadius_le (n : ℝ) : caloricLapRadius n ≤ 1 / 4 := by
  unfold caloricLapRadius
  have h : Real.exp (-(4 * n ^ 2 * (1 / 8))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  linarith

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`CaloricLaplacianInteriorBoundStatement`**, from the interior order-two estimate
`stdParabolicInteriorModelAt_two`, with `C = √n C₂ r⁻²`, `r = caloricLapRadius n`. -/
theorem caloricLaplacianInteriorBound : CaloricLaplacianInteriorBoundStatement.{u} E := by
  intro _
  obtain ⟨C₂, hC₂, h2⟩ := stdParabolicInteriorModelAt_two.{u, uE} (Module.finrank ℝ E)
  set n : ℝ := (Module.finrank ℝ E : ℝ) with hn
  set r : ℝ := caloricLapRadius n with hrdef
  have hr0 : 0 < r := caloricLapRadius_pos n
  have hr4 : r ≤ 1 / 4 := caloricLapRadius_le n
  have hr2p : 0 < r ^ 2 := by positivity
  have hr2 : r ^ 2 ≤ 1 / 16 := by nlinarith
  refine ⟨Real.sqrt n * (C₂ * (r ^ 2)⁻¹), ?_⟩
  intro N _ _ _ _ _ D S hS T a b K p u hreg hrad ha hb hu hdu hK
  have hcar : Icc (T - 1) (T + 1) ⊆ D.carrier := hreg.trans D.regular_subset
  have hrad' : IsCurvatureRadius S p T ((1 : ℝ) / 2) :=
    isCurvatureRadius_of_lt S (r := (1 : ℝ) / 2) (by norm_num)
      (lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by norm_num)) hrad)
  have hRicT : ∀ σ ∈ Icc (T - 1 / 8) (T + 1 / 8), ∀ y,
      riemannianEDistOf (S.base.metric T) p y < ENNReal.ofReal (1 / 4) →
        Real.sqrt (normSq0S (S.base.metric σ) y 2 (S.ricciAt σ y)) ≤ 4 * n ^ 2 := by
    intro σ hσ y hy
    have hpy : riemannianEDistOf (S.base.metric T) p y < ENNReal.ofReal ((1 : ℝ) / 2) :=
      hy.trans_le (ENNReal.ofReal_le_ofReal (by norm_num))
    have hst : |σ - T| ≤ ((1 : ℝ) / 2) ^ 2 := by
      rw [abs_le]
      constructor <;> linarith [hσ.1, hσ.2]
    have h := sqrt_ricci_le_of_isCurvatureRadius_lap S (ε := 1) hrad'
      (hcar ⟨by linarith [hσ.1], by linarith [hσ.2]⟩) hst hpy
    rwa [one_pow, div_one] at h
  have hslab : Icc (T - 1 / 8) (T + 1 / 8) ⊆ D.carrier :=
    fun σ hσ => hcar ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hregI : Ioo (T - 1 / 8) (T + 1 / 8) ⊆ D.regular :=
    fun σ hσ => hreg ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hTmem : T ∈ Icc (T - 1 / 8) (T + 1 / 8) := ⟨by linarith, by linarith⟩
  have htds : Real.timeDisplacementSup (T - 1 / 8) (T + 1 / 8) T = 1 / 8 := by
    rw [Real.timeDisplacementSup_eq_max (by linarith),
      show T - 1 / 8 - T = -(1 / 8 : ℝ) by ring, show T + 1 / 8 - T = (1 / 8 : ℝ) by ring,
      abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8), max_self]
  have hball : ∀ s ∈ Icc (T - 1 / 16) T, ∀ y,
      riemannianEDistOf (S.base.metric s) p y < ENNReal.ofReal r →
        riemannianEDistOf (S.base.metric T) p y < ENNReal.ofReal (1 / 4) := by
    intro s hs y hy
    have h := ball_subset_of_local_ricci_norm S hS (K := 4 * n ^ 2) (R := 1 / 4)
      (by positivity) p hslab hregI hRicT (t := s)
      ⟨by linarith [hs.1], by linarith [hs.2]⟩ hTmem
    rw [htds] at h
    exact h (show riemannianEDistOf (S.base.metric s) p y <
      ENNReal.ofReal (Real.exp (-(4 * n ^ 2 * (1 / 8))) * (1 / 4)) from hy)
  have hmain : ∀ s ∈ Icc (T - 1 / 16) T, s < b →
      |sliceLaplacian S.base.metric s (u s) p| ≤ Real.sqrt n * (C₂ * (r ^ 2)⁻¹) * K := by
    intro s hs hsb
    have hab : a < b := by linarith
    have hlow : a ≤ s - r ^ 2 := by linarith [hs.1]
    have hwin : uIcc s (s + -r ^ 2) = Icc (s - r ^ 2) s := by
      rw [uIcc_of_ge (by linarith)]
      ring_nf
    have hB : HypB S (RealTimeInterval.closed a b hab.le) u p s r (r ^ 2) K 0 :=
      { r_pos := hr0
        tau_pos := hr2p
        tau_le := le_rfl
        isCompact_closure := isClosed_closure.isCompact
        volume_ge := by simp
        carrier := fun σ hσ => hcar ⟨by linarith [hσ.1, hs.1], by linarith [hσ.2, hs.2]⟩
        regular := fun σ hσ => hreg ⟨by linarith [hσ.1, hs.1], by linarith [hσ.2, hs.2]⟩
        curvature := by
          rintro ⟨σ, w⟩ ⟨hσ, hw⟩
          rw [hwin] at hσ
          have hpw : riemannianEDistOf (S.base.metric T) p w < ENNReal.ofReal ((1 : ℝ) / 2) :=
            (hball s hs w hw).trans_le (ENNReal.ofReal_le_ofReal (by norm_num))
          have hσT : |σ - T| ≤ ((1 : ℝ) / 2) ^ 2 := by
            rw [abs_le]
            constructor <;> linarith [hσ.1, hσ.2, hs.1, hs.2]
          have hbd := hrad'.2 σ (hcar ⟨by linarith [hσ.1, hs.1], by linarith [hσ.2, hs.2]⟩)
            hσT w hpw
          change Real.sqrt (normSq0S (S.base.metric σ) w 4 (S.base.rm04 σ w)) ≤ (r ^ 2)⁻¹
          refine hbd.trans ?_
          rw [show ((1 : ℝ) / 2)⁻¹ ^ 2 = 4 by norm_num, le_inv_comm₀ (by norm_num) hr2p]
          linarith
        heat := caloricLap_isHeatOn_closed S hab hu hdu
        heat_carrier := fun σ hσ => ⟨hlow.trans hσ.1, hσ.2.trans hsb.le⟩
        heat_regular := fun σ hσ => ⟨hlow.trans_lt hσ.1, hσ.2.trans hsb⟩
        bound := by
          rintro ⟨σ, w⟩ ⟨hσ, hw⟩
          rw [hwin] at hσ
          exact hK σ ⟨by linarith [hσ.1, hs.1], hσ.2.trans hs.2⟩ w (hball s hs w hw).le }
    have hC := h2 E rfl N D S hS _ u p s r K 0 hB
      (fun σ hσ => hreg ⟨by linarith [hσ.1, hs.1], by linarith [hσ.2, hs.2]⟩)
      (fun σ hσ => ⟨hlow.trans_lt hσ.1, hσ.2.trans_lt hsb⟩)
    have hmin : min (r ^ 2) (r ^ 2 / 4) = r ^ 2 / 4 := min_eq_right (by linarith)
    have hmem : (s, p) ∈ Bamler.StdParabolic.parabolicNbhd S.base.metric p s (r / 2)
        (-min (r ^ 2) (r ^ 2 / 4)) := by
      refine ⟨?_, ?_⟩
      · rw [hmin, uIcc_of_ge (by linarith)]
        exact ⟨by linarith, le_rfl⟩
      · change riemannianEDistOf (S.base.metric s) p p < ENNReal.ofReal (r / 2)
        rw [riemannianEDistOf_self]
        exact ENNReal.ofReal_pos.mpr (by positivity)
    have hp := hC.1 rfl (s, p) hmem
    simp only [mul_zero, add_zero, zpow_neg, zpow_natCast, mixedDerivNorm,
      iteratedDeriv_zero] at hp
    have hsm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (u s) :=
      caloricLap_slice_contMDiff hu ⟨by linarith [hs.1], hsb.le⟩
    rw [funDerivNorm_two_eq_sqrt_normSq_hessTensorAt _ hsm] at hp
    have hl := laplacian_sq_le_dim_mul_normSq_hessTensorAt (S.base.metric s) hsm p
    have habs : |sliceLaplacian S.base.metric s (u s) p| ≤
        Real.sqrt n * Real.sqrt (normSq0S (S.base.metric s) p 2
          (hessTensorAt (S.base.metric s) (u s) p)) := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.abs_le_sqrt hl
    calc |sliceLaplacian S.base.metric s (u s) p|
        ≤ Real.sqrt n * (C₂ * K * (r ^ 2)⁻¹) :=
          habs.trans (mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg _))
      _ = Real.sqrt n * (C₂ * (r ^ 2)⁻¹) * K := by ring
  intro s hs
  rcases (hs.2.trans hb).lt_or_eq with hsb | hsb
  · exact hmain s hs hsb
  · have hsT : s = T := le_antisymm hs.2 (hsb ▸ hb)
    have hlt : T - 1 / 16 < s := by linarith
    refine abs_le_of_hasDerivWithinAt_left (f := fun t => u t p) hlt (fun t ht => ?_)
      (fun t ht => hmain t ⟨ht.1, ht.2.le.trans hs.2⟩ (ht.2.trans_le hsb.le))
    have hsub : Icc (T - 1 / 16) s ⊆ Icc a b :=
      Icc_subset_Icc (by linarith) hsb.le
    exact (hdu t (hsub ht) p).mono hsub

end RicciFlow.Bamler.Structure

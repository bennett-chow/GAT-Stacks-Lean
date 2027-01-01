/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostRadialPairingSmall
import RicciFlow.Bamler.Structure.StrongSplittingPairingWeightMoments
import RicciFlow.Analysis.Heat.Evolving.GradientPairingInterpolation

/-! # Small coordinate- and gradient-weighted radial pairings

The two consequences `eq_yi_nabq_naby` and `eq_nabyi_nabq_naby` in
Bamler III, on the original closed band and at every positive radius.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Geometry.Operator
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Bamler.Structure

/-- A dimension/band-only threshold for both polynomial pairing weights. -/
def almostRadialWeightedPairingThreshold (n : ℕ) (ε : ℝ) : ℝ :=
  let C := Real.sqrt ((32 * ((n : ℝ) / 2 + 1) + 192 * (n : ℝ) ^ 2) / ε ^ 2) *
    (Real.sqrt (1568 / ε ^ 3) + Real.sqrt (8 / ε))
  almostRadialPairingThreshold n (min ε (ε ^ 2 / (4 * (C + 1))))

/-- The common weighted-pairing threshold is positive for every positive tolerance. -/
theorem almostRadialWeightedPairingThreshold_pos (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    0 < almostRadialWeightedPairingThreshold n ε := by
  unfold almostRadialWeightedPairingThreshold
  apply (almostRadialPairingThreshold_spec n _).1
  positivity

private theorem weighted_pairing_parameters {ε C : ℝ}
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hC : 0 ≤ C) :
    let β := ε / (2 * (C + 1))
    let η := min ε (ε ^ 2 / (4 * (C + 1)))
    0 < β ∧ η ∈ Ioo (0 : ℝ) 1 ∧ η ≤ ε ∧ β⁻¹ * η + β * C ≤ ε := by
  dsimp only
  have hden : 0 < C + 1 := by linarith only [hC]
  have hβ : 0 < ε / (2 * (C + 1)) := div_pos hε.1 (by positivity)
  have hη : 0 < min ε (ε ^ 2 / (4 * (C + 1))) :=
    lt_min hε.1 (div_pos (pow_pos hε.1 2) (by positivity))
  refine ⟨hβ, ⟨hη, (min_le_left _ _).trans_lt hε.2⟩, min_le_left _ _, ?_⟩
  have hfirst : (ε / (2 * (C + 1)))⁻¹ * min ε (ε ^ 2 / (4 * (C + 1))) ≤ ε / 2 := by
    apply (mul_le_mul_of_nonneg_left (min_le_right ε (ε ^ 2 / (4 * (C + 1))))
      (inv_nonneg.mpr hβ.le)).trans_eq
    field_simp
    ring
  have hsecond : ε / (2 * (C + 1)) * C ≤ ε / 2 := by
    calc
      _ ≤ ε / (2 * (C + 1)) * (C + 1) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hβ.le
      _ = _ := by field_simp
  linarith only [hfirst, hsecond]

private theorem weighted_pairing_sqrt_scaled_le {A C r : ℝ}
    (hr : 0 ≤ r) (hA : A ≤ C * r ^ 2) : Real.sqrt A ≤ Real.sqrt C * r := by
  apply (Real.sqrt_le_sqrt hA).trans_eq
  rw [mul_comm C, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr, mul_comm]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Both coordinate- and gradient-length-weighted pairings are integrable and
small at the common positive dimension/band threshold, at all positive radii. -/
theorem IsStrongSplittingMap.almostRadial_weighted_pairings_small
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r : ℝ} {p : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r p y)
    (hss : IsAlmostSelfsimilar S K T δ r p) (hst : IsAlmostStatic S K T δ r p)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b) (hflow : Ioo a T ⊆ J.regular)
    (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hsmall : δ ≤ almostRadialWeightedPairingThreshold (Module.finrank ℝ E) ε) (i : Fin k) :
    let g := S.base.metric
    let P := fun t x => (g t).inner x
      (gradientFun (g t) (almostRadialPotential g K T r p y t) x)
      (gradientFun (g t) (y i t) x)
    let Y := fun t => ∫ x, |y i t x| * |P t x| ∂conjugateKernelMeasure g K T p t
    let G := fun t => ∫ x, Real.sqrt (normGradSqFun (g t) (y i t) x) * |P t x|
      ∂conjugateKernelMeasure g K T p t
    (IntegrableOn Y (Icc (splittingStart T ε r) (splittingEnd T ε r)) ∧
      (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), Y t) ≤ ε * r ^ 4) ∧
    (IntegrableOn G (Icc (splittingStart T ε r) (splittingEnd T ε r)) ∧
      (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), G t) ≤ ε * r ^ 3) := by
  let N := Module.finrank ℝ E
  let C₀ := (32 * ((N : ℝ) / 2 + 1) + 192 * (N : ℝ) ^ 2) / ε ^ 2
  let C := Real.sqrt C₀ * (Real.sqrt (1568 / ε ^ 3) + Real.sqrt (8 / ε))
  let β := ε / (2 * (C + 1))
  let η := min ε (ε ^ 2 / (4 * (C + 1)))
  let g := S.base.metric
  let q := almostRadialPotential g K T r p y
  let s := splittingStart T ε r
  let d := splittingEnd T ε r
  let ν := fun t => conjugateKernelMeasure g K T p t
  let P := fun t x => (g t).inner x (gradientFun (g t) (q t) x)
    (gradientFun (g t) (y i t) x)
  let A := fun (f : ℝ → M → ℝ) => ∫ t in s..d, ∫ x, f t x ∂ν t
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  obtain ⟨hβ, hη, hηε, heps⟩ := weighted_pairing_parameters hε hC
  have hδ := hss.epsilon_pos
  have hr := hss.radius_pos
  have hspec := almostRadialPairingThreshold_spec N hη.1
  have hsmallη : δ ≤ almostRadialPairingThreshold N η := hsmall
  have hcap := hsmallη.trans hspec.2.2.1
  have hdim := hsmallη.trans hspec.2.1
  have hμ0 : 0 < min η (16 : ℝ)⁻¹ := lt_min hη.1 (by norm_num)
  have hμsq : (min η (16 : ℝ)⁻¹) ^ 2 ≤ min η (16 : ℝ)⁻¹ := by
    have hμ1 := (min_le_left η (16 : ℝ)⁻¹).trans_lt hη.2
    nlinarith only [mul_nonneg hμ0.le (sub_nonneg.mpr hμ1.le)]
  have hδη : δ ≤ η := by
    linarith only [hcap, hμsq, min_le_left η (16 : ℝ)⁻¹, hη.1]
  have hδε := hδη.trans hηε
  have hmoment : δ ≤ (min ε (1 / 8)) ^ 2 / 2 := by
    have hh := pow_le_pow_left₀ hμ0.le
      (min_le_min hηε (by norm_num : (16 : ℝ)⁻¹ ≤ 1 / 8)) 2
    linarith only [hcap, hh, sq_nonneg (min ε (1 / 8))]
  have hquarter : δ ≤ (min ε (1 / 4)) ^ 2 / 2 := hmoment.trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (le_min hε.1.le (by norm_num))
      (min_le_min_left ε (by norm_num : (1 : ℝ) / 8 ≤ 1 / 4)) 2) (by norm_num))
  have hflowδ : Ioo (splittingStart T δ r) T ⊆ J.regular :=
    fun t ht => hflow ⟨ha.trans_lt ht.1, ht.2⟩
  have horderδ := splitting_time_order (T := T) hδ hss.epsilon_lt_one hr
  have hcarrier : Icc (splittingStart T δ r) (splittingEnd T δ r) ⊆ J.carrier :=
    (Icc_subset_Icc le_rfl horderδ.2.le).trans hss.time_domain
  have hw : IsWeaklySplit g K T δ r p (k : ℤ) := by
    unfold IsWeaklySplit
    simpa only [Int.toNat_natCast] using ⟨y, hy.isWeakSplittingMap hδ hss.epsilon_lt_one hr⟩
  have hk : k ≤ N := by
    exact_mod_cast hw.dimension_le_of_small_epsilon hK hg ha hTb hδ hr hdim
  have hstart : splittingStart T δ r ≤ s :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hδ hδε) (sq_nonneg r)) T
  have hend : d ≤ splittingEnd T δ r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hδε (sq_nonneg r)) T
  have hsub := Icc_subset_Icc hstart hend
  have horder := splitting_time_order (T := T) hε.1 hε.2 hr
  have htime : Icc s d ⊆ Icc a T := fun t ht =>
    ⟨ha.trans (hsub ht).1, ht.2.trans horder.2.le⟩
  have hbefore : Icc s d ⊆ Ico a T := fun t ht =>
    ⟨(htime ht).1, ht.2.trans_lt horder.2⟩
  have hys (j : Fin k) := (hy.smooth j).mono (prod_mono hsub Subset.rfl)
  have hq := almostRadialPotential_contMDiffOn hK hTb hbefore hys r p
  have hm := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hQi : ContinuousOn
      (fun z : ℝ × M => Real.sqrt (normGradSqFun (g z.1) (y i z.1) z.2))
      (Icc s d ×ˢ univ) :=
    (contMDiffOn_gradient_energy_of_joint_metric_within_normed g
      (u := y i) hm (hys i)).continuousOn.sqrt
  have hPη := hy.almostRadial_pairing_l1_small hss hst hS hK hg ha hTb hflow hη hsmallη i
  have horderη := splitting_time_order (T := T) hη.1 hη.2 hr
  have hP : A (fun t x => |P t x|) ≤ η * r ^ 3 :=
    (intervalIntegral.integral_mono_interval (μ := volume)
      (sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hη.1 hηε) (sq_nonneg r)) T)
      horder.1.le (sub_le_sub_left (mul_le_mul_of_nonneg_right hηε (sq_nonneg r)) T)
      (Filter.Eventually.of_forall (fun t => integral_nonneg (fun x => abs_nonneg _)))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le horderη.1.le).mpr hPη.1)).trans hPη.2
  have hV := hy.almostRadial_gradient_energy_integrable_and_le hss hS hK hg ha hTb hflowδ
    hε hquarter
  have hVn : A (fun t x => normGradSqFun (g t) (q t) x) ≤ C₀ * r ^ 4 := by
    have hksq := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) k) (Nat.cast_le.mpr hk) 2
    have hratio : δ / ε ≤ 1 := (div_le_one hε.1).mpr hδε
    calc
      _ ≤ (32 * ((N : ℝ) / 2 + δ / ε) + 192 * (k : ℝ) ^ 2) * r ^ 4 / ε ^ 2 := hV.2
      _ ≤ (32 * ((N : ℝ) / 2 + 1) + 192 * (N : ℝ) ^ 2) * r ^ 4 / ε ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hratio) (by norm_num))
            (mul_le_mul_of_nonneg_left hksq (by norm_num))) (pow_nonneg hr.le 4)) (sq_nonneg ε)
      _ = _ := by ring
  have hY := hy.coordinate_fourth_gradient_time_integrable_and_le hS hK hg ha hTb hflowδ
    hcarrier hδ hε hr hmoment i i
  have hG := hy.gradient_cube_time_integrable_and_le hS hK hg ha hTb hflowδ
    hcarrier hδ hε hr hmoment i
  have hVr : Real.sqrt (A (fun t x => normGradSqFun (g t) (q t) x)) ≤ Real.sqrt C₀ * r ^ 2 :=
    weighted_pairing_sqrt_scaled_le (sq_nonneg r) (hVn.trans_eq (by ring))
  have hYr : Real.sqrt (A (fun t x => y i t x ^ 4 * normGradSqFun (g t) (y i t) x)) ≤
      Real.sqrt (1568 / ε ^ 3) * r ^ 3 :=
    weighted_pairing_sqrt_scaled_le (pow_nonneg hr.le 3) (hY.2.trans_eq (by ring))
  have hGr : Real.sqrt (A (fun t x => normGradSqFun (g t) (y i t) x ^ 3)) ≤
      Real.sqrt (8 / ε) * r :=
    weighted_pairing_sqrt_scaled_le hr.le (hG.2.trans_eq (by ring))
  have hCy : Real.sqrt C₀ * Real.sqrt (1568 / ε ^ 3) ≤ C :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hCg : Real.sqrt C₀ * Real.sqrt (8 / ε) ≤ C :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hyinterp := gradient_pairing_weight_interpolation hK hg (ha.trans hstart) horder.1.le
    horder.2 hTb q (y i) (y i) hq (hys i) (hys i).continuousOn (div_pos hβ hr) p
  have hginterp := gradient_pairing_weight_interpolation hK hg (ha.trans hstart) horder.1.le
    horder.2 hTb q (y i) (fun t x => Real.sqrt (normGradSqFun (g t) (y i t) x))
    hq (hys i) hQi hβ p
  have hpower (t : ℝ) (x : M) : Real.sqrt (normGradSqFun (g t) (y i t) x) ^ 4 *
      normGradSqFun (g t) (y i t) x = normGradSqFun (g t) (y i t) x ^ 3 := by
    rw [show 4 = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (normGradSqFun_nonneg _ _ _)]
    ring
  dsimp only [g] at hpower
  simp only [g, abs_of_nonneg (Real.sqrt_nonneg _), hpower] at hginterp
  refine ⟨⟨hyinterp.1, hyinterp.2.trans ?_⟩, ⟨hginterp.1, hginterp.2.trans ?_⟩⟩
  · calc
      _ ≤ (β / r)⁻¹ * (η * r ^ 3) +
          (β / r) * (Real.sqrt C₀ * r ^ 2) * (Real.sqrt (1568 / ε ^ 3) * r ^ 3) :=
        add_le_add (mul_le_mul_of_nonneg_left hP (inv_nonneg.mpr (div_pos hβ hr).le))
          (mul_le_mul (mul_le_mul_of_nonneg_left hVr (div_pos hβ hr).le) hYr
            (Real.sqrt_nonneg _) (by positivity))
      _ = (β⁻¹ * η + β * (Real.sqrt C₀ * Real.sqrt (1568 / ε ^ 3))) * r ^ 4 := by
        field_simp
      _ ≤ (β⁻¹ * η + β * C) * r ^ 4 :=
        mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left hCy hβ.le))
          (pow_nonneg hr.le 4)
      _ ≤ ε * r ^ 4 := mul_le_mul_of_nonneg_right heps (pow_nonneg hr.le 4)
  · calc
      _ ≤ β⁻¹ * (η * r ^ 3) +
          β * (Real.sqrt C₀ * r ^ 2) * (Real.sqrt (8 / ε) * r) :=
        add_le_add (mul_le_mul_of_nonneg_left hP (inv_nonneg.mpr hβ.le))
          (mul_le_mul (mul_le_mul_of_nonneg_left hVr hβ.le) hGr
            (Real.sqrt_nonneg _) (by positivity))
      _ = (β⁻¹ * η + β * (Real.sqrt C₀ * Real.sqrt (8 / ε))) * r ^ 3 := by ring
      _ ≤ (β⁻¹ * η + β * C) * r ^ 3 :=
        mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left hCg hβ.le))
          (pow_nonneg hr.le 3)
      _ ≤ ε * r ^ 3 := mul_le_mul_of_nonneg_right heps (pow_nonneg hr.le 3)

end RicciFlow.Bamler.Structure

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostRadialPairingSmall
import RicciFlow.Bamler.Structure.StrongSplittingExponentialGradientEnergy
import RicciFlow.Analysis.Heat.Evolving.GradientPairingInterpolation

/-! # Exponentially weighted radial pairings

The second radial inequality follows directly from first-moment pairing
smallness and actual exponential coordinate-gradient moments.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Geometry.Operator RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Bamler.Structure

/-- A dimension/band-only threshold for the exponential pairing weight. -/
def almostRadialExponentialPairingThreshold (n : ℕ) (ε : ℝ) : ℝ :=
  let C := Real.sqrt ((32 * ((n : ℝ) / 2 + 1) + 192 * (n : ℝ) ^ 2) / ε ^ 2) *
    Real.sqrt (2 * Real.sqrt (Real.exp (11 * (n : ℝ))) / ε)
  almostRadialPairingThreshold n (min ε (ε ^ 2 / (4 * (C + 1))))

/-- The exponential-pairing threshold is positive and enforces the dimension cap. -/
theorem almostRadialExponentialPairingThreshold_spec (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    0 < almostRadialExponentialPairingThreshold n ε ∧
      almostRadialExponentialPairingThreshold n ε ≤ weakSplittingDimensionThreshold n := by
  unfold almostRadialExponentialPairingThreshold
  have hp : 0 < min ε (ε ^ 2 / (4 *
      (Real.sqrt ((32 * ((n : ℝ) / 2 + 1) + 192 * (n : ℝ) ^ 2) / ε ^ 2) *
        Real.sqrt (2 * Real.sqrt (Real.exp (11 * (n : ℝ))) / ε) + 1))) := by positivity
  exact ⟨(almostRadialPairingThreshold_spec n hp).1,
    (almostRadialPairingThreshold_spec n hp).2.1⟩

private theorem exponential_pairing_parameters {ε C : ℝ}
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

private theorem exponential_pairing_sqrt_scaled_le {A C r : ℝ}
    (hr : 0 ≤ r) (hA : A ≤ C * r ^ 2) : Real.sqrt A ≤ Real.sqrt C * r := by
  apply (Real.sqrt_le_sqrt hA).trans_eq
  rw [mul_comm C, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr, mul_comm]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Each exponential radial pairing is integrable and small at every positive
radius. No entropy, connectedness or positive-dimension premise is needed. -/
theorem IsStrongSplittingMap.almostRadial_exponential_pairing_small
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r α : ℝ} {p : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r p y)
    (hss : IsAlmostSelfsimilar S K T δ r p) (hst : IsAlmostStatic S K T δ r p)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b) (hflow : Ioo a T ⊆ J.regular)
    (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hsmall : δ ≤ almostRadialExponentialPairingThreshold (Module.finrank ℝ E) ε)
    (hα : α ∈ Icc (0 : ℝ) (1 / 16)) (i : Fin k) :
    let g := S.base.metric
    let P := fun t x => (g t).inner x
      (gradientFun (g t) (almostRadialPotential g K T r p y t) x)
      (gradientFun (g t) (y i t) x)
    let F := fun t => ∫ x, Real.exp (α * kernelPotential g K t T p x) * |P t x|
      ∂conjugateKernelMeasure g K T p t
    IntegrableOn F (Icc (splittingStart T ε r) (splittingEnd T ε r)) ∧
      (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), F t) ≤ ε * r ^ 3 := by
  let N := Module.finrank ℝ E
  let C₀ := (32 * ((N : ℝ) / 2 + 1) + 192 * (N : ℝ) ^ 2) / ε ^ 2
  let C := Real.sqrt C₀ * Real.sqrt (2 * Real.sqrt (Real.exp (11 * (N : ℝ))) / ε)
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
  obtain ⟨hβ, hη, hηε, heps⟩ := exponential_pairing_parameters hε hC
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
  let w := fun t x => Real.exp (α * kernelPotential g K t T p x)
  have hwc : ContinuousOn (Function.uncurry w) (Icc s d ×ˢ univ) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul
      ((kernelPotential_contMDiffOn_earlier hK hTb p).mono
        (prod_mono hbefore Subset.rfl)).continuousOn)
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
  have hG := hy.gradient_exp_time_integrable_and_le hS hK hg ha hTb hflowδ
    hss.time_domain hδ hε hr hquarter
    (show 4 * α ∈ Icc (0 : ℝ) (1 / 4) by constructor <;> linarith only [hα.1, hα.2]) i
  have hVr : Real.sqrt (A (fun t x => normGradSqFun (g t) (q t) x)) ≤ Real.sqrt C₀ * r ^ 2 :=
    exponential_pairing_sqrt_scaled_le (sq_nonneg r) (hVn.trans_eq (by ring))
  have he (t : ℝ) (x : M) : w t x ^ 4 =
      Real.exp (4 * α * kernelPotential g K t T p x) := by
    dsimp only [w]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hGr : Real.sqrt (A (fun t x => w t x ^ 4 * normGradSqFun (g t) (y i t) x)) ≤
      Real.sqrt (2 * Real.sqrt (Real.exp (11 * (N : ℝ))) / ε) * r := by
    apply exponential_pairing_sqrt_scaled_le hr.le
    simpa only [he, mul_comm] using hG.2
  have hi := gradient_pairing_weight_interpolation hK hg (ha.trans hstart) horder.1.le
    horder.2 hTb q (y i) w hq (hys i) hwc hβ p
  have hw0 (t : ℝ) (x : M) : 0 ≤ w t x := (Real.exp_pos _).le
  simp only [abs_of_nonneg (hw0 _ _)] at hi
  refine ⟨hi.1, hi.2.trans ?_⟩
  calc
    _ ≤ β⁻¹ * (η * r ^ 3) + β * (Real.sqrt C₀ * r ^ 2) *
        (Real.sqrt (2 * Real.sqrt (Real.exp (11 * (N : ℝ))) / ε) * r) :=
      add_le_add (mul_le_mul_of_nonneg_left hP (inv_nonneg.mpr hβ.le))
        (mul_le_mul (mul_le_mul_of_nonneg_left hVr hβ.le) hGr
          (Real.sqrt_nonneg _) (by positivity))
    _ = (β⁻¹ * η + β * C) * r ^ 3 := by ring
    _ ≤ ε * r ^ 3 := mul_le_mul_of_nonneg_right heps (pow_nonneg hr.le 3)

/-- The full summed second radial inequality for every exponent in [0,1/16],
including Fin0, with a threshold chosen before the coordinates and radius. -/
theorem IsStrongSplittingMap.almostRadial_exponential_pairing_sum_small
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r α : ℝ} {p : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r p y)
    (hss : IsAlmostSelfsimilar S K T δ r p) (hst : IsAlmostStatic S K T δ r p)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b) (hflow : Ioo a T ⊆ J.regular)
    (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hsmall : δ ≤ almostRadialExponentialPairingThreshold (Module.finrank ℝ E)
      (ε / ((Module.finrank ℝ E : ℝ) + 1)))
    (hα : α ∈ Icc (0 : ℝ) (1 / 16)) :
    let g := S.base.metric
    let F := fun i t => ∫ x, Real.exp (α * kernelPotential g K t T p x) * |(g t).inner x
      (gradientFun (g t) (almostRadialPotential g K T r p y t) x)
      (gradientFun (g t) (y i t) x)| ∂conjugateKernelMeasure g K T p t
    (∀ i, IntegrableOn (F i) (Icc (splittingStart T ε r) (splittingEnd T ε r))) ∧
      (∑ i : Fin k, ∫ t in (splittingStart T ε r)..(splittingEnd T ε r), F i t) ≤
        ε * r ^ 3 := by
  classical
  let N := Module.finrank ℝ E
  let η := ε / ((N : ℝ) + 1)
  let g := S.base.metric
  let F := fun i t => ∫ x, Real.exp (α * kernelPotential g K t T p x) * |(g t).inner x
    (gradientFun (g t) (almostRadialPotential g K T r p y t) x)
    (gradientFun (g t) (y i t) x)| ∂conjugateKernelMeasure g K T p t
  have hden : 0 < (N : ℝ) + 1 := by positivity
  have hη0 : 0 < η := div_pos hε.1 hden
  have hηε : η ≤ ε := div_le_self hε.1.le (by linarith only [Nat.cast_nonneg (α := ℝ) N])
  have hη : η ∈ Ioo (0 : ℝ) 1 := ⟨hη0, hηε.trans_lt hε.2⟩
  have hdim := hsmall.trans (almostRadialExponentialPairingThreshold_spec N hη0).2
  have hw : IsWeaklySplit g K T δ r p (k : ℤ) := by
    unfold IsWeaklySplit
    simpa only [Int.toNat_natCast] using
      ⟨y, hy.isWeakSplittingMap hss.epsilon_pos hss.epsilon_lt_one hss.radius_pos⟩
  have hk : k ≤ N := by
    exact_mod_cast hw.dimension_le_of_small_epsilon hK hg ha hTb
      hss.epsilon_pos hss.radius_pos hdim
  have hstart : splittingStart T η r ≤ splittingStart T ε r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hη0 hηε) (sq_nonneg r)) T
  have hend : splittingEnd T ε r ≤ splittingEnd T η r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hηε (sq_nonneg r)) T
  have hsub := Icc_subset_Icc hstart hend
  have horder := splitting_time_order (T := T) hε.1 hε.2 hss.radius_pos
  have horderη := splitting_time_order (T := T) hη.1 hη.2 hss.radius_pos
  have hb (i : Fin k) : IntegrableOn (F i)
      (Icc (splittingStart T η r) (splittingEnd T η r)) ∧
      (∫ t in (splittingStart T η r)..(splittingEnd T η r), F i t) ≤ η * r ^ 3 :=
    hy.almostRadial_exponential_pairing_small hss hst hS hK hg ha hTb hflow hη hsmall hα i
  have hp (i : Fin k) :
      (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), F i t) ≤ η * r ^ 3 :=
    (intervalIntegral.integral_mono_interval (μ := volume) hstart horder.1.le hend
      (Filter.Eventually.of_forall (fun t => integral_nonneg
        (fun x => mul_nonneg (Real.exp_pos _).le (abs_nonneg _))))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le horderη.1.le).mpr (hb i).1)).trans (hb i).2
  refine ⟨fun i => (hb i).1.mono_set hsub, ?_⟩
  calc
    _ ≤ ∑ _i : Fin k, η * r ^ 3 := Finset.sum_le_sum (fun i _ => hp i)
    _ = (k : ℝ) * (η * r ^ 3) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ((N : ℝ) + 1) * (η * r ^ 3) :=
      mul_le_mul_of_nonneg_right
        ((Nat.cast_le.mpr hk).trans (le_add_of_nonneg_right zero_le_one))
        (mul_nonneg hη0.le (pow_nonneg hss.radius_pos.le 3))
    _ = ε * r ^ 3 := by dsimp only [η]; field_simp


end RicciFlow.Bamler.Structure

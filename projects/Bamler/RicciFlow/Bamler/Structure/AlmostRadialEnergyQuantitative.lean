/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostRadialEnergyDefect
import RicciFlow.Bamler.Structure.AlmostRadialGradientMeanEnergy
import RicciFlow.Bamler.Structure.AlmostRadialPotentialMeanEnergy
import RicciFlow.Bamler.Structure.AlmostRadialWeightedPairings
import RicciFlow.Bamler.Structure.WeakSplittingSubband

/-! # Quantitative actual radial energy defect

The actual energy and mean producers are combined at every positive radius.
Positive tangent dimension is retained from the proved Nash-stability producer.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual third radial error has an explicit fourth-degree bound, with
the auxiliary weighted-pairing tolerance and original geometry kept visible. -/
theorem IsStrongSplittingMap.almostRadial_energy_defect_quantitative_bound
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε γ r Y : ℝ} {p : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r p y)
    (hss : IsAlmostSelfsimilar S K T δ r p) (hst : IsAlmostStatic S K T δ r p)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b) (hflow : Ioo a T ⊆ J.regular)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hγ : 0 < γ) (hγε : γ ≤ ε)
    (hcap : δ ≤ (min ε (16 : ℝ)⁻¹) ^ 2 / 32)
    (hdim : δ ≤ weakSplittingDimensionThreshold (Module.finrank ℝ E))
    (hweighted : δ ≤ almostRadialWeightedPairingThreshold (Module.finrank ℝ E) γ)
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p) :
    let n := (Module.finrank ℝ E : ℝ)
    let C := (32 * (n / 2 + 1) + 192 * n ^ 2) / ε ^ 2
    let D := almostRadialHessianError (Module.finrank ℝ E) ε δ
    let F := fun t => ∫ x,
      |normGradSqFun (S.base.metric t) (almostRadialPotential S.base.metric K T r p y t) x -
        4 * almostRadialPotential S.base.metric K T r p y t x|
      ∂conjugateKernelMeasure S.base.metric K T p t
    IntegrableOn F (Icc (splittingStart T ε r) (splittingEnd T ε r)) ∧
      (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), F t) ≤
        (Real.sqrt (Real.pi / ε) * (2 * Real.sqrt D * Real.sqrt C) +
          4 / ε * Real.sqrt (n / ε) * Real.sqrt D + 8 * n * δ / ε +
          δ * (32 * (1 + Y / ε) / ε ^ 2 + 16 * n / ε) +
          (4 * Real.sqrt (Real.pi / ε) + 2) * n * γ) * r ^ 4 := by
  classical
  let N := Module.finrank ℝ E
  let n := (N : ℝ)
  let C₀ := (32 * (n / 2 + 1) + 192 * n ^ 2) / ε ^ 2
  let D₀ := almostRadialHessianError N ε δ
  let g := S.base.metric
  let s := splittingStart T ε r
  let d := splittingEnd T ε r
  let q := almostRadialPotential g K T r p y
  let ν := fun t => conjugateKernelMeasure g K T p t
  let A := fun (f : ℝ → M → ℝ) => ∫ t in s..d, ∫ x, f t x ∂ν t
  let Qq := fun t x => normGradSqFun (g t) (q t) x
  let Q := fun i t x => normGradSqFun (g t) (y i t) x
  let P := fun i t x => (g t).inner x (gradientFun (g t) (q t) x)
    (gradientFun (g t) (y i t) x)
  let D := fun t x => normSq0S (g t) x 2
    (hessTensorAt (g t) (q t) x - (2 : ℝ) • (metricTensor0S (g t) x - ∑ j : Fin k,
      (differential1FormFun (I := I) (y j t) x).product
        (differential1FormFun (I := I) (y j t) x)))
  have hε0 := hε.1
  have hδ := hss.epsilon_pos
  have hr := hss.radius_pos
  have hγband : γ ∈ Ioo (0 : ℝ) 1 := ⟨hγ, hγε.trans_lt hε.2⟩
  have hη0 : 0 < min ε (16 : ℝ)⁻¹ := lt_min hε.1 (by norm_num)
  have hηsq : (min ε (16 : ℝ)⁻¹) ^ 2 ≤ min ε (16 : ℝ)⁻¹ := by
    have hη1 := (min_le_left ε (16 : ℝ)⁻¹).trans_lt hε.2
    nlinarith only [mul_nonneg hη0.le (sub_nonneg.mpr hη1.le)]
  have hδεhalf : δ ≤ ε / 2 := by
    linarith only [hcap, hηsq, min_le_left ε (16 : ℝ)⁻¹, hε.1]
  have hδε : δ ≤ ε := by linarith only [hδεhalf, hε.1]
  have hquarter : δ ≤ (min ε (1 / 4)) ^ 2 / 2 := by
    have hh := pow_le_pow_left₀ hη0.le
      (min_le_min_left ε (by norm_num : (16 : ℝ)⁻¹ ≤ 1 / 4)) 2
    linarith only [hcap, hh, sq_nonneg (min ε (1 / 4))]
  have hhessian : δ ≤ (min ε (16 : ℝ)⁻¹) ^ 2 / 2 := by
    linarith only [hcap, sq_nonneg (min ε (16 : ℝ)⁻¹)]
  have hflowδ : Ioo (splittingStart T δ r) T ⊆ J.regular :=
    fun t ht => hflow ⟨ha.trans_lt ht.1, ht.2⟩
  have hoδ := splitting_time_order (T := T) hδ hss.epsilon_lt_one hr
  have hcarrier : Icc (splittingStart T δ r) (splittingEnd T δ r) ⊆ J.carrier :=
    (Icc_subset_Icc le_rfl hoδ.2.le).trans hss.time_domain
  have hw := hy.isWeakSplittingMap hδ hss.epsilon_lt_one hr
  have hweak : IsWeaklySplit g K T δ r p (k : ℤ) := by
    unfold IsWeaklySplit
    simpa only [Int.toNat_natCast] using ⟨y, hw⟩
  have hk : k ≤ N := by
    exact_mod_cast hweak.dimension_le_of_small_epsilon hK hg ha hTb hδ hr hdim
  have hkr : (k : ℝ) ≤ n := Nat.cast_le.mpr hk
  have hstart : splittingStart T δ r ≤ s :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hδ hδε) (sq_nonneg r)) T
  have hend : d ≤ splittingEnd T δ r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hδε (sq_nonneg r)) T
  have ho := splitting_time_order (T := T) hε.1 hε.2 hr
  have hoγ := splitting_time_order (T := T) hγ hγband.2 hr
  have hstartγ : splittingStart T γ r ≤ s :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hγ hγε) (sq_nonneg r)) T
  have hendγ : d ≤ splittingEnd T γ r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hγε (sq_nonneg r)) T
  have hY (i : Fin k) : A (fun t x => |y i t x| * |P i t x|) ≤ γ * r ^ 4 := by
    have hh := (hy.almostRadial_weighted_pairings_small hss hst hS hK hg ha hTb hflow
      hγband hweighted i).1
    exact (intervalIntegral.integral_mono_interval hstartγ ho.1.le hendγ
      (Eventually.of_forall (fun t => integral_nonneg (fun x =>
        mul_nonneg (abs_nonneg _) (abs_nonneg _))))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hoγ.1.le).mpr hh.1)).trans hh.2
  have hG (i : Fin k) : A (fun t x => |P i t x| * Real.sqrt (Q i t x)) ≤ γ * r ^ 3 := by
    have hh := (hy.almostRadial_weighted_pairings_small hss hst hS hK hg ha hTb hflow
      hγband hweighted i).2
    have hb := (intervalIntegral.integral_mono_interval hstartγ ho.1.le hendγ
      (Eventually.of_forall (fun t => integral_nonneg (fun x =>
        mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hoγ.1.le).mpr hh.1)).trans hh.2
    simpa only [mul_comm] using hb
  have hDiag (i : Fin k) : A (fun t x => |Q i t x - 1|) ≤ δ * r ^ 2 := by
    have hv (t : ℝ) (x : M) : gradientFun (S.base.metric t) (y i t) x =
        gradFun (S.base.metric t) (y i t) x := rfl
    simpa only [ite_true, A, Q, ν, g, s, d, normGradSqFun, hv] using
      hw.gram_integral_le_subband hK hg ha hTb hδ hss.epsilon_lt_one hr
        hstart ho.1.le hend i i
  have hsum {f : Fin k → ℝ} {B : ℝ} (hB : 0 ≤ B) (hf : ∀ i, f i ≤ B) :
      ∑ i, f i ≤ n * B := by
    calc
      _ ≤ ∑ _i : Fin k, B := Finset.sum_le_sum (fun i _ => hf i)
      _ = (k : ℝ) * B := by simp only [Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
      _ ≤ n * B := mul_le_mul_of_nonneg_right hkr hB
  have hYsum := hsum (by positivity : 0 ≤ γ * r ^ 4) hY
  have hGsum := hsum (by positivity : 0 ≤ γ * r ^ 3) hG
  have hDiagSum := hsum (by positivity : 0 ≤ δ * r ^ 2) hDiag
  have hD := hy.almostRadial_hessian_energy_integrable_and_le hss hst hS hK hg ha hTb hflow
    hε hhessian hdim
  have hQq := hy.almostRadial_gradient_energy_integrable_and_le hss hS hK hg ha hTb hflowδ
    hε hquarter
  have hQbound : A Qq ≤ C₀ * r ^ 4 := by
    have hksq := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) k) hkr 2
    have hratio : δ / ε ≤ 1 := (div_le_one hε.1).mpr hδε
    calc
      _ ≤ (32 * (n / 2 + δ / ε) + 192 * (k : ℝ) ^ 2) * r ^ 4 / ε ^ 2 := hQq.2
      _ ≤ (32 * (n / 2 + 1) + 192 * n ^ 2) * r ^ 4 / ε ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hratio) (by norm_num))
            (mul_le_mul_of_nonneg_left hksq (by norm_num))) (pow_nonneg hr.le 4)) (sq_nonneg ε)
      _ = _ := by ring
  have hsqrt {A B ρ : ℝ} (hρ : 0 ≤ ρ) (hb : A ≤ B * ρ ^ 2) :
      Real.sqrt A ≤ Real.sqrt B * ρ := by
    apply (Real.sqrt_le_sqrt hb).trans_eq
    rw [mul_comm B, Real.sqrt_mul (sq_nonneg ρ), Real.sqrt_sq hρ, mul_comm]
  have hDr : Real.sqrt (A D) ≤ Real.sqrt D₀ * r := hsqrt hr.le hD.2
  have hQr : Real.sqrt (A Qq) ≤ Real.sqrt C₀ * r ^ 2 :=
    hsqrt (sq_nonneg r) (hQbound.trans_eq (by ring))
  have hGbound : 2 * Real.sqrt (A D) * Real.sqrt (A Qq) +
      4 * ∑ i, A (fun t x => |P i t x| * Real.sqrt (Q i t x)) ≤
      2 * (Real.sqrt D₀ * r) * (Real.sqrt C₀ * r ^ 2) + 4 * (n * (γ * r ^ 3)) :=
    add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hDr (by norm_num)) hQr
      (Real.sqrt_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_left hGsum (by norm_num))
  have hM := hy.almostRadial_gradient_mean_integrable_and_le hS hK hg ha hTb hcarrier
    hδ hε hδε hr
  have hMbound : (∫ t in s..d, |∫ x, Qq t x - 8 * (T - t) * (n - (k : ℝ)) ∂ν t|) ≤
      (4 / ε * Real.sqrt (n / ε) * Real.sqrt D₀ + 8 * n * δ / ε + 2 * n * γ) * r ^ 4 := by
    apply hM.2.trans
    calc
      _ ≤ 4 * (r ^ 2 / ε) * Real.sqrt (n * (r ^ 2 / ε)) * (Real.sqrt D₀ * r) +
          8 * (r ^ 2 / ε) * (n * (δ * r ^ 2)) + 2 * (n * (γ * r ^ 4)) :=
        add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left hDr (by positivity))
          (mul_le_mul_of_nonneg_left hDiagSum (by positivity)))
          (mul_le_mul_of_nonneg_left hYsum (by norm_num))
      _ = _ := by
        rw [show n * (r ^ 2 / ε) = r ^ 2 * (n / ε) by ring,
          Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
        ring
  have hV := hy.almostRadial_potential_mean_integrable_and_le hss hS hK hg ha hTb hflowδ
    hε hδεhalf hanchor
  have hVbound : (∫ t in s..d, |∫ x, 4 * q t x - 8 * (T - t) * (n - (k : ℝ)) ∂ν t|) ≤
      δ * (32 * (1 + Y / ε) / ε ^ 2 + 16 * n / ε) * r ^ 4 := by
    apply hV.2.trans
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr.le 4)
    apply mul_le_mul_of_nonneg_left _ hδ.le
    exact add_le_add le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hkr (by norm_num)) hε.1.le)
  have hE := hy.almostRadial_energy_defect_integrable_and_le hS hK hg ha hTb hflowδ
    hcarrier hδ hε hδε hr
  refine ⟨hE.1, hE.2.trans ?_⟩
  have hb := add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hGbound (Real.sqrt_nonneg (Real.pi * (r ^ 2 / ε))))
    hMbound) hVbound
  have hcoef : Real.sqrt (Real.pi * (r ^ 2 / ε)) = Real.sqrt (Real.pi / ε) * r := by
    rw [show Real.pi * (r ^ 2 / ε) = r ^ 2 * (Real.pi / ε) by ring,
      Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le, mul_comm]
  apply hb.trans_eq
  rw [hcoef]
  dsimp only [C₀, D₀, n, N]
  ring

end RicciFlow.Bamler.Structure

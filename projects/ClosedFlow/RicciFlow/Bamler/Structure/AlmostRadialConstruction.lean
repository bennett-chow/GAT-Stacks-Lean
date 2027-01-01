/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostRadialParameters
import RicciFlow.Bamler.Structure.AlmostRadialWeightedHessianEnergy
import RicciFlow.Bamler.Structure.AlmostRadialWeightedEnergySmall
import RicciFlow.Bamler.Structure.AlmostRadialWeightedTimeEnergy

/-! # Simultaneous estimates for the prescribed almost-radial function

Bamler III, Prop_construction_almost_radial, in the current smooth regular
flow domain and positive tangent dimension. Every positive tolerance is allowed.
The entire unordered target band is smooth and integrable, including when
epsilon is at least one and the oriented time integral reverses.
The first four normalizations are literal. The full-dimensional fifth uses
homogeneous r^-4 for both terms; it agrees with the printed fifth at r=1.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Bamler.Structure

private theorem radial_band_integral_le {T r η ε : ℝ} {F : ℝ → ℝ}
    (hη : η ∈ Ioo (0 : ℝ) 1) (hηε : η ≤ ε) (hr : 0 < r)
    (hi : IntegrableOn F (Icc (splittingStart T η r) (splittingEnd T η r)))
    (hF : ∀ t, 0 ≤ F t) :
    (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), F t) ≤
      ∫ t in (splittingStart T η r)..(splittingEnd T η r), F t := by
  have hs : splittingStart T η r ≤ splittingStart T ε r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hη.1 hηε) (sq_nonneg r)) T
  have hd : splittingEnd T ε r ≤ splittingEnd T η r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hηε (sq_nonneg r)) T
  have ho := (splitting_time_order (T := T) hη.1 hη.2 hr).1.le
  rcases le_total (splittingStart T ε r) (splittingEnd T ε r) with hεo | hεo
  · exact intervalIntegral.integral_mono_interval hs hεo hd
      (Filter.Eventually.of_forall hF) ((intervalIntegrable_iff_integrableOn_Icc_of_le ho).mpr hi)
  · have hneg : (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), F t) ≤ 0 := by
      rw [intervalIntegral.integral_symm]
      exact neg_nonpos.mpr (intervalIntegral.integral_nonneg_of_forall hεo hF)
    exact hneg.trans (intervalIntegral.integral_nonneg_of_forall ho hF)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The prescribed radial function is smooth and satisfies all four weighted
radial estimates simultaneously, plus the homogeneous full-dimensional fifth.
The single threshold precedes all geometric data, and epsilon may be any positive real. -/
theorem IsStrongSplittingMap.almostRadial_homogeneous_estimates
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r α Y : ℝ} {p : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r p y)
    (hss : IsAlmostSelfsimilar S K T δ r p) (hst : IsAlmostStatic S K T δ r p)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b) (hflow : Ioo a T ⊆ J.regular)
    (hε : 0 < ε) (hsmall : δ ≤ almostRadialThreshold (Module.finrank ℝ E) Y ε)
    (hα : α ∈ Icc (0 : ℝ) (1 / (5120 * ((Module.finrank ℝ E : ℝ) + 2))))
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p) :
    let g := S.base.metric
    let q := almostRadialPotential g K T r p y
    let w := fun t x => Real.exp (α * kernelPotential g K t T p x)
    let ν := fun t => conjugateKernelMeasure g K T p t
    let B := uIcc (splittingStart T ε r) (splittingEnd T ε r)
    let Hq := fun t => ∫ x, normSq0S (g t) x 2
      (hessTensorAt (g t) (q t) x - (2 : ℝ) • (metricTensor0S (g t) x - ∑ i : Fin k,
        (differential1FormFun (I := I) (y i t) x).product
          (differential1FormFun (I := I) (y i t) x))) * w t x ∂ν t
    let Pq := fun i t => ∫ x, w t x * |(g t).inner x (gradientFun (g t) (q t) x)
      (gradientFun (g t) (y i t) x)| ∂ν t
    let Eq := fun t => ∫ x, |normGradSqFun (g t) (q t) x - 4 * q t x| * w t x ∂ν t
    let Dq := fun t => ∫ x, |deriv (fun s => q s x) t| * w t x ∂ν t
    let Fq := fun t => ∫ x, (|q t x| + normGradSqFun (g t) (q t) x) * w t x ∂ν t
    let A := fun F => ∫ t in (splittingStart T ε r)..(splittingEnd T ε r), F t
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry q) (B ×ˢ univ) ∧
      IntegrableOn Hq B ∧ (∀ i, IntegrableOn (Pq i) B) ∧ IntegrableOn Eq B ∧
      IntegrableOn Dq B ∧
      r⁻¹ ^ 2 * A Hq ≤ ε ∧ (∑ i : Fin k, r⁻¹ ^ 3 * A (Pq i)) ≤ ε ∧
      r⁻¹ ^ 4 * A Eq ≤ ε ∧ r⁻¹ ^ 2 * A Dq ≤ ε ∧
      (k = Module.finrank ℝ E → IntegrableOn Fq B ∧ r⁻¹ ^ 4 * A Fq ≤ ε) := by
  classical
  dsimp only
  let η := min (min ε ε⁻¹) (1 / 2)
  have hη0 : 0 < η := lt_min (lt_min hε (inv_pos.mpr hε)) (by norm_num)
  have hη1 : η < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hη : η ∈ Ioo (0 : ℝ) 1 := ⟨hη0, hη1⟩
  have hηε : η ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have hδ := hss.epsilon_pos
  have hr := hss.radius_pos
  have hoδ := splitting_time_order (T := T) hδ hss.epsilon_lt_one hr
  let : PreconnectedSpace M :=
    hK.preconnectedSpace ((ha.trans_lt (hoδ.1.trans hoδ.2)).trans_le hTb)
  let : ConnectedSpace M := { toNonempty := ⟨p⟩ }
  have hs := almostRadialThreshold_spec (Module.finrank ℝ E) Y hε
  have htimecap := hsmall.trans hs.2.2.2.2
  have hcap := htimecap.trans
    (almostRadialWeightedTimeThreshold_spec (Module.finrank ℝ E) Y hη0).2.2.1
  have hmin0 : 0 < min η (1 / 32) := lt_min hη0 (by norm_num)
  have hmin1 := (min_le_left η (1 / 32)).trans_lt hη1
  have hminsq : (min η (1 / 32)) ^ 2 ≤ min η (1 / 32) := by
    nlinarith only [mul_nonneg hmin0.le (sub_nonneg.mpr hmin1.le)]
  have hδη : δ ≤ η := by linarith only [hcap, hminsq, min_le_left η (1 / 32), hη0]
  have hηεinv : η ≤ ε⁻¹ := (min_le_left _ _).trans (min_le_right _ _)
  have hεηinv : ε ≤ η⁻¹ := le_inv_of_le_inv₀ hη0 hηεinv
  have hsηε : splittingStart T η r ≤ splittingStart T ε r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hη0 hηε) (sq_nonneg r)) T
  have hdηε : splittingEnd T ε r ≤ splittingEnd T η r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hηε (sq_nonneg r)) T
  have hsother : splittingStart T η r ≤ splittingEnd T ε r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hεηinv (sq_nonneg r)) T
  have hdother : splittingStart T ε r ≤ splittingEnd T η r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hηεinv (sq_nonneg r)) T
  have hsubη := uIcc_subset_Icc ⟨hsηε, hdother⟩ ⟨hsother, hdηε⟩
  have hsubδη : Icc (splittingStart T η r) (splittingEnd T η r) ⊆
      Icc (splittingStart T δ r) (splittingEnd T δ r) :=
    Icc_subset_Icc
      (sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hδ hδη) (sq_nonneg r)) T)
      (sub_le_sub_left (mul_le_mul_of_nonneg_right hδη (sq_nonneg r)) T)
  have hsubδ := hsubη.trans hsubδη
  have hq := almostRadialPotential_contMDiffOn hK hTb
    (show uIcc (splittingStart T ε r) (splittingEnd T ε r) ⊆ Ico a T from
      fun t ht => ⟨ha.trans (hsubδ ht).1, (hsubδ ht).2.trans_lt hoδ.2⟩)
    (fun i => (hy.smooth i).mono (prod_mono hsubδ Subset.rfl)) r p
  have hα16 : α ∈ Icc (0 : ℝ) (1 / 16) := by
    have hN : 0 ≤ (Module.finrank ℝ E : ℝ) := Nat.cast_nonneg _
    have hh := (le_div_iff₀ (show 0 < 5120 * ((Module.finrank ℝ E : ℝ) + 2) by positivity)).mp hα.2
    refine ⟨hα.1, ?_⟩
    nlinarith only [hh, mul_nonneg hN hα.1]
  have hH := hy.almostRadial_weighted_hessian_energy_small hss hst hS hK hg ha hTb hflow
    hη (hsmall.trans hs.2.1) hα hanchor
  have hP := hy.almostRadial_exponential_pairing_sum_small hss hst hS hK hg ha hTb hflow
    hη (hsmall.trans hs.2.2.1) hα16
  have hE := hy.almostRadial_weighted_energy_defect_small hss hst hS hK hg ha hTb hflow
    hη (hsmall.trans hs.2.2.2.1) hα hanchor
  have hD := hy.almostRadial_weighted_time_defect_small hss hst hS hK hg ha hTb hflow
    hη htimecap hα hanchor
  have normalize (m : ℕ) (A : ℝ) (hA : A ≤ η * r ^ m) : r⁻¹ ^ m * A ≤ ε := by
    have hb := mul_le_mul_of_nonneg_left
      (hA.trans (mul_le_mul_of_nonneg_right hηε (pow_nonneg hr.le m)))
      (pow_nonneg (inv_nonneg.mpr hr.le) m)
    calc
      r⁻¹ ^ m * A ≤ r⁻¹ ^ m * (ε * r ^ m) := hb
      _ = ε * (r⁻¹ ^ m * r ^ m) := by ring
      _ = ε := by rw [← mul_pow, inv_mul_cancel₀ hr.ne', one_pow, mul_one]
  have shrink (F : ℝ → ℝ) (m : ℕ)
      (hi : IntegrableOn F (Icc (splittingStart T η r) (splittingEnd T η r)))
      (hF : ∀ t, 0 ≤ F t)
      (hb : (∫ t in (splittingStart T η r)..(splittingEnd T η r), F t) ≤ η * r ^ m) :
      r⁻¹ ^ m * (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), F t) ≤ ε :=
    normalize m _ ((radial_band_integral_le hη hηε hr hi hF).trans hb)
  refine ⟨hq, hH.1.mono_set hsubη, fun i => (hP.1 i).mono_set hsubη,
    hE.1.mono_set hsubη, hD.1.mono_set hsubη,
    shrink _ 2 hH.1 (fun t => integral_nonneg (fun x =>
      mul_nonneg (normSq0S_nonneg _ _ _ _) (Real.exp_pos _).le)) hH.2,
    ?_, shrink _ 4 hE.1 (fun t => integral_nonneg (fun x =>
      mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)) hE.2,
    shrink _ 2 hD.1 (fun t => integral_nonneg (fun x =>
      mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)) hD.2, ?_⟩
  · rw [← Finset.mul_sum]
    apply normalize 3
    apply le_trans (Finset.sum_le_sum (fun i _ => radial_band_integral_le hη hηε hr
      (hP.1 i) (fun t => integral_nonneg (fun x =>
        mul_nonneg (Real.exp_pos _).le (abs_nonneg _))))) hP.2
  · intro hk
    subst k
    have hF := hy.almostRadial_weighted_fullDimension_energy_small hss hst hS hK hg
      ha hTb hflow hη (hsmall.trans hs.2.2.2.1) hα hanchor
    exact ⟨hF.1.mono_set hsubη, shrink _ 4 hF.1 (fun t => integral_nonneg (fun x =>
      mul_nonneg (add_nonneg (abs_nonneg _) (normGradSqFun_nonneg _ _ _))
        (Real.exp_pos _).le)) hF.2⟩

end RicciFlow.Bamler.Structure

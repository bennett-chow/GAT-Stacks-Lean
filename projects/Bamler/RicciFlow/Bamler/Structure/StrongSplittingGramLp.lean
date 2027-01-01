/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.StrongSplittingGramL1
import RicciFlow.Bamler.Structure.StrongSplittingGradientLp
import RicciFlow.Geometry.Operator.Gradient.PairingLp

/-! # Uniform higher-power Gram errors of strong splitting coordinates

Bamler III, arXiv:2009.03243v2, `Prop_properties_splitting_map`,
`eq_nabyinabyj_p` for the entire real p-range at alpha = 0. All radii
and both endpoints of the target band are included.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A quantitative bound for the whole real power range on the closed
epsilon band, independent of radius, dimension and entropy. -/
theorem IsStrongSplittingMap.gram_rpow_integral_le_on_epsilon_band
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r t p : ℝ} {z : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r z y)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo (splittingStart T δ r) T ⊆ J.regular)
    (hcarrier : Icc (splittingStart T δ r) (splittingEnd T δ r) ⊆ J.carrier)
    (hδ : 0 < δ) (hε : ε ∈ Ioo (0 : ℝ) 1) (hsmall : δ ≤ ε ^ 2 / 32) (hr : 0 < r)
    (ht : t ∈ Icc (splittingStart T ε r) (splittingEnd T ε r))
    (hp : p ∈ Icc (1 : ℝ) ε⁻¹) (i j : Fin k) :
    (∫ x, |(S.base.metric t).inner x
      (gradientFun (S.base.metric t) (y i t) x)
      (gradientFun (S.base.metric t) (y j t) x) - (if i = j then 1 else 0)| ^ p
      ∂conjugateKernelMeasure S.base.metric K T z t) ≤
      Real.sqrt (9 * δ / ε) * (3 : ℝ) ^ ε⁻¹ := by
  have hεpos : 0 < ε := hε.1
  have hεsq : ε ^ 2 ≤ ε := by
    nlinarith only [mul_nonneg hε.1.le (sub_nonneg.mpr hε.2.le)]
  have hδε : δ ≤ ε / 4 := by linarith only [hsmall, hεsq, hε.1]
  have hδe : δ ≤ ε := by linarith only [hδε, hε.1]
  have hδ1 : δ < 1 := hδe.trans_lt hε.2
  let θ := ε / 4
  let q := 2 * p - 1
  let g := S.base.metric t
  let ν := conjugateKernelMeasure S.base.metric K T z t
  let F := fun x => |g.inner x (gradientFun g (y i t) x)
    (gradientFun g (y j t) x) - (if i = j then 1 else 0)|
  have hθ : θ ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp [θ]; positivity,
    by dsimp [θ]; linarith only [hε.2]⟩
  have hδθ : δ ≤ θ ^ 2 / 2 := by dsimp [θ]; nlinarith only [hsmall]
  have hθe : θ ≤ ε := by dsimp [θ]; linarith only [hε.1]
  have hsubθ : Icc (splittingStart T ε r) (splittingEnd T ε r) ⊆
      Icc (splittingStart T θ r) (splittingEnd T θ r) :=
    Icc_subset_Icc (sub_le_sub_left
      (mul_le_mul_of_nonneg_right (inv_anti₀ hθ.1 hθe) (sq_nonneg r)) T)
      (sub_le_sub_left (mul_le_mul_of_nonneg_right hθe (sq_nonneg r)) T)
  have hsubδ : Icc (splittingStart T ε r) (splittingEnd T ε r) ⊆
      Icc (splittingStart T δ r) (splittingEnd T δ r) :=
    Icc_subset_Icc (sub_le_sub_left
      (mul_le_mul_of_nonneg_right (inv_anti₀ hδ hδe) (sq_nonneg r)) T)
      (sub_le_sub_left (mul_le_mul_of_nonneg_right hδe (sq_nonneg r)) T)
  have htδ := hsubδ ht
  have htT := ht.2.trans_lt (splitting_time_order hε.1 hε.2 hr).2
  let := hK.isProbabilityMeasure_conjugate (ha.trans htδ.1) htT.le hTb z
  have hq : 1 ≤ q := by dsimp [q]; linarith only [hp.1]
  have h2q : 2 * q ∈ Icc (1 : ℝ) θ⁻¹ := by
    have heq : θ⁻¹ = 4 * ε⁻¹ := by dsimp [θ]; ring
    rw [heq]
    dsimp only [q]
    constructor <;> linarith only [hp.1, hp.2]
  have hi := hy.gradient_lp_sq_le_on_epsilon_band hS hK hg ha hTb hflow hcarrier
    hδ hθ hδθ hr (hsubθ ht) h2q i
  have hj := hy.gradient_lp_sq_le_on_epsilon_band hS hK hg ha hTb hflow hcarrier
    hδ hθ hδθ hr (hsubθ ht) h2q j
  have hus (l : Fin k) : ContMDiff I 𝓘(ℝ) ∞ (y l t) := contMDiffOn_univ.mp
    ((hy.smooth l).comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun x _ => ⟨htδ, mem_univ x⟩))
  have hord := splitting_time_order (T := T) hδ hδ1 hr
  have hmetric := hg.contMDiffOn.mono (prod_mono
    (show Icc (splittingStart T δ r) (splittingEnd T δ r) ⊆ Icc a b from
      fun q hq => ⟨ha.trans hq.1, (hq.2.trans hord.2.le).trans hTb⟩) Subset.rfl)
  have hpair := gradient_pairing_contMDiffOn_family S.base.metric hmetric
    (y i) (y j) (hy.smooth i) (hy.smooth j)
  have hSc : Continuous (fun x => g.inner x (gradientFun g (y i t) x)
      (gradientFun g (y j t) x) - (if i = j then 1 else 0)) := by
    have hc := (hpair.sub (contMDiffOn_const (c := (if i = j then 1 else 0 : ℝ)))).continuousOn
    exact (hc.comp_continuous (continuous_const.prodMk continuous_id)
      (fun x => ⟨htδ, mem_univ x⟩))
  have hFc : Continuous F := hSc.abs
  have hF0 (x : M) : 0 ≤ F x := abs_nonneg _
  have hnorm : lpNorm F (ENNReal.ofReal q) ν ≤ 3 := by
    have hn := gradient_pairing_error_lpNorm_le (μ := ν) g (hus i) (hus j) hq
      (if i = j then 1 else 0)
    have hconst : |(if i = j then 1 else 0 : ℝ)| ≤ 1 := by split_ifs <;> norm_num
    have he : lpNorm F (ENNReal.ofReal q) ν =
        lpNorm (fun x => g.inner x (gradientFun g (y i t) x)
          (gradientFun g (y j t) x) - (if i = j then 1 else 0)) (ENNReal.ofReal q) ν := by
      exact lpNorm_fun_abs hSc.aestronglyMeasurable _
    rw [he]
    linarith only [hn, hi, hj, hconst, hδ1]
  have hf1 : Integrable F ν := hFc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hfq : Integrable (fun x => F x ^ q) ν :=
    (hFc.rpow_const (fun _ => Or.inr (by linarith only [hq]))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hL1 := hy.gram_l1_le_on_epsilon_band hS hK hg ha hTb
    ((Ioo_subset_Ioo le_rfl hord.2.le).trans hflow) hcarrier hδ hε hδε hr ht i j
  have hmom : (∫ x, F x ^ q ∂ν) ≤ (3 : ℝ) ^ q := by
    rw [← lpNorm_rpow_eq_integral_of_nonneg hFc.aestronglyMeasurable hF0
      (show 0 < q by linarith only [hq])]
    exact Real.rpow_le_rpow lpNorm_nonneg hnorm (by linarith only [hq])
  have hsqrt : Real.sqrt (∫ x, F x ^ q ∂ν) ≤ (3 : ℝ) ^ ε⁻¹ := by
    calc
      _ ≤ Real.sqrt ((3 : ℝ) ^ q) := Real.sqrt_le_sqrt hmom
      _ = (3 : ℝ) ^ (q * (1 / 2)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by dsimp [q]; linarith only [hp.2])
  have hb := integral_rpow_le_sqrt_first_mul_sqrt_higher hp.1 hf1 hfq hF0
  exact hb.trans (mul_le_mul (Real.sqrt_le_sqrt hL1) hsqrt
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- The full unweighted real-p Gram clause, with an explicit positive
tolerance independent of entropy, dimension and radius. -/
theorem IsStrongSplittingMap.gram_rpow_integral_small
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r t p : ℝ} {z : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r z y)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo (splittingStart T δ r) T ⊆ J.regular)
    (hcarrier : Icc (splittingStart T δ r) (splittingEnd T δ r) ⊆ J.carrier)
    (hδ : 0 < δ) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hsmall : δ ≤ min (ε ^ 2 / 32) (ε ^ 3 / (9 * ((3 : ℝ) ^ ε⁻¹) ^ 2))) (hr : 0 < r)
    (ht : t ∈ Icc (splittingStart T ε r) (splittingEnd T ε r))
    (hp : p ∈ Icc (1 : ℝ) ε⁻¹) (i j : Fin k) :
    (∫ x, |(S.base.metric t).inner x
      (gradientFun (S.base.metric t) (y i t) x)
      (gradientFun (S.base.metric t) (y j t) x) - (if i = j then 1 else 0)| ^ p
      ∂conjugateKernelMeasure S.base.metric K T z t) ≤ ε := by
  apply (hy.gram_rpow_integral_le_on_epsilon_band hS hK hg ha hTb hflow hcarrier
    hδ hε (hsmall.trans (min_le_left _ _)) hr ht hp i j).trans
  have hεpos : 0 < ε := hε.1
  let C := (3 : ℝ) ^ ε⁻¹
  have hC : 0 < C := Real.rpow_pos_of_pos (by norm_num) _
  have hd := (le_div_iff₀ (show 0 < 9 * C ^ 2 by positivity)).mp
    (hsmall.trans (min_le_right _ _))
  have hs : (9 * δ / ε) * C ^ 2 ≤ ε ^ 2 := by
    apply (mul_le_mul_iff_right₀ hεpos).mp
    have he : ε * ((9 * δ / ε) * C ^ 2) = 9 * δ * C ^ 2 := by field_simp
    rw [he]
    nlinarith only [hd]
  apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) hC.le) hε.1.le).mp
  rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 9 * δ / ε)]
  exact hs

end RicciFlow.Bamler.Structure

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.WeightedTimeSlice
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.WeightedSliceRecovery

/-! # The distinguished-time improved weighted estimate -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

/-- A dimension/entropy constant for all five distinguished-time terms. -/
def improvedL2SliceConstant (n : ℕ) (Y : ℝ) : ℝ :=
  5 * weightedBracketScalarTimeConstant n Y +
    (28 * n + 8 * weightedPotentialLowerConstant n Y + 2) * Real.exp (11 * n)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Bamler III `eq_improved_L2_bound_2`, with the complete five-term
integrand and exponent `2α`, at arbitrary base time and radius. -/
theorem integral_improved_weighted_energy_at_scale_le
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b T r α Y : ℝ} (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (ha : a ≤ T - 2 * r ^ 2) (hr : 0 < r) (hTb : T ≤ b) (p : M)
    (hα : α ∈ Icc (0 : ℝ) (1 / (5120 * ((Module.finrank ℝ E : ℝ) + 2))))
    (hN : -Y ≤ pointedNashEntropy S.base.metric K (T - 2 * r ^ 2) T p) :
    let t := T - r ^ 2
    let τ := T - t
    let f := kernelPotential S.base.metric K t T p
    (∫ x, (τ * |metricScalarAt (S.base.metric t) x| +
      τ * |laplacian (LeviCivita (S.base.metric t)) (S.base.metric t) f x| +
      τ * normGradSqFun (S.base.metric t) f x + Real.exp (α * f x) + 1) *
      Real.exp (2 * α * f x) ∂conjugateKernelMeasure S.base.metric K T p t) ≤
      improvedL2SliceConstant (Module.finrank ℝ E) Y := by
  let n : ℝ := Module.finrank ℝ E
  let t := T - r ^ 2
  let τ := T - t
  let f := kernelPotential S.base.metric K t T p
  let w := perelmanDifferentialBracket (S.base.metric t) τ f
  let R := metricScalarAt (S.base.metric t)
  let L := laplacian (LeviCivita (S.base.metric t)) (S.base.metric t) f
  let q := normGradSqFun (S.base.metric t) f
  let e := fun x => Real.exp (2 * α * f x)
  let ν := conjugateKernelMeasure S.base.metric K T p t
  let μ := riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t)
  let B := weightedPotentialLowerConstant (Module.finrank ℝ E) Y
  let C := weightedBracketScalarTimeConstant (Module.finrank ℝ E) Y
  let Z := ∫ x, e x ∂ν
  let V := ∫ x, (|w x| + |τ * R x|) * e x ∂ν
  let F := ∫ x, |f x| * e x ∂ν
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hB : 0 ≤ B := le_max_left _ _
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hτeq : τ = r ^ 2 := by dsimp only [τ, t]; ring
  have hτ : 0 < τ := hτeq.symm ▸ hr2
  have ht : t ∈ Ico (T - (19 / 10) * r ^ 2) T := by
    dsimp only [t]
    constructor <;> linarith only [hr2]
  have hat : a < t := by dsimp only [t]; linarith only [ha, hr2]
  have hsmall : α * (5120 * (n + 2)) ≤ 1 := (le_div_iff₀ (by positivity)).mp hα.2
  have h2small : 2 * α ∈ Icc (0 : ℝ) (1 / (2560 * (n + 2))) := by
    refine ⟨mul_nonneg (by norm_num) hα.1, (le_div_iff₀ (by positivity)).mpr ?_⟩
    nlinarith only [hsmall]
  have h2quarter : 2 * α ≤ 1 / 4 := by nlinarith only [hsmall, mul_nonneg hn hα.1]
  have h2half : 2 * α ∈ Icc (0 : ℝ) (1 / 2) :=
    ⟨h2small.1, h2quarter.trans (by norm_num)⟩
  have h3half : 3 * α ∈ Icc (0 : ℝ) (1 / 2) := by
    refine ⟨mul_nonneg (by norm_num) hα.1, ?_⟩
    nlinarith only [hsmall, mul_nonneg hn hα.1]
  let : IsProbabilityMeasure ν := hK.isProbabilityMeasure_conjugate hat.le ht.2.le hTb p
  have hf := kernelPotential_contMDiff hK hat.le ht.2 hTb p
  have hu : ContMDiff I 𝓘(ℝ) ∞ (fun x => K p T x t) :=
    (hK.smooth.contMDiff_spatial hat.le ht.2 hTb).comp (contMDiff_const.prodMk contMDiff_id)
  have hpos := hK.positive t T hat.le ht.2 hTb p
  have hcanon := perelmanPotential_eq_kernelPotential hK hat.le ht.2 hTb p
  have he : Continuous e := Real.continuous_exp.comp (continuous_const.mul hf.continuous)
  have hw : Continuous w :=
    (perelmanDifferentialBracket_contMDiff (S.base.metric t) τ hf).continuous
  have hR : Continuous R := (metricScalar_smooth (S.base.metric t)).continuous
  have hL : Continuous L := (contMDiff_laplacian_leviCivita (S.base.metric t) hf).continuous
  have hq : Continuous q := (normGradSqFun_contMDiff (S.base.metric t) hf).continuous
  have hi {v : M → ℝ} (hc : Continuous v) : Integrable v ν :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hconvert (v : M → ℝ) : (∫ x, v x ∂ν) = ∫ x, K p T x t * v x ∂μ := by
    dsimp only [ν, μ]
    rw [conjugateKernelMeasure_of_lt S.base.metric K ht.2,
      integral_withDensity_eq_integral_toReal_smul
        hu.continuous.measurable.ennreal_ofReal (by simp)]
    simp only [sliceVolume, ENNReal.toReal_ofReal (hpos _).le, smul_eq_mul]
  have hmass {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) (1 / 2)) :
      (∫ x, Real.exp (β * f x) ∂ν) ≤ Real.exp (11 * n) := by
    have hm := integral_exp_kernelPotential_le_on_inner_slab S hS hflow hcarrier hg hK
      ha hr hTb ht p hβ
    exact hm.trans (Real.exp_le_exp.mpr
      (mul_le_of_le_one_right (show 0 ≤ 11 * n by positivity) (hβ.2.trans (by norm_num))))
  have hZ : Z ≤ Real.exp (11 * n) := hmass h2half
  have hV : V ≤ C :=
    integral_abs_bracket_scalar_at_scale_le S hS hflow hcarrier hg hK ha hr hTb p h2small hN
  have hflower := kernelPotential_ge_on_inner_slab S hS hflow hcarrier hg hK ha hr hTb ht p hN
  have hsign (x : M) :=
    kernel_perelmanDifferentialBracket_nonpos S hS hflow hg hK hat.le ht.2 hTb p x
  have hRlow := scalar_curvature_ge_on_inner_slab S hS hflow hcarrier ha hr ht
  have hFraw : F ≤ (6 * n + 2 * B) * Z := by
    have hs := integral_density_exp_abs_potential_le (S.base.metric t) hτ hu hpos
      h2half.2 hB hRlow (fun x => by rw [hcanon]; exact hflower x)
      (fun x => by rw [hcanon]; exact hsign x)
    dsimp only at hs
    rw [hcanon] at hs
    have hc : n - τ * (-5 * n / r ^ 2) + 2 * B = 6 * n + 2 * B := by
      rw [hτeq]
      field_simp [hr.ne']
      ring
    change (∫ x, K p T x t * Real.exp (2 * α * f x) * |f x| ∂μ) ≤
      (n - τ * (-5 * n / r ^ 2) + 2 * B) * ∫ x, K p T x t * e x ∂μ at hs
    rw [hc] at hs
    change (∫ x, |f x| * e x ∂ν) ≤ (6 * n + 2 * B) * ∫ x, e x ∂ν
    rw [hconvert, hconvert]
    simpa only [e, mul_assoc, mul_comm, mul_left_comm] using hs
  have hF : F ≤ (6 * n + 2 * B) * Real.exp (11 * n) :=
    hFraw.trans (mul_le_mul_of_nonneg_left hZ (by positivity))
  have hrecover : (∫ x, (τ * |L x| + τ * q x) * e x ∂ν) ≤
      4 * ∫ x, (|w x| + |τ * R x| + |f x| + n) * e x ∂ν := by
    have hs := integral_density_exp_gradient_laplacian_le (S.base.metric t) hτ hu hpos h2quarter
    dsimp only at hs
    rw [hcanon] at hs
    rw [hconvert, hconvert]
    simpa only [μ, w, L, q, R, f, e, τ, n, mul_assoc, mul_comm, mul_left_comm] using hs
  have hVi : Integrable (fun x => (|w x| + |τ * R x|) * e x) ν :=
    hi ((hw.abs.add (continuous_const.mul hR).abs).mul he)
  have hFi : Integrable (fun x => |f x| * e x) ν := hi (hf.continuous.abs.mul he)
  have hG : (∫ x, (τ * |L x| + τ * q x) * e x ∂ν) ≤
      4 * C + (28 * n + 8 * B) * Real.exp (11 * n) := by
    have hsplit : (∫ x, (|w x| + |τ * R x| + |f x| + n) * e x ∂ν) = V + F + n * Z := by
      have heq (x : M) : (|w x| + |τ * R x| + |f x| + n) * e x =
          (|w x| + |τ * R x|) * e x + |f x| * e x + n * e x := by ring
      simp_rw [heq]
      erw [integral_add (hVi.add hFi) ((hi he).const_mul n), integral_add hVi hFi,
        integral_const_mul]
    rw [hsplit] at hrecover
    have hnZ := mul_le_mul_of_nonneg_left hZ hn
    nlinarith only [hrecover, hV, hF, hnZ]
  have hRi : Integrable (fun x => τ * |R x| * e x) ν :=
    hi ((continuous_const.mul hR.abs).mul he)
  have hRbound : (∫ x, τ * |R x| * e x ∂ν) ≤ C := by
    apply le_trans ?_ hV
    apply integral_mono hRi hVi
    intro x
    change τ * |R x| * e x ≤ (|w x| + |τ * R x|) * e x
    have heq : |τ * R x| = τ * |R x| := by rw [abs_mul, abs_of_pos hτ]
    rw [heq]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _)) (Real.exp_pos _).le
  have heα : Continuous (fun x => Real.exp (α * f x)) :=
    Real.continuous_exp.comp (continuous_const.mul hf.continuous)
  have hGi : Integrable (fun x => (τ * |L x| + τ * q x) * e x) ν :=
    hi (((continuous_const.mul hL.abs).add (continuous_const.mul hq)).mul he)
  have hEi : Integrable (fun x => Real.exp (α * f x) * e x) ν := hi (heα.mul he)
  have hEbound : (∫ x, Real.exp (α * f x) * e x ∂ν) ≤ Real.exp (11 * n) := by
    have heq (x : M) : Real.exp (α * f x) * e x = Real.exp (3 * α * f x) := by
      dsimp only [e]
      rw [← Real.exp_add]
      congr 1
      ring
    simp_rw [heq]
    exact hmass h3half
  have hsplit : (∫ x, (τ * |R x| + τ * |L x| + τ * q x + Real.exp (α * f x) + 1) *
      e x ∂ν) = (∫ x, τ * |R x| * e x ∂ν) +
        (∫ x, (τ * |L x| + τ * q x) * e x ∂ν) +
        (∫ x, Real.exp (α * f x) * e x ∂ν) + Z := by
    have heq (x : M) : (τ * |R x| + τ * |L x| + τ * q x + Real.exp (α * f x) + 1) * e x =
        τ * |R x| * e x + (τ * |L x| + τ * q x) * e x + Real.exp (α * f x) * e x + e x := by
      ring
    simp_rw [heq]
    erw [integral_add ((hRi.add hGi).add hEi) (hi he),
      integral_add (hRi.add hGi) hEi, integral_add hRi hGi]
  change (∫ x, (τ * |R x| + τ * |L x| + τ * q x + Real.exp (α * f x) + 1) * e x ∂ν) ≤ _
  rw [hsplit]
  change _ ≤ 5 * C + (28 * n + 8 * B + 2) * Real.exp (11 * n)
  linarith only [hRbound, hG, hEbound, hZ]

end RicciFlow.Bamler.Structure

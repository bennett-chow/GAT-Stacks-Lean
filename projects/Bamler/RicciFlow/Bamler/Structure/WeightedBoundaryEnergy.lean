/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.WeightedInnerSlab
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.WeightedBoundaryEnergy

/-!
# Uniform boundary energy control on the actual cutoff slab

This is the actual-kernel input for absorbing the time-cutoff error in
Bamler III `eq_nab2f_Ric_ealphf`. All constants are chosen before geometry.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

/-- The dimension/entropy constant in the boundary energy estimate. -/
def weightedEnergyBoundaryConstant (n : ℕ) (Y : ℝ) : ℝ :=
  (5 * (weightedPotentialLowerConstant n Y) ^ 2 + 25 * (n : ℝ) ^ 2 + 2) *
    Real.exp (11 * n)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A freely chosen positive coefficient controls the sum of the separate
absolute weighted bracket and scalar energies, uniformly on the inner slab. -/
theorem integral_abs_weighted_bracket_scalar_le_on_inner_slab
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b t T r α β Y : ℝ} (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (ha : a ≤ T - 2 * r ^ 2) (hr : 0 < r) (hTb : T ≤ b)
    (ht : t ∈ Ico (T - (19 / 10) * r ^ 2) T) (p : M)
    (hα : α ∈ Icc (0 : ℝ) (1 / 4)) (hβ : 0 < β)
    (hN : -Y ≤ pointedNashEntropy S.base.metric K (T - 2 * r ^ 2) T p) :
    let f := kernelPotential S.base.metric K t T p
    let w := perelmanDifferentialBracket (S.base.metric t) (T - t) f
    (∫ x, (|w x| + |(T - t) * metricScalarAt (S.base.metric t) x|) * Real.exp (α * f x)
      ∂conjugateKernelMeasure S.base.metric K T p t) ≤
      (200 * ((Module.finrank ℝ E : ℝ) + 2) * β * (T - t) ^ 2) *
        (∫ x, Real.exp (α * f x) *
          (normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) f x) +
            normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x))
          ∂conjugateKernelMeasure S.base.metric K T p t) +
      weightedEnergyBoundaryConstant (Module.finrank ℝ E) Y * (β + 1 / β) := by
  let n : ℝ := Module.finrank ℝ E
  let B := weightedPotentialLowerConstant (Module.finrank ℝ E) Y
  let f := kernelPotential S.base.metric K t T p
  let w := perelmanDifferentialBracket (S.base.metric t) (T - t) f
  let ν := conjugateKernelMeasure S.base.metric K T p t
  let F := ∫ x, (|w x| + |(T - t) * metricScalarAt (S.base.metric t) x|) *
    Real.exp (α * f x) ∂ν
  let G := ∫ x, Real.exp (α * f x) *
    (normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) f x) +
      normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x)) ∂ν
  let Z := ∫ x, Real.exp (α * f x) ∂ν
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hat : a < t := by linarith only [ha, ht.1, hr2]
  have hB : 0 ≤ B := le_max_left _ _
  have hu : ContMDiff I 𝓘(ℝ) ∞ (fun x => K p T x t) :=
    (hK.smooth.contMDiff_spatial hat.le ht.2 hTb).comp (contMDiff_const.prodMk contMDiff_id)
  have hf := perelmanPotential_eq_kernelPotential hK hat.le ht.2 hTb p
  have hv (x : M) :=
    kernel_perelmanDifferentialBracket_nonpos S hS hflow hg hK hat.le ht.2 hTb p x
  have hpot := kernelPotential_ge_on_inner_slab S hS hflow hcarrier hg hK ha hr hTb ht p hN
  have he := integral_density_exp_abs_bracket_scalar_le (S.base.metric t) (sub_pos.mpr ht.2)
    hu (hK.positive t T hat.le ht.2 hTb p) hα.2 hB hβ
    (fun x => by rw [hf]; exact hpot x) (fun x => by rw [hf]; exact hv x)
  dsimp only at he
  rw [hf] at he
  have hraw : F ≤ (β * (5 * B ^ 2 + 25 * n ^ 2) + 2 / β) * Z +
      (200 * (n + 2) * β * (T - t) ^ 2) * G := by
    dsimp only [F, G, Z, ν, f, w, n]
    rw [conjugateKernelMeasure_of_lt S.base.metric K ht.2]
    simp_rw [integral_withDensity_eq_integral_toReal_smul
      hu.continuous.measurable.ennreal_ofReal (by simp)]
    simpa only [sliceVolume, ENNReal.toReal_ofReal (hK.positive t T hat.le ht.2 hTb p _).le,
      smul_eq_mul, mul_assoc, mul_comm, mul_left_comm] using he
  have hmass := integral_exp_kernelPotential_le_on_inner_slab S hS hflow hcarrier hg hK
    ha hr hTb ht p ⟨hα.1, hα.2.trans (by norm_num)⟩
  have hone : α ≤ 1 := hα.2.trans (by norm_num)
  have hM : Z ≤ Real.exp (11 * n) := hmass.trans (Real.exp_le_exp.mpr
    (by nlinarith only [mul_le_mul_of_nonneg_left hone (show 0 ≤ 11 * n by positivity)]))
  have hc : β * (5 * B ^ 2 + 25 * n ^ 2) + 2 / β ≤
      (5 * B ^ 2 + 25 * n ^ 2 + 2) * (β + 1 / β) := by
    have hs := mul_nonneg (show 0 ≤ 5 * B ^ 2 + 25 * n ^ 2 by positivity)
      (one_div_nonneg.mpr hβ.le)
    rw [show 2 / β = 2 * (1 / β) by ring]
    nlinarith only [hs, hβ]
  have hconst : (β * (5 * B ^ 2 + 25 * n ^ 2) + 2 / β) * Z ≤
      weightedEnergyBoundaryConstant (Module.finrank ℝ E) Y * (β + 1 / β) := by
    calc
      _ ≤ (β * (5 * B ^ 2 + 25 * n ^ 2) + 2 / β) * Real.exp (11 * n) :=
        mul_le_mul_of_nonneg_left hM (by positivity)
      _ ≤ ((5 * B ^ 2 + 25 * n ^ 2 + 2) * (β + 1 / β)) * Real.exp (11 * n) :=
        mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le
      _ = _ := by dsimp only [weightedEnergyBoundaryConstant, B, n]; ring
  change F ≤ (200 * (n + 2) * β * (T - t) ^ 2) * G +
    weightedEnergyBoundaryConstant (Module.finrank ℝ E) Y * (β + 1 / β)
  linarith only [hraw, hconst]

/-- The combined actual weighted energy is controlled uniformly on the
inner slab, as a consequence of the separate absolute-energy bound. -/
theorem abs_weighted_energy_le_on_inner_slab
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b t T r α β Y : ℝ} (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (ha : a ≤ T - 2 * r ^ 2) (hr : 0 < r) (hTb : T ≤ b)
    (ht : t ∈ Ico (T - (19 / 10) * r ^ 2) T) (p : M)
    (hα : α ∈ Icc (0 : ℝ) (1 / 4)) (hβ : 0 < β)
    (hN : -Y ≤ pointedNashEntropy S.base.metric K (T - 2 * r ^ 2) T p) :
    let f := kernelPotential S.base.metric K t T p
    let w := perelmanDifferentialBracket (S.base.metric t) (T - t) f
    |∫ x, (w x + (T - t) * metricScalarAt (S.base.metric t) x) * Real.exp (α * f x)
      ∂conjugateKernelMeasure S.base.metric K T p t| ≤
      (200 * ((Module.finrank ℝ E : ℝ) + 2) * β * (T - t) ^ 2) *
        (∫ x, Real.exp (α * f x) *
          (normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) f x) +
            normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x))
          ∂conjugateKernelMeasure S.base.metric K T p t) +
      weightedEnergyBoundaryConstant (Module.finrank ℝ E) Y * (β + 1 / β) := by
  let f := kernelPotential S.base.metric K t T p
  let w := perelmanDifferentialBracket (S.base.metric t) (T - t) f
  let R := metricScalarAt (S.base.metric t)
  let e := fun x => Real.exp (α * f x)
  let ν := conjugateKernelMeasure S.base.metric K T p t
  have hat : a < t := by have hr2 := sq_pos_of_pos hr; linarith only [ha, ht.1, hr2]
  let : IsProbabilityMeasure ν := hK.isProbabilityMeasure_conjugate hat.le ht.2.le hTb p
  have hf := kernelPotential_contMDiff hK hat.le ht.2 hTb p
  have hw : Continuous w :=
    (perelmanDifferentialBracket_contMDiff (S.base.metric t) (T - t) hf).continuous
  have hR : Continuous R := (metricScalar_smooth (S.base.metric t)).continuous
  have he : Continuous e := Real.continuous_exp.comp (continuous_const.mul hf.continuous)
  have hi {v : M → ℝ} (hc : Continuous v) : Integrable v ν :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have habs : |∫ x, (w x + (T - t) * R x) * e x ∂ν| ≤
      ∫ x, |(w x + (T - t) * R x) * e x| ∂ν := abs_integral_le_integral_abs
  have hmono : (∫ x, |(w x + (T - t) * R x) * e x| ∂ν) ≤
      ∫ x, (|w x| + |(T - t) * R x|) * e x ∂ν := by
    apply integral_mono (hi (((hw.add (continuous_const.mul hR)).mul he).abs))
      (hi ((hw.abs.add (continuous_const.mul hR).abs).mul he))
    intro x
    change |(w x + (T - t) * R x) * e x| ≤ (|w x| + |(T - t) * R x|) * e x
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (Real.exp_pos _).le
  exact (habs.trans hmono).trans
    (integral_abs_weighted_bracket_scalar_le_on_inner_slab
      S hS hflow hcarrier hg hK ha hr hTb ht p hα hβ hN)

end RicciFlow.Bamler.Structure

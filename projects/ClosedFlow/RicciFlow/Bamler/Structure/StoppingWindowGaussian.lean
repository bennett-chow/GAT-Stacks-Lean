/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.StoppingWindowKernelPower
import RicciFlow.Bamler.Kernel.NashGaussian

/-! # Actual stopping-window Gaussian localization, unverified continuation

The original source entropy and potential cutoff supply all entropy inputs.
The actual mass-free stopping-window comparison is interpolated with the
native centered Gaussian estimate. No macro-micro comparison, Gaussian bound,
intermediate mass or entropy of the tested microscopic pole is a hypothesis.
This is a local charge input, not the projected bad-image estimate itself.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Bamler.Variance RicciFlow.Bamler.HeatKernelBootstrap
open scoped Manifold ContDiff ENNReal NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

/-- Positive Gaussian decay remaining after interpolation. -/
def stoppingWindowGaussianDecayRate (α : ℝ) : ℝ := α / (36 * (1 - α / 2))

private theorem interpolate_two_positive_upper_bounds {x U V θ : ℝ}
    (hx : 0 < x) (hθ : θ ∈ Icc (0 : ℝ) 1) (hU : x ≤ U) (hV : x ≤ V) :
    x ≤ U ^ θ * V ^ (1 - θ) := by
  calc
    x = x ^ θ * x ^ (1 - θ) := by
      rw [← Real.rpow_add hx, show θ + (1 - θ) = 1 by ring, Real.rpow_one]
    _ ≤ _ := mul_le_mul (Real.rpow_le_rpow hx.le hU hθ.1)
      (Real.rpow_le_rpow hx.le hV (sub_nonneg.mpr hθ.2))
      (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg (hx.le.trans hU) _)

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

section GaussianWindow
variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem normalized_four_dimensional_gaussian_window
    (hdim : Module.finrank ℝ E = 4) {J : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) J) (hS : IsSolutionOn S)
    {K : KernelFunction M} {a b s t ρ c₀ Y : ℝ}
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (has : a ≤ s) (hst : s < t) (hTb : t ≤ b)
    (hcpos : 0 < c₀) (hρ : ρ ∈ Ioc (0 : ℝ) (1 / 10))
    (hage : t - s ∈ Icc (c₀ * ρ ^ 2) (2 * ρ ^ 2)) (q : M)
    (hR : ∀ x, -1 / (t - s) ≤ metricScalarAt (S.base.metric s) x)
    (hNq' : -Y ≤ pointedNashEntropy S.base.metric K s t q)
    (w : M) (hw : IsHnCenter S.base.metric K q t s w) (z : M) :
    ρ ^ 4 * K q t z s ≤
      (gaussianKernelBound 4 (-1) 1 * Real.exp Y / c₀ ^ 2) *
        Real.exp (-(riemannianEDistOf (S.base.metric s) w z).toReal ^ 2 / (18 * ρ ^ 2)) := by
  let G := gaussianKernelBound 4 (-1) 1
  let d := t - s
  let r := (riemannianEDistOf (S.base.metric s) w z).toReal
  have hd : 0 < d := sub_pos.mpr hst
  have hρpos : 0 < ρ := hρ.1
  have hh := (kernel_gaussian_bounds S hS hK hg hflow hcarrier has hst hTb
    (by omega : 0 < Module.finrank ℝ E) (-1 / d) hR (by norm_num : (0 : ℝ) < 1) q).1 w hw z
  have hparam : (-1 / d) * (t - s) = -1 := div_mul_cancel₀ _ hd.ne'
  simp only [SolutionOn.family_metric, hdim, Nat.cast_ofNat, hparam,
    show (4 : ℝ) / 2 = 2 by norm_num,
    show (8 + 1 : ℝ) = 9 by norm_num] at hh
  rw [Real.rpow_neg (show 0 ≤ t - s from (sub_pos.mpr hst).le) (2 : ℝ),
    Real.rpow_two] at hh
  have hG : 0 < G := gaussianKernelBound_pos (by norm_num : 0 < 4) (-1) 1
  have hentropy : Real.exp (-pointedNashEntropy S.base.metric K s t q) ≤ Real.exp Y :=
    Real.exp_le_exp.mpr (by linarith only [hNq'])
  have hdsq : c₀ ^ 2 * ρ ^ 4 ≤ d ^ 2 := by
    have hp := mul_nonneg (sub_nonneg.mpr hage.1)
      (add_nonneg hd.le (mul_nonneg hcpos.le (sq_nonneg ρ)))
    nlinarith only [hp]
  have hratio : ρ ^ 4 / d ^ 2 ≤ 1 / c₀ ^ 2 :=
    (div_le_div_iff₀ (sq_pos_of_pos hd) (sq_pos_of_pos hcpos)).mpr
      (by nlinarith only [hdsq])
  have hgauss : Real.exp (-r ^ 2 / (9 * d)) ≤ Real.exp (-r ^ 2 / (18 * ρ ^ 2)) := by
    apply Real.exp_le_exp.mpr
    apply (div_le_div_iff₀ (by positivity : 0 < 9 * d)
      (by positivity : 0 < 18 * ρ ^ 2)).mpr
    exact mul_le_mul_of_nonpos_left (by linarith only [hage.2] : 9 * d ≤ 18 * ρ ^ 2)
      (neg_nonpos.mpr (sq_nonneg r))
  have hmul := mul_le_mul_of_nonneg_left hh (pow_nonneg hρ.1.le 4)
  have hnormalize : ρ ^ 4 * K q t z s ≤
      G * (ρ ^ 4 / d ^ 2) * Real.exp (-pointedNashEntropy S.base.metric K s t q) *
        Real.exp (-r ^ 2 / (9 * d)) := by
    convert hmul using 1; dsimp only [G, d, r]; ring
  have hfirst : ρ ^ 4 * K q t z s ≤
      G * (ρ ^ 4 / d ^ 2) * Real.exp Y * Real.exp (-r ^ 2 / (9 * d)) :=
    hnormalize.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hentropy (by positivity : 0 ≤ G * (ρ ^ 4 / d ^ 2)))
      (Real.exp_nonneg _))
  have hsecond := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio hG.le) (Real.exp_nonneg Y))
    (Real.exp_nonneg (-r ^ 2 / (9 * d)))
  have hthird := mul_le_mul_of_nonneg_left hgauss
    (by positivity : 0 ≤ G * (1 / c₀ ^ 2) * Real.exp Y)
  convert hfirst.trans (hsecond.trans hthird) using 1; dsimp only [G, r]; ring
end GaussianWindow

private theorem actual_cutoff_stopping_gaussian_bound
    (hdim : Module.finrank ℝ E = 4) (A F : ℝ) {c₀ : ℝ} (hc₀ : c₀ ∈ Ioc (0 : ℝ) 1)
    (X : ClosedUnitRicciSource.{u} E) (htime : X.time = 0)
    {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 4))
    (ha : X.kernelStart ≤ splittingStart X.time δ 1)
    (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular)
    (hN : -A ≤ X.entropy) (hstatic : X.almostStatic δ)
    {t ρ s : ℝ} (ht : t ∈ Icc (-2 : ℝ) (-1)) (hρ : ρ ∈ Ioc (0 : ℝ) (1 / 10))
    (hage : t - s ∈ Icc (c₀ * ρ ^ 2) (2 * ρ ^ 2)) (q : X.data.M)
    (hpotential : kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint q ≤ F)
    (w : X.data.M) (hw : IsHnCenter X.data.S.base.metric X.kernel q t s w) (z : X.data.M) :
    ρ ^ 4 * X.kernel q t z s ≤
      (gaussianKernelBound 4 (-1) 1 * Real.exp (potentialSublevelEntropyBudget A F) / c₀ ^ 2) *
        Real.exp (-(riemannianEDistOf (X.data.S.base.metric s) w z).toReal ^ 2 / (18 * ρ ^ 2)) := by
  let S := X.data.S
  let K := X.kernel
  let a := X.kernelStart
  let Y := potentialSublevelEntropyBudget A F
  let d := t - s
  have hcpos : 0 < c₀ := hc₀.1
  have hd : 0 < d := (mul_pos hcpos (sq_pos_of_pos hρ.1)).trans_le hage.1
  have hst : s < t := sub_pos.mp hd
  have hρsq : ρ ^ 2 ≤ 1 / 100 := by
    nlinarith only [hρ.1, hρ.2, mul_nonneg hρ.1.le (sub_nonneg.mpr hρ.2)]
  have hdsmall : d ≤ 1 / 10 := by linarith only [hage.2, hρsq]
  have hinv : 4 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    linarith only [hδ.2]
  have ha4 : a ≤ -4 := by
    have hh := ha
    simp only [splittingStart, htime, one_pow, mul_one, zero_sub] at hh
    dsimp only [a]
    linarith only [hh, hinv]
  have hsband : s ∈ Icc (-3 : ℝ) (-1) := by
    constructor <;> linarith only [ht.1, ht.2, hd, hdsmall]
  have has : a ≤ s := by linarith only [ha4, hsband.1]
  have ht0 : t < 0 := by linarith only [ht.2]
  have hK : IsEvolvingHeatKernel S.base.metric a 0 K := by
    simpa only [S, K, a, htime] using X.isKernel
  have hJ' : Icc a 0 ⊆ X.domain.regular := by simpa only [a, htime] using hJ
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ'
  have hflow : Ioo a 0 ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hJ'
  have hcarrier : Icc a 0 ⊆ X.domain.carrier := hJ'.trans X.domain.regular_subset
  have hscalar (x : X.data.M) : (-1 : ℝ) ≤ metricScalarAt (S.base.metric s) x := by
    have hb : s ∈ Icc (splittingStart X.time δ 1) (splittingEnd X.time δ 1) := by
      simp only [splittingStart, splittingEnd, htime, one_pow, mul_one, zero_sub]
      constructor <;> linarith only [hsband.1, hsband.2, hinv, hδ.2]
    have hh := hstatic.scalar_lower s hb x
    simp only [one_pow, inv_one, mul_one] at hh
    exact (by linarith only [hδ.2] : (-1 : ℝ) ≤ -δ).trans hh
  have hR (x : X.data.M) : -1 / d ≤ metricScalarAt (S.base.metric s) x :=
    ((div_le_iff₀ hd).mpr (by linarith only [hdsmall])).trans (hscalar x)
  have hcut : Real.exp (-F / 4) / 2 ≤ Real.exp
      (-kernelPotential S.base.metric K t 0 X.data.basepoint q / 4) := by
    exact (div_le_self (Real.exp_nonneg _) (by norm_num : (1 : ℝ) ≤ 2)).trans
      (Real.exp_le_exp.mpr (by linarith only [hpotential]))
  have hNq := X.entropy_lower_at_small_slicing_scale hdim A F htime hδ ha hJ hN hstatic
    ht q hcut (by norm_num : (0 : ℝ) < 1) (Real.sqrt_pos.mpr hd)
    (by simpa only [inv_one, one_mul, Real.sq_sqrt hd.le] using hdsmall)
  have hNq' : -Y ≤ pointedNashEntropy S.base.metric K s t q := by
    rw [inv_one, one_mul, Real.sq_sqrt hd.le] at hNq
    have hear : t - d = s := by dsimp only [d]; ring
    rw [hear] at hNq
    exact hNq
  exact normalized_four_dimensional_gaussian_window hdim S X.data.isSolution
    hK hg hflow hcarrier has hst ht0.le hcpos hρ hage q hR hNq' w hw z

/-- Gaussian localization of the original microscopic kernel against the
original macro density to power 1-α, with constants preceding every row. -/
theorem exists_actual_stopping_window_gaussian_localization
    (hdim : Module.finrank ℝ E = 4) (A F : ℝ) {c₀ α : ℝ}
    (hc₀ : c₀ ∈ Ioc (0 : ℝ) 1) (hα : α ∈ Ioc (0 : ℝ) (1 / 2)) :
    0 < stoppingWindowGaussianDecayRate α ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (X : ClosedUnitRicciSource.{u} E), X.time = 0 →
      ∀ {δ : ℝ}, δ ∈ Ioc (0 : ℝ) (1 / 4) →
      X.kernelStart ≤ splittingStart X.time δ 1 →
      Icc X.kernelStart X.time ⊆ X.domain.regular → -A ≤ X.entropy → X.almostStatic δ →
      ∀ {t ρ s : ℝ}, t ∈ Icc (-2 : ℝ) (-1) → ρ ∈ Ioc (0 : ℝ) (1 / 10) →
      t - s ∈ Icc (c₀ * ρ ^ 2) (2 * ρ ^ 2) → ∀ q : X.data.M,
      kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint q ≤ F →
      ∀ w : X.data.M, IsHnCenter X.data.S.base.metric X.kernel q t s w →
      ∀ z : X.data.M, ρ ^ 4 * X.kernel q t z s ≤
        C * X.kernel X.data.basepoint 0 z s ^ (1 - α) *
          Real.exp (-stoppingWindowGaussianDecayRate α *
            (riemannianEDistOf (X.data.S.base.metric s) w z).toReal ^ 2 / ρ ^ 2) := by
  let lam := 1 - α / 2
  let θ := (1 - α) / lam
  have hlam : lam ∈ Ioo (0 : ℝ) 1 := by dsimp only [lam]; constructor <;> linarith only [hα.1, hα.2]
  have hθ0 : 0 < θ := div_pos (by linarith only [hα.2]) hlam.1
  have hθ1 : θ < 1 := (div_lt_one hlam.1).mpr (by dsimp only [lam]; linarith only [hα.1])
  have hθlam : lam * θ = 1 - α := by dsimp only [θ]; field_simp [hlam.1.ne']
  have hrate : (1 - θ) / 18 = stoppingWindowGaussianDecayRate α := by
    dsimp only [stoppingWindowGaussianDecayRate]
    apply (div_eq_div_iff (by norm_num : (18 : ℝ) ≠ 0)
      (mul_ne_zero (by norm_num) hlam.1.ne')).mpr
    change (1 - θ) * (36 * lam) = α * 18
    have hleq : lam = 1 - α / 2 := rfl
    nlinarith only [hθlam, hleq]
  have hratepos : 0 < stoppingWindowGaussianDecayRate α := by
    rw [← hrate]
    exact div_pos (sub_pos.mpr hθ1) (by norm_num)
  obtain ⟨CP, hCP, hpower⟩ := exists_actual_stopping_window_kernel_power_bound hdim A F hc₀ hlam
  let CG := gaussianKernelBound 4 (-1) 1 * Real.exp (potentialSublevelEntropyBudget A F) / c₀ ^ 2
  have hCG : 0 < CG := div_pos (mul_pos
    (gaussianKernelBound_pos (by norm_num : 0 < 4) (-1) 1) (Real.exp_pos _))
    (sq_pos_of_pos hc₀.1)
  let C := CP ^ θ * CG ^ (1 - θ)
  refine ⟨hratepos, C, mul_pos (Real.rpow_pos_of_pos hCP _) (Real.rpow_pos_of_pos hCG _), ?_⟩
  intro X htime δ hδ ha hJ hN hstatic t ρ s ht hρ hage q hpotential w hw z
  have hp := hpower X htime hδ ha hJ hN hstatic ht hρ hage q hpotential z
  have hg := actual_cutoff_stopping_gaussian_bound hdim A F hc₀ X htime hδ ha hJ hN hstatic
    ht hρ hage q hpotential w hw z
  have hinv : 4 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    linarith only [hδ.2]
  have ha4 : X.kernelStart ≤ -4 := by
    have hh := ha
    simp only [splittingStart, htime, one_pow, mul_one, zero_sub] at hh
    linarith only [hh, hinv]
  have hρsq : ρ ^ 2 ≤ 1 / 100 := by
    nlinarith only [hρ.1, hρ.2, mul_nonneg hρ.1.le (sub_nonneg.mpr hρ.2)]
  have hsbound : -3 ≤ s := by linarith only [ht.1, hage.2, hρsq]
  have has : X.kernelStart ≤ s := by linarith only [ha4, hsbound]
  have hst : s < t := by nlinarith only [hage.1, mul_pos hc₀.1 (sq_pos_of_pos hρ.1)]
  have htT : t ≤ X.time := by rw [htime]; linarith only [ht.2]
  have hx : 0 < ρ ^ 4 * X.kernel q t z s := mul_pos (pow_pos hρ.1 _)
    (X.isKernel.positive s t has hst htT q z)
  have hk0 : 0 < X.kernel X.data.basepoint 0 z s := by
    have hh := X.isKernel.positive s X.time has (hst.trans_le htT) le_rfl X.data.basepoint z
    simpa only [htime] using hh
  have hi := interpolate_two_positive_upper_bounds hx ⟨hθ0.le, hθ1.le⟩ hp hg
  rw [Real.mul_rpow hCP.le (Real.rpow_nonneg hk0.le _),
    ← Real.rpow_mul hk0.le, hθlam,
    Real.mul_rpow hCG.le (Real.exp_nonneg _), ← Real.exp_mul] at hi
  have hexponent : (-(riemannianEDistOf (X.data.S.base.metric s) w z).toReal ^ 2 /
      (18 * ρ ^ 2)) * (1 - θ) = -stoppingWindowGaussianDecayRate α *
        (riemannianEDistOf (X.data.S.base.metric s) w z).toReal ^ 2 / ρ ^ 2 := by
    rw [← hrate]
    ring
  rw [hexponent] at hi
  convert hi using 1; dsimp only [C]; ring
end RicciFlow.Bamler.Structure

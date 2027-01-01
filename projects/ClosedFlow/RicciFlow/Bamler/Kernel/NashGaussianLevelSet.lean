/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.NashUniform
import RicciFlow.Bamler.Entropy.NashCenter
import RicciFlow.Bamler.Entropy.NashTail
import RicciFlow.Bamler.Variance.GaussianTail
import RicciFlow.MeasureTheory.Integral.Threshold

/-!
# Kernel level-set mass and an actual Gaussian tail

The same-kernel composition is localized at a nonnegative threshold and an
intermediate center ball. The near-set probability enters linearly. Only
the far term uses the restricted Nash moment and Gaussian concentration.
Entropy and the scalar lower bound keep the original reference time.

This supplies the level-set estimate in the proof of Bamler I's
`Lem_Gaussian_estimate`, arXiv:2008.07093v3, near `eq_ai_ai_2_Gaussian`.
It is not the universal pointwise Gaussian bound or its bootstrap closure.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Variance
open RicciFlow.Bamler.HeatKernelBootstrap
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- An actual kernel value is controlled by a threshold, the linear
probability of its earlier superlevel set inside a center ball, and an
explicit Gaussian far term. The radius may be any real number. -/
theorem kernel_le_level_mass_add_gaussian_tail
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s r t : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (has : a ≤ s) (hsr : s < r) (hrt : r < t) (htb : t ≤ b)
    (hn : 0 < Module.finrank ℝ E) (Rmin : ℝ)
    (hR : ∀ y, Rmin ≤ metricScalarAt (S.family.metric s) y)
    (w : M) {x z : M} (hz : IsHnCenter S.family.metric K x t r z)
    (ρ : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    let B := kernelBound (Module.finrank ℝ E) (max 0 (-Rmin * (r - s))) /
      (r - s) ^ ((Module.finrank ℝ E : ℝ) / 2)
    let A := (Module.finrank ℝ E : ℝ) / (2 * (r - s)) - Rmin
    let h := Real.sqrt (Hn (Module.finrank ℝ E) * (t - r))
    let W := Real.exp (-pointedNashEntropy S.family.metric K s t x)
    let ν := conjugateKernelMeasure S.family.metric K t x r
    K x t w s ≤ q + B * W * Real.exp (Real.sqrt A * (h + ρ)) *
        ν.real ({y | q ≤ K y r w s} ∩ riemannianBallOf (S.family.metric r) z ρ) +
      B * W * Real.exp (2 * (t - r) * A - (max (ρ - h) 0) ^ 2 / (8 * (t - r))) := by
  let B := kernelBound (Module.finrank ℝ E) (max 0 (-Rmin * (r - s))) /
    (r - s) ^ ((Module.finrank ℝ E : ℝ) / 2)
  let A := (Module.finrank ℝ E : ℝ) / (2 * (r - s)) - Rmin
  let h := Real.sqrt (Hn (Module.finrank ℝ E) * (t - r))
  let W := Real.exp (-pointedNashEntropy S.family.metric K s t x)
  let ν := conjugateKernelMeasure S.family.metric K t x r
  let f := fun y => K y r w s
  let Ω := riemannianBallOf (S.family.metric r) z ρ
  let V := {y | q ≤ f y}
  let C := B * W * Real.exp (Real.sqrt A * (h + ρ))
  let := hK.isProbabilityMeasure_conjugate (has.trans hsr.le) hrt.le htb x
  have hB : 0 ≤ B := (div_pos
    (kernelBound_pos hn (le_max_left _ _))
    (Real.rpow_pos_of_pos (sub_pos.mpr hsr) _)).le
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg hB (Real.exp_pos _).le)
    (Real.exp_pos _).le
  have hf : Continuous f :=
    (hK.smooth.contMDiff_spatial has hsr (hrt.le.trans htb)).continuous.comp
      (continuous_id.prodMk continuous_const)
  have hi : Integrable f ν :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf0 (y : M) : 0 ≤ f y := (hK.positive s r has hsr (hrt.le.trans htb) y w).le
  have hΩ : MeasurableSet Ω :=
    (isOpen_lt (DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist
      (S.family.metric r) z) continuous_const).measurableSet
  have hV : MeasurableSet V := measurableSet_le measurable_const hf.measurable
  have hnearSet : MeasurableSet (V ∩ Ω) := hV.inter hΩ
  have hN := pointedNashEntropy_contMDiff hK has hsr (hrt.le.trans htb)
  have hiN : Integrable
      (fun y => Real.exp (-pointedNashEntropy S.family.metric K s r y)) ν :=
    (Real.continuous_exp.comp hN.continuous.neg).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hbound (y : M) : f y ≤ B *
      Real.exp (-pointedNashEntropy S.family.metric K s r y) :=
    kernel_le_entropy_normalized S hS hK hg hflow hcarrier
      has hsr (hrt.le.trans htb) hn Rmin hR y w
  have hnear (y : M) (hy : y ∈ Ω) : f y ≤ C := by
    have he := exp_neg_pointedNashEntropy_le_on_center_ball S hS hK hg hflow hcarrier
      has hsr hrt.le htb hn Rmin hR hz hy
    calc
      f y ≤ B * Real.exp (-pointedNashEntropy S.family.metric K s r y) := hbound y
      _ ≤ B * (Real.exp (Real.sqrt A * (h + ρ)) * W) :=
        mul_le_mul_of_nonneg_left he hB
      _ = C := by dsimp only [C]; ring
  have hSR (u : ℝ) (hu : u ∈ Ioo r t) (y : M) (v : TangentSpace I y) :
      -2 * ricciTensor (S.family.metric u) y v v ≤
        deriv (fun d => (S.family.metric d).inner y v v) u := by
    have hd := metricDerivAt S hS
      ⟨u, hflow ⟨(has.trans hsr.le).trans_lt hu.1, hu.2.trans_le htb⟩⟩ y v v
    change HasDerivAt _ (-2 * metricRicciAt (S.family.metric u) y (vec2 v v)) u at hd
    simpa only [metricRicciAt_apply_eq_ricciTensor] using hd.deriv.ge
  have hprob := hz.gaussian_tail hK hg (has.trans hsr.le) hrt htb hSR ρ
  have hsqrt : Real.sqrt (ν.real Ωᶜ) ≤
      Real.exp (-(max (ρ - h) 0) ^ 2 / (8 * (t - r))) := by
    have hh := Real.sqrt_le_sqrt hprob
    rw [← Real.exp_half] at hh
    change Real.sqrt (ν.real Ωᶜ) ≤
      Real.exp ((-(max (ρ - h) 0) ^ 2 / (4 * (t - r))) / 2) at hh
    have he : (-(max (ρ - h) 0) ^ 2 / (4 * (t - r))) / 2 =
        -(max (ρ - h) 0) ^ 2 / (8 * (t - r)) := by
      rw [div_div]
      congr 1
      ring
    simpa only [he] using hh
  have htail := setIntegral_exp_neg_pointedNashEntropy_le S hS hK hg hflow hcarrier
    has hsr hrt.le htb hn Rmin hR x Ωᶜ
  have hfar : (∫ y in Ωᶜ, f y ∂ν) ≤
      B * W * Real.exp (2 * (t - r) * A - (max (ρ - h) 0) ^ 2 / (8 * (t - r))) := by
    calc
      (∫ y in Ωᶜ, f y ∂ν) ≤
          ∫ y in Ωᶜ, B * Real.exp (-pointedNashEntropy S.family.metric K s r y) ∂ν :=
        integral_mono hi.integrableOn (hiN.const_mul B).integrableOn hbound
      _ = B * ∫ y in Ωᶜ,
          Real.exp (-pointedNashEntropy S.family.metric K s r y) ∂ν := by
        rw [integral_const_mul]
      _ ≤ B * (Real.sqrt (ν.real Ωᶜ) *
          Real.exp (-pointedNashEntropy S.family.metric K s t x + 2 * (t - r) * A)) :=
        mul_le_mul_of_nonneg_left htail hB
      _ ≤ B * (Real.exp (-(max (ρ - h) 0) ^ 2 / (8 * (t - r))) *
          Real.exp (-pointedNashEntropy S.family.metric K s t x + 2 * (t - r) * A)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hsqrt (Real.exp_pos _).le) hB
      _ = B * Real.exp (-pointedNashEntropy S.family.metric K s t x +
          2 * (t - r) * A - (max (ρ - h) 0) ^ 2 / (8 * (t - r))) := by
        rw [← Real.exp_add]
        congr 2
        ring
      _ = _ := by
        dsimp only [W]
        rw [show -pointedNashEntropy S.family.metric K s t x +
            2 * (t - r) * A - (max (ρ - h) 0) ^ 2 / (8 * (t - r)) =
            -pointedNashEntropy S.family.metric K s t x +
              (2 * (t - r) * A - (max (ρ - h) 0) ^ 2 / (8 * (t - r))) by ring,
          Real.exp_add]
        ring
  have hiNear : Integrable ((V ∩ Ω).indicator (fun _ : M => C)) ν :=
    (integrable_const C).indicator hnearSet
  have hiFar : Integrable (Ωᶜ.indicator f) ν := hi.indicator hΩ.compl
  have hhinge : (∫ y, max (f y - q) 0 ∂ν) ≤
      C * ν.real (V ∩ Ω) + ∫ y in Ωᶜ, f y ∂ν := by
    calc
      _ ≤ ∫ y, (V ∩ Ω).indicator (fun _ : M => C) y + Ωᶜ.indicator f y ∂ν := by
        apply integral_mono (integrable_hinge hi q) (hiNear.add hiFar)
        intro y
        change max (f y - q) 0 ≤
          (V ∩ Ω).indicator (fun _ : M => C) y + Ωᶜ.indicator f y
        by_cases hyΩ : y ∈ Ω
        · have hyfar : y ∉ Ωᶜ := fun hy => hy hyΩ
          by_cases hyV : y ∈ V
          · rw [Set.indicator_of_mem (show y ∈ V ∩ Ω from ⟨hyV, hyΩ⟩),
              Set.indicator_of_notMem hyfar, add_zero]
            exact max_le ((sub_le_self _ hq).trans (hnear y hyΩ)) hC
          · have hynear : y ∉ V ∩ Ω := fun hy => hyV hy.1
            have hyq : f y ≤ q := (lt_of_not_ge hyV).le
            rw [Set.indicator_of_notMem hynear, Set.indicator_of_notMem hyfar, zero_add,
              max_eq_right (sub_nonpos.mpr hyq)]
        · have hynear : y ∉ V ∩ Ω := fun hy => hyΩ hy.2
          rw [Set.indicator_of_notMem hynear, Set.indicator_of_mem hyΩ, zero_add]
          exact max_le (sub_le_self _ hq) (hf0 y)
      _ = C * ν.real (V ∩ Ω) + ∫ y in Ωᶜ, f y ∂ν := by
        rw [integral_add hiNear hiFar, integral_indicator_const _ hnearSet,
          integral_indicator hΩ.compl]
        simp only [smul_eq_mul, mul_comm]
  have hthreshold : (∫ y, f y ∂ν) ≤ q + ∫ y, max (f y - q) 0 ∂ν := by
    simpa only [setIntegral_univ, probReal_univ, mul_one] using
      setIntegral_le_threshold_add_hinge hi univ q
  have hcomposition : K x t w s = ∫ y, f y ∂ν :=
    (hK.classicalCore.evolution_fixed_pole has hsr hrt.le htb w x).symm.trans
      (hK.kernelEvolution_eq_integral (has.trans hsr.le) hrt.le htb x f)
  calc
    K x t w s = ∫ y, f y ∂ν := hcomposition
    _ ≤ q + ∫ y, max (f y - q) 0 ∂ν := hthreshold
    _ ≤ q + (C * ν.real (V ∩ Ω) + ∫ y in Ωᶜ, f y ∂ν) :=
      add_le_add le_rfl hhinge
    _ ≤ q + (C * ν.real (V ∩ Ω) +
        B * W * Real.exp (2 * (t - r) * A - (max (ρ - h) 0) ^ 2 / (8 * (t - r)))) :=
      add_le_add le_rfl (add_le_add le_rfl hfar)
    _ = _ := by dsimp only [C, V, Ω, f]; ring

end RicciFlow.Bamler.Entropy

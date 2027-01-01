/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.CompactSpatialDerivatives
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.Order.ProjIcc

/-!
# Gaussian averaging of actual finite spatial jets

The compact continuous-map limit is applied to actual spatial derivatives on an
open domain. The input has only finite spatial regularity; no output jets or
operator-norm convergence are hypotheses. The diagonal average is
the input value at the origin of the integration variable.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis
variable {V F P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [TopologicalSpace P] [CompactSpace P]

/-- The unchanged compact gap domain, including its zero face. -/
private abbrev Gap (h0 : ℝ) := Icc (0 : ℝ) h0

/-- Standard Euclidean Gaussian weight after rescaling. -/
private def gaussian (v : V) : ℝ := Real.exp (-‖v‖ ^ 2 / 4)

private theorem gaussian_mass : Integrable (gaussian : V → ℝ) ∧
    (∫ z : V, gaussian z) = (4 * Real.pi) ^ ((Module.finrank ℝ V : ℝ) / 2) := by
  constructor
  · have hi := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (V := V) (b := (1/4 : ℂ)) (by norm_num) 0 0
    convert hi.re using 1
    ext z
    simp [gaussian, Complex.exp_re, pow_two, Complex.mul_re, Complex.mul_im,
      div_eq_mul_inv, mul_comm]
  · convert GaussianFourier.integral_rexp_neg_mul_sq_norm
      (V := V) (b := (1/4 : ℝ)) (by norm_num) using 1
    · congr 1
      ext z
      unfold gaussian
      congr 1
      ring
    · congr 1
      ring

/-- Compact-support concentration for an actual jointly continuous input family.
The parameter h remains in its original compact interval, including the zero face. -/
private theorem continuous_compact_gaussian_limit {h0 : ℝ} (hh0 : 0 ≤ h0)
    (B : Gap h0 → P → V → F)
    (hB : Continuous (fun z : (Gap h0 × P) × V => B z.1.1 z.1.2 z.2))
    {L : Set V} (hL : IsCompact L)
    (hsupport : ∀ h p v, v ∉ L → B h p v = 0) :
    ∃ A : Gap h0 → V → C(P, F),
      (∀ h v p, A h v p = B h p v) ∧
      Continuous (fun z : Gap h0 × V => A z.1 z.2) ∧
      (∀ h, Integrable (fun z : V => gaussian z • A h (Real.sqrt h.1 • z))) ∧
      Tendsto (fun h : Gap h0 => ∫ z : V, gaussian z • A h (Real.sqrt h.1 • z))
        (𝓝 (⟨0, ⟨le_rfl, hh0⟩⟩ : Gap h0))
        (𝓝 ((4 * Real.pi) ^ ((Module.finrank ℝ V : ℝ) / 2) •
          A ⟨0, ⟨le_rfl, hh0⟩⟩ 0)) := by
  let A : Gap h0 → V → C(P, F) := fun h v =>
    ⟨fun p => B h p v, hB.comp ((continuous_const.prodMk continuous_id).prodMk continuous_const)⟩
  have hA : Continuous (fun z : Gap h0 × V => A z.1 z.2) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact hB.comp ((continuous_fst.fst.prodMk continuous_snd).prodMk continuous_fst.snd)
  obtain ⟨M, hM⟩ := (isCompact_univ.prod hL).exists_bound_of_continuousOn hB.continuousOn
  let C := max 0 M
  have hC : 0 ≤ C := le_max_left _ _
  have hbound (h : Gap h0) (v : V) : ‖A h v‖ ≤ C := by
    apply (ContinuousMap.norm_le _ hC).mpr
    intro p
    by_cases hv : v ∈ L
    · exact (hM ((h,p),v) ⟨mem_univ _,hv⟩).trans (le_max_right _ _)
    · change ‖B h p v‖ ≤ C
      rw [hsupport h p v hv, norm_zero]
      exact hC
  let G : Gap h0 → V → C(P, F) := fun h z => gaussian z • A h (Real.sqrt h.1 • z)
  have hGc : Continuous (fun z : Gap h0 × V => G z.1 z.2) := by
    exact (show Continuous (fun z : Gap h0 × V => gaussian z.2) by unfold gaussian; fun_prop).smul
      (hA.comp (continuous_fst.prodMk
        ((Real.continuous_sqrt.comp
          (continuous_subtype_val.comp continuous_fst)).smul continuous_snd)))
  have hGb (h : Gap h0) (z : V) : ‖G h z‖ ≤ gaussian z * C := by
    change ‖gaussian z • A h (Real.sqrt h.1 • z)‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (show 0 < gaussian z from Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hbound h _) (Real.exp_pos _).le
  have hGi (h : Gap h0) : Integrable (G h) :=
    (gaussian_mass (V := V)).1.mul_const C |>.mono'
      ((hGc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (ae_of_all _ (hGb h))
  have ht : Tendsto (fun h : Gap h0 => ∫ z, G h z)
      (𝓝 (⟨0, ⟨le_rfl, hh0⟩⟩ : Gap h0))
      (𝓝 (∫ z, G ⟨0, ⟨le_rfl, hh0⟩⟩ z)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun z : V => gaussian z * C)
    · exact Eventually.of_forall (fun h => (hGi h).aestronglyMeasurable)
    · exact Eventually.of_forall (fun h => ae_of_all _ (hGb h))
    · exact (gaussian_mass (V := V)).1.mul_const C
    · exact ae_of_all _ (fun z =>
        (hGc.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto)
  have hz : (∫ z, G ⟨0, ⟨le_rfl, hh0⟩⟩ z) =
      (4 * Real.pi) ^ ((Module.finrank ℝ V : ℝ) / 2) • A ⟨0, ⟨le_rfl, hh0⟩⟩ 0 := by
    simp only [G, Real.sqrt_zero, zero_smul]
    rw [integral_smul_const, (gaussian_mass (V := V)).2]
  exact ⟨A, fun _ _ _ => rfl, hA, hGi, hz ▸ ht⟩


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] in
/-- The support conclusion concerns actual derivatives on the open spatial domain. -/
private theorem actual_jet_zero_off_support {U : Set E} (hU : IsOpen U)
    (f : E → V → ℝ) {L : Set V}
    (hs : ∀ x ∈ U, ∀ v, v ∉ L → f x v = 0)
    (q : ℕ) {x : E} (hx : x ∈ U) {v : V} (hv : v ∉ L) :
    iteratedFDeriv ℝ q (fun y => f y v) x = 0 := by
  have he : (fun y => f y v) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hs y hy v hv
  rw [(he.iteratedFDeriv ℝ q).eq_of_nhds]
  simp only [iteratedFDeriv_fun_zero, Pi.zero_apply]

/-- Genuine compact spatial differentiation with no derivative in the integration
variable and no extra derivative of the spatial input. -/
private theorem actual_gaussian_spatial_jets {U : Set E} (hU : IsOpen U)
    {L : Set V} (hL : IsCompact L) (f : E → V → ℝ) {m : ℕ}
    (hf : ∀ v, ContDiffOn ℝ m (fun x => f x v) U)
    (hjets : ∀ q ≤ m, ContinuousOn
      (fun z : E × V => iteratedFDeriv ℝ q (fun x => f x z.2) z.1) (U ×ˢ univ))
    (hs : ∀ x ∈ U, ∀ v, v ∉ L → f x v = 0) (h : ℝ) :
    ContDiffOn ℝ m (fun x => ∫ v, Real.exp (-‖v‖^2/(4*h)) * f x v) U ∧
    ∀ q ≤ m, ∀ x ∈ U,
      Integrable (fun v => Real.exp (-‖v‖^2/(4*h)) •
        iteratedFDeriv ℝ q (fun y => f y v) x) ∧
      iteratedFDeriv ℝ q (fun y => ∫ v, Real.exp (-‖v‖^2/(4*h)) * f y v) x =
        ∫ v, Real.exp (-‖v‖^2/(4*h)) • iteratedFDeriv ℝ q (fun y => f y v) x := by
  let : CompactSpace L := isCompact_iff_compactSpace.mp hL
  let : MeasureSpace L := Measure.Subtype.measureSpace
  let : IsFiniteMeasure (volume : Measure L) := ⟨by
    rw [Measure.Subtype.volume_univ hL.measurableSet.nullMeasurableSet]
    exact hL.measure_lt_top⟩
  let w (v : V) := Real.exp (-‖v‖^2/(4*h))
  have hw : Continuous w := by fun_prop
  have hder (q : ℕ) (hq : q ≤ m) (x : E) (hx : x ∈ U) (v : V) :
      iteratedFDeriv ℝ q (fun y => w v * f y v) x =
        w v • iteratedFDeriv ℝ q (fun y => f y v) x := by
    have hc := ((hf v).contDiffAt (hU.mem_nhds hx)).of_le
      (show (q : WithTop ℕ∞) ≤ m by exact_mod_cast hq)
    simpa only [smul_eq_mul] using iteratedFDeriv_const_smul_apply' hc (a := w v)
  have hfj (q : ℕ) (hq : q ≤ m) : ContinuousOn
      (fun z : E × L => iteratedFDeriv ℝ q (fun x => w z.2 * f x z.2) z.1)
      (U ×ˢ univ) := by
    have hc := ((hw.comp (continuous_subtype_val.comp continuous_snd)).continuousOn.smul
      ((hjets q hq).comp
        (continuousOn_fst.prodMk (continuous_subtype_val.comp continuous_snd).continuousOn)
        (fun z (hz : z ∈ U ×ˢ (univ : Set L)) => ⟨hz.1, mem_univ _⟩)))
    exact hc.congr (fun z hz => hder q hq z.1 hz.1 z.2)
  have heq : (fun x => ∫ v : L, w v * f x v) =ᶠ[𝓝ˢ U]
      (fun x => ∫ v : V, w v * f x v) := by
    apply Filter.eventually_of_mem hU.mem_nhdsSet_self
    intro x hx
    change (∫ v : L, w v * f x v) = _
    trans (∫ v in L, w v * f x v)
    · exact integral_subtype_comap hL.measurableSet (fun v => w v * f x v)
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro v hv
    rw [hs x hx v hv, mul_zero]
  have hfc := DifferentialGeometry.Integral.Measure.contDiffOn_integral_of_continuous_iteratedFDeriv
    (μ := (volume : Measure L)) (f := fun x v => w v * f x v)
    hU (fun v => contDiffOn_const.mul (hf v)) hfj
  refine ⟨hfc.congr (fun x hx => (heq.self_of_nhdsSet hx).symm), ?_⟩
  intro q hq x hx
  have hc : Continuous (fun v => w v • iteratedFDeriv ℝ q (fun y => f y v) x) :=
    hw.smul ((hjets q hq).comp_continuous (continuous_const.prodMk continuous_id)
      (fun v => ⟨hx, mem_univ _⟩))
  have hsjet (v : V) (hv : v ∉ L) :
      w v • iteratedFDeriv ℝ q (fun y => f y v) x = 0 := by
    rw [actual_jet_zero_off_support hU f hs q hx hv, smul_zero]
  have hi : Integrable (fun v => w v • iteratedFDeriv ℝ q (fun y => f y v) x) :=
    (hc.continuousOn.integrableOn_compact hL).integrable_of_forall_notMem_eq_zero hsjet
  refine ⟨hi, ?_⟩
  have hp :=
    DifferentialGeometry.Integral.Measure.iteratedFDeriv_integral_of_continuous_iteratedFDeriv
    (μ := (volume : Measure L)) (f := fun x v => w v * f x v)
    hU (fun v => contDiffOn_const.mul (hf v)) hfj hq hx
  have heg := heq.filter_mono (nhds_le_nhdsSet hx)
  rw [← (heg.iteratedFDeriv ℝ q).eq_of_nhds, hp]
  simp_rw [hder q hq x hx]
  exact (integral_subtype_comap hL.measurableSet
    (fun v => w v • iteratedFDeriv ℝ q (fun y => f y v) x)).trans
      (setIntegral_eq_integral_of_forall_compl_eq_zero hsjet)

omit [CompleteSpace F] in
private theorem normalized_gaussian_rescale
    (A : V → F) (hA : Continuous A) (hAc : HasCompactSupport A)
    {h : ℝ} (hh : 0 < h) :
    Integrable (fun v => Real.exp (-‖v‖ ^ 2 / (4 * h)) • A v) ∧
    Integrable (fun z => Real.exp (-‖z‖ ^ 2 / 4) • A (Real.sqrt h • z)) ∧
    (4 * Real.pi * h) ^ (-(Module.finrank ℝ V : ℝ) / 2) •
      (∫ v, Real.exp (-‖v‖ ^ 2 / (4 * h)) • A v) =
    (4 * Real.pi) ^ (-(Module.finrank ℝ V : ℝ) / 2) •
      (∫ z, Real.exp (-‖z‖ ^ 2 / 4) • A (Real.sqrt h • z)) := by
  let G : V → F := fun v => Real.exp (-‖v‖ ^ 2 / (4 * h)) • A v
  have hGc : Continuous G := by
    exact (show Continuous (fun v : V => Real.exp (-‖v‖ ^ 2 / (4 * h))) by
      fun_prop).smul hA
  have hGs : HasCompactSupport G := hAc.smul_left
  have hGi : Integrable G := hGc.integrable_of_hasCompactSupport hGs
  have hr : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  have hphase (z : V) : -‖Real.sqrt h • z‖ ^ 2 / (4 * h) = -‖z‖ ^ 2 / 4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_pow, Real.sq_sqrt hh.le]
    field_simp
  have heq : (fun z => G (Real.sqrt h • z)) =
      fun z => Real.exp (-‖z‖ ^ 2 / 4) • A (Real.sqrt h • z) := by
    funext z
    simp only [G, hphase]
  have hRi : Integrable (fun z => Real.exp (-‖z‖ ^ 2 / 4) • A (Real.sqrt h • z)) := by
    rw [← heq]
    exact hGi.comp_smul hr.ne'
  have hdil := Measure.integral_comp_inv_smul_of_nonneg volume
    (fun z => G (Real.sqrt h • z)) hr.le
  simp only [smul_smul, mul_inv_cancel₀ hr.ne', one_smul] at hdil
  rw [heq] at hdil
  have hpow : (Real.sqrt h) ^ Module.finrank ℝ V =
      h ^ ((Module.finrank ℝ V : ℝ) / 2) := by
    rw [Real.rpow_div_two_eq_sqrt _ hh.le, Real.rpow_natCast]
  have hcoef : (4 * Real.pi * h) ^ (-(Module.finrank ℝ V : ℝ) / 2) *
      (Real.sqrt h) ^ Module.finrank ℝ V =
      (4 * Real.pi) ^ (-(Module.finrank ℝ V : ℝ) / 2) := by
    rw [Real.mul_rpow (by positivity) hh.le, hpow, mul_assoc, ← Real.rpow_add hh]
    simp only [neg_div, neg_add_cancel, Real.rpow_zero, mul_one]
  refine ⟨hGi, hRi, ?_⟩
  change _ • (∫ v, G v) = _
  rw [hdil, smul_smul, hcoef]

/-- Actual finite spatial jets, honest Gaussian integrals, and uniform concentration
on a fixed compact parameter/output core. No extra spatial derivative is assumed. -/
private theorem actual_spatial_gaussian_limit {h0 : ℝ} (hh0 : 0 ≤ h0)
    {U : Set E} (hU : IsOpen U) {K : Set E} [CompactSpace K] (hKU : K ⊆ U)
    (B : Gap h0 → P → E → V → ℝ) {m : ℕ}
    (hB : ∀ h p v, ContDiffOn ℝ m (fun x => B h p x v) U)
    (hjets : ∀ q ≤ m, ContinuousOn
      (fun z : ((Gap h0 × P) × E) × V =>
        iteratedFDeriv ℝ q (fun x => B z.1.1.1 z.1.1.2 x z.2) z.1.2)
      ((univ ×ˢ U) ×ˢ univ))
    {L : Set V} (hL : IsCompact L)
    (hsupport : ∀ h p x, x ∈ U → ∀ v, v ∉ L → B h p x v = 0)
    (q : ℕ) (hq : q ≤ m) :
    (∀ h : Gap h0, ∀ p, ContDiffOn ℝ m
      (fun x => ∫ v, Real.exp (-‖v‖^2/(4*h.1)) * B h p x v) U) ∧
    ∃ A : Gap h0 → V → C(P × K, E [×q]→L[ℝ] ℝ),
      (∀ h v px, A h v px = iteratedFDeriv ℝ q (fun x => B h px.1 x v) px.2) ∧
      Continuous (fun z : Gap h0 × V => A z.1 z.2) ∧
      (∀ h, 0 < h.1 →
        Integrable (fun v => Real.exp (-‖v‖^2/(4*h.1)) • A h v) ∧
        Integrable (fun z => gaussian z • A h (Real.sqrt h.1 • z))) ∧
      (∀ h : Gap h0, 0 < h.1 → ∀ px : P × K,
        (∫ v, Real.exp (-‖v‖^2/(4*h.1)) • A h v) px =
          iteratedFDeriv ℝ q
            (fun x => ∫ v, Real.exp (-‖v‖^2/(4*h.1)) * B h px.1 x v) px.2) ∧
      Tendsto
        (fun h : Gap h0 => (4*Real.pi*h.1)^(-(Module.finrank ℝ V : ℝ)/2) •
          (∫ v, Real.exp (-‖v‖^2/(4*h.1)) • A h v))
        (𝓝[{h : Gap h0 | 0 < h.1}] (⟨0, ⟨le_rfl, hh0⟩⟩ : Gap h0))
        (𝓝 (A ⟨0, ⟨le_rfl, hh0⟩⟩ 0)) := by
  have hpjets (h : Gap h0) (p : P) (k : ℕ) (hk : k ≤ m) :
      ContinuousOn (fun z : E × V =>
        iteratedFDeriv ℝ k (fun x => B h p x z.2) z.1) (U ×ˢ univ) := by
    have hg : Continuous (fun z : E × V => (((h,p),z.1),z.2)) := by fun_prop
    exact (hjets k hk).comp hg.continuousOn
      (fun z (hz : z ∈ U ×ˢ (univ : Set V)) => ⟨⟨mem_univ _, hz.1⟩, hz.2⟩)
  have hp (h : Gap h0) (p : P) := actual_gaussian_spatial_jets hU hL (B h p)
    (hB h p) (hpjets h p) (hsupport h p) h.1
  have hJ : Continuous (fun z : (Gap h0 × (P × K)) × V =>
      iteratedFDeriv ℝ q (fun x => B z.1.1 z.1.2.1 x z.2) z.1.2.2) :=
    (hjets q hq).comp_continuous
      (((continuous_fst.fst.prodMk continuous_fst.snd.fst).prodMk
        (continuous_subtype_val.comp continuous_fst.snd.snd)).prodMk continuous_snd)
      (fun z => ⟨⟨mem_univ _, hKU z.1.2.2.property⟩,mem_univ _⟩)
  obtain ⟨A,hAe,hAc,hAi,hAt⟩ := continuous_compact_gaussian_limit hh0
    (fun h (px : P × K) v => iteratedFDeriv ℝ q (fun x => B h px.1 x v) px.2) hJ hL
    (fun h px v hv => actual_jet_zero_off_support hU (B h px.1)
      (hsupport h px.1) q (hKU px.2.property) hv)
  have hAs (h : Gap h0) : HasCompactSupport (A h) := by
    apply HasCompactSupport.intro hL
    intro v hv
    apply ContinuousMap.ext
    intro px
    change A h v px = 0
    rw [hAe]
    exact actual_jet_zero_off_support hU (B h px.1) (hsupport h px.1)
      q (hKU px.2.property) hv
  have hRes (h : Gap h0) (hh : 0 < h.1) := normalized_gaussian_rescale
    (A h) (hAc.comp (continuous_const.prodMk continuous_id)) (hAs h) hh
  refine ⟨fun h p => (hp h p).1, A,hAe,hAc,?_,?_,?_⟩
  · intro h hh
    exact ⟨(hRes h hh).1, hAi h⟩
  · intro h hh px
    rw [ContinuousMap.integral_apply (hRes h hh).1 px]
    change (∫ v, Real.exp (-‖v‖^2/(4*h.1)) • A h v px) = _
    simp_rw [hAe]
    exact ((hp h px.1).2 q hq px.2 (hKU px.2.property)).2.symm
  · have ht := hAt.const_smul ((4*Real.pi)^(-(Module.finrank ℝ V : ℝ)/2))
    have hm : (4*Real.pi)^(-(Module.finrank ℝ V : ℝ)/2) *
        (4*Real.pi)^((Module.finrank ℝ V : ℝ)/2) = 1 := by
      rw [← Real.rpow_add (by positivity)]
      simp only [neg_div, neg_add_cancel, Real.rpow_zero]
    simp only [smul_smul, hm, one_smul] at ht
    apply (ht.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact (hRes h hh).2.2.symm

/-- Normalized Euclidean Gaussian averaging, with its intended diagonal value.
The heat interpretation uses h≥0; at h=0 this is evaluation at the origin. -/
def gaussianSpatialAverage (h : ℝ) (f : V → ℝ) : ℝ :=
  if h = 0 then f 0 else
    (4*Real.pi*h)^(-(Module.finrank ℝ V : ℝ)/2) *
      ∫ v, Real.exp (-‖v‖^2/(4*h)) * f v

/-- Joint continuity and a common compact support give genuine Gaussian
integrability and concentration at the origin for a scalar family. -/
theorem gaussianSpatialAverage_tendsto_of_continuous_compact_support
    {h₀ : ℝ} (hh₀ : 0 ≤ h₀) (B : Icc (0 : ℝ) h₀ → V → ℝ)
    (hB : Continuous (fun z : Icc (0 : ℝ) h₀ × V => B z.1 z.2))
    {L : Set V} (hL : IsCompact L)
    (hs : ∀ h v, v ∉ L → B h v = 0) :
    (∀ h : Icc (0 : ℝ) h₀, 0 < h.val →
      Integrable (fun v => Real.exp (-‖v‖ ^ 2 / (4 * h.val)) * B h v)) ∧
    Tendsto (fun h : Icc (0 : ℝ) h₀ => gaussianSpatialAverage h.val (B h))
      (𝓝[{h : Icc (0 : ℝ) h₀ | 0 < h.val}] ⟨0, ⟨le_rfl, hh₀⟩⟩)
      (𝓝 (B ⟨0, ⟨le_rfl, hh₀⟩⟩ 0)) := by
  have hBc : Continuous (fun z : (Icc (0 : ℝ) h₀ × Unit) × V => B z.1.1 z.2) :=
    hB.comp (continuous_fst.fst.prodMk continuous_snd)
  obtain ⟨A, hAe, _, hAi, ht⟩ := continuous_compact_gaussian_limit hh₀
    (fun h (_ : Unit) v => B h v) hBc hL (fun h _ v hv => hs h v hv)
  have hmass : (4 * Real.pi) ^ (-(Module.finrank ℝ V : ℝ) / 2) *
      (4 * Real.pi) ^ ((Module.finrank ℝ V : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add (by positivity)]
    simp only [neg_div, neg_add_cancel, Real.rpow_zero]
  have hres (h : Icc (0 : ℝ) h₀) (hh : 0 < h.val) := normalized_gaussian_rescale
    (B h) (hB.comp (continuous_const.prodMk continuous_id))
    (HasCompactSupport.intro hL (hs h)) hh
  refine ⟨fun h hh => (hres h hh).1, ?_⟩
  have ht' := (continuous_eval_const ()).continuousAt.tendsto.comp ht
  have he (h : Icc (0 : ℝ) h₀) :
      (∫ z : V, gaussian z • A h (Real.sqrt h.val • z)) () =
        ∫ z : V, gaussian z * B h (Real.sqrt h.val • z) := by
    rw [ContinuousMap.integral_apply (hAi h)]
    simp only [ContinuousMap.smul_apply, smul_eq_mul, hAe]
  simp only [Function.comp_def, he, ContinuousMap.smul_apply, smul_eq_mul, hAe] at ht'
  have hlim := ht'.const_mul ((4 * Real.pi) ^ (-(Module.finrank ℝ V : ℝ) / 2))
  rw [← mul_assoc, hmass, one_mul] at hlim
  apply (hlim.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  simpa only [gaussianSpatialAverage, ne_of_gt hh, ite_false, smul_eq_mul, gaussian]
    using (hres h hh).2.2.symm

/-- The scalar concentration law in the ordinary positive-gap filter. Only
joint continuity on a compact time interval and common support are required. -/
theorem gaussianSpatialAverage_tendsto_nhdsGT_of_continuousOn
    {h₀ : ℝ} (hh₀ : 0 < h₀) (B : ℝ → V → ℝ)
    (hB : ContinuousOn (fun z : ℝ × V => B z.1 z.2) (Icc 0 h₀ ×ˢ univ))
    {L : Set V} (hL : IsCompact L)
    (hs : ∀ h ∈ Icc (0 : ℝ) h₀, ∀ v, v ∉ L → B h v = 0) :
    Tendsto (fun h => gaussianSpatialAverage h (B h)) (𝓝[>] 0) (𝓝 (B 0 0)) := by
  have hc : Continuous (fun z : Icc (0 : ℝ) h₀ × V => B z.1.val z.2) :=
    hB.comp_continuous (continuous_subtype_val.prodMap continuous_id)
      (fun z => ⟨z.1.property, mem_univ _⟩)
  have ht := (gaussianSpatialAverage_tendsto_of_continuous_compact_support hh₀.le
    (fun h v => B h.val v) hc hL (fun h v hv => hs h.val h.property v hv)).2
  have hsmall : ∀ᶠ h : ℝ in 𝓝[>] 0, h ∈ Ioc (0 : ℝ) h₀ := by
    filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds hh₀).filter_mono nhdsWithin_le_nhds]
      with h hh hcap
    exact ⟨hh, hcap.le⟩
  have hp : Tendsto (projIcc (0 : ℝ) h₀ hh₀.le) (𝓝[>] 0)
      (𝓝[{h : Icc (0 : ℝ) h₀ | 0 < h.val}] ⟨0, ⟨le_rfl, hh₀.le⟩⟩) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [projIcc_of_mem hh₀.le ⟨le_rfl, hh₀.le⟩] using
        (continuous_projIcc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
          Tendsto (projIcc (0 : ℝ) h₀ hh₀.le) (𝓝[>] 0) (𝓝 (projIcc 0 h₀ hh₀.le 0)))
    · filter_upwards [hsmall] with h hh
      simpa only [projIcc_of_mem hh₀.le ⟨hh.1.le, hh.2⟩, mem_ofPred_eq] using hh.1
  apply (ht.comp hp).congr'
  filter_upwards [hsmall] with h hh
  simp only [Function.comp_def, projIcc_of_mem hh₀.le ⟨hh.1.le, hh.2⟩]

private theorem gaussianSpatialAverage_jet {U : Set E} (hU : IsOpen U)
    {L : Set V} (hL : IsCompact L) (f : E → V → ℝ) {m : ℕ}
    (hf : ∀ v, ContDiffOn ℝ m (fun x => f x v) U)
    (hjets : ∀ q ≤ m, ContinuousOn
      (fun z : E × V => iteratedFDeriv ℝ q (fun x => f x z.2) z.1) (U ×ˢ univ))
    (hs : ∀ x ∈ U, ∀ v, v ∉ L → f x v = 0)
    {h : ℝ} (hh : 0 < h) {q : ℕ} (hq : q ≤ m) {x : E} (hx : x ∈ U) :
    Integrable (fun v => Real.exp (-‖v‖^2/(4*h)) •
      iteratedFDeriv ℝ q (fun y => f y v) x) ∧
    Integrable (fun z => gaussian z •
      iteratedFDeriv ℝ q (fun y => f y (Real.sqrt h • z)) x) ∧
    iteratedFDeriv ℝ q (fun y => gaussianSpatialAverage h (f y)) x =
      (4*Real.pi)^(-(Module.finrank ℝ V : ℝ)/2) •
        ∫ z, gaussian z • iteratedFDeriv ℝ q (fun y => f y (Real.sqrt h • z)) x := by
  have hc : Continuous (fun v => iteratedFDeriv ℝ q (fun y => f y v) x) :=
    (hjets q hq).comp_continuous (continuous_const.prodMk continuous_id)
      (fun v => ⟨hx,mem_univ _⟩)
  have hcs : HasCompactSupport (fun v => iteratedFDeriv ℝ q (fun y => f y v) x) :=
    HasCompactSupport.intro hL (fun v hv => actual_jet_zero_off_support hU f hs q hx hv)
  obtain ⟨_,hri,hres⟩ := normalized_gaussian_rescale _ hc hcs hh
  obtain ⟨hreg,hder⟩ := actual_gaussian_spatial_jets hU hL f hf hjets hs h
  refine ⟨(hder q hq x hx).1, hri, ?_⟩
  simp only [gaussianSpatialAverage, ne_of_gt hh, ite_false]
  have hcq : ContDiffAt ℝ q (fun y => ∫ v, Real.exp (-‖v‖^2/(4*h)) * f y v) x :=
    (hreg.contDiffAt (hU.mem_nhds hx)).of_le (by exact_mod_cast hq)
  have he := iteratedFDeriv_const_smul_apply' hcq
    (a := (4*Real.pi*h)^(-(Module.finrank ℝ V : ℝ)/2))
  change iteratedFDeriv ℝ q
    (fun y => (4*Real.pi*h)^(-(Module.finrank ℝ V : ℝ)/2) •
      ∫ v, Real.exp (-‖v‖^2/(4*h)) * f y v) x = _
  rw [he,(hder q hq x hx).2]
  exact hres

/-- A common compact support and continuous actual spatial jets through order m
produce a Cm normalized Gaussian average, its actual rescaled derivative formula,
and uniform convergence of its true jets on every compact observation core.
Only the stated m spatial derivatives are used. The zero-gap operator is evaluation
at v=0; the limit is taken through positive gaps in the original compact interval. -/
theorem gaussianSpatialAverage_contDiffOn_and_tendsto_jets
    {h0 : ℝ} (hh0 : 0 < h0) {U : Set E} (hU : IsOpen U)
    {K : Set E} [CompactSpace K] (hKU : K ⊆ U)
    (B : Icc (0 : ℝ) h0 → P → E → V → ℝ) {m : ℕ}
    (hB : ∀ h p v, ContDiffOn ℝ m (fun x => B h p x v) U)
    (hjets : ∀ q ≤ m, ContinuousOn
      (fun z : ((Icc (0 : ℝ) h0 × P) × E) × V =>
        iteratedFDeriv ℝ q (fun x => B z.1.1.1 z.1.1.2 x z.2) z.1.2)
      ((univ ×ˢ U) ×ˢ univ))
    {L : Set V} (hL : IsCompact L)
    (hsupport : ∀ h p x, x ∈ U → ∀ v, v ∉ L → B h p x v = 0) :
    (∀ h p, ContDiffOn ℝ m (fun x => gaussianSpatialAverage h.1 (B h p x)) U) ∧
    (∀ q ≤ m, ∀ h : Icc (0 : ℝ) h0, 0 < h.1 → ∀ p x, x ∈ U →
      Integrable (fun v : V => Real.exp (-‖v‖^2/(4*h.1)) •
        iteratedFDeriv ℝ q (fun y => B h p y v) x) ∧
      Integrable (fun z : V => Real.exp (-‖z‖^2/4) •
        iteratedFDeriv ℝ q (fun y => B h p y (Real.sqrt h.1 • z)) x) ∧
      iteratedFDeriv ℝ q (fun y => gaussianSpatialAverage h.1 (B h p y)) x =
        (4*Real.pi)^(-(Module.finrank ℝ V : ℝ)/2) •
          ∫ z : V, Real.exp (-‖z‖^2/4) •
            iteratedFDeriv ℝ q (fun y => B h p y (Real.sqrt h.1 • z)) x) ∧
    ∀ q ≤ m, ∃ J : Icc (0 : ℝ) h0 → C(P × K, E [×q]→L[ℝ] ℝ),
      (∀ h px, J h px =
        iteratedFDeriv ℝ q (fun y => gaussianSpatialAverage h.1 (B h px.1 y)) px.2) ∧
      Tendsto J (𝓝[{h : Icc (0 : ℝ) h0 | 0 < h.1}] ⟨0,⟨le_rfl,hh0.le⟩⟩)
        (𝓝 (J ⟨0,⟨le_rfl,hh0.le⟩⟩)) := by
  have hpjets (h : Gap h0) (p : P) (q : ℕ) (hq : q ≤ m) :
      ContinuousOn (fun z : E × V =>
        iteratedFDeriv ℝ q (fun x => B h p x z.2) z.1) (U ×ˢ univ) := by
    have hg : Continuous (fun z : E × V => (((h,p),z.1),z.2)) := by fun_prop
    exact (hjets q hq).comp hg.continuousOn
      (fun z (hz : z ∈ U ×ˢ (univ : Set V)) => ⟨⟨mem_univ _,hz.1⟩,hz.2⟩)
  have hraw (h : Gap h0) (p : P) := actual_gaussian_spatial_jets hU hL (B h p)
    (hB h p) (hpjets h p) (hsupport h p) h.1
  refine ⟨?_,?_,?_⟩
  · intro h p
    by_cases hh : h.1 = 0
    · simpa only [gaussianSpatialAverage,hh,ite_true] using hB h p 0
    · simpa only [gaussianSpatialAverage,hh,ite_false] using
        contDiffOn_const.mul (hraw h p).1
  · intro q hq h hh p x hx
    exact gaussianSpatialAverage_jet hU hL (B h p) (hB h p) (hpjets h p)
      (hsupport h p) hh hq hx
  · intro q hq
    obtain ⟨_,A,hAe,_,hAi,hAj,hAt⟩ := actual_spatial_gaussian_limit hh0.le
      hU hKU B hB hjets hL hsupport q hq
    let J : Gap h0 → C(P × K, E [×q]→L[ℝ] ℝ) := fun h =>
      if h.1 = 0 then A ⟨0,⟨le_rfl,hh0.le⟩⟩ 0 else
        (4*Real.pi*h.1)^(-(Module.finrank ℝ V : ℝ)/2) •
          ∫ v, Real.exp (-‖v‖^2/(4*h.1)) • A h v
    refine ⟨J,?_,?_⟩
    · intro h px
      by_cases hh : h.1 = 0
      · have he : h = (⟨0,⟨le_rfl,hh0.le⟩⟩ : Gap h0) := Subtype.ext hh
        subst h
        simpa only [J,gaussianSpatialAverage,ite_true] using hAe ⟨0,⟨le_rfl,hh0.le⟩⟩ 0 px
      · have hhpos : 0 < h.1 := lt_of_le_of_ne h.property.1 (Ne.symm hh)
        simp only [J,hh,ite_false]
        change (4*Real.pi*h.1)^(-(Module.finrank ℝ V : ℝ)/2) •
          (∫ v, Real.exp (-‖v‖^2/(4*h.1)) • A h v) px = _
        rw [hAj h hhpos px]
        simp only [gaussianSpatialAverage,hh,ite_false]
        have hcq := ((hraw h px.1).1.contDiffAt (hU.mem_nhds (hKU px.2.property))).of_le
          (show (q : ℕ∞ω) ≤ m by exact_mod_cast hq)
        exact (iteratedFDeriv_const_smul_apply' hcq).symm
    · have ht := hAt.congr' (show
          (fun h : Gap h0 => (4*Real.pi*h.1)^(-(Module.finrank ℝ V : ℝ)/2) •
            ∫ v, Real.exp (-‖v‖^2/(4*h.1)) • A h v) =ᶠ[
              𝓝[{h : Gap h0 | 0 < h.1}] ⟨0,⟨le_rfl,hh0.le⟩⟩] J from by
        filter_upwards [self_mem_nhdsWithin] with h hh
        simp only [J,ne_of_gt hh,ite_false])
      simpa only [J,ite_true] using ht

end DifferentialGeometry.Analysis

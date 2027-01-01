/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeCoherentRowFamily
import RicciFlow.Analysis.Parabolic.TimeSobolev.WeakMovingMassEnergy

/-! # Weak moving-mass pairing and native scalar physical products -/
noncomputable section
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev

/-- Full signed pairing law for two weak moving-mass curves, including endpoint terms. -/
def weakMovingMassPairingContract
    {X L : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {T : ℝ} (hT : 0 < T) (i : X →L[ℝ] L)
    (J R : Icc (0 : ℝ) T → L →L[ℝ] L →L[ℝ] ℝ)
    (U V : timeL2 X T) (p q : timeH1 (X →L[ℝ] ℝ) T) : Prop :=
  let ν := timeMeasure T
  let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
  let Pair := fun t => J (pt t) (i (U t)) (i (V t))
  let Rate := fun t => p.deriv t (V t) + q.deriv t (U t) -
    R (pt t) (i (U t)) (i (V t))
  Integrable Pair ν ∧ Integrable Rate ν ∧
  ∃ B : ℝ → ℝ, AbsolutelyContinuousOnInterval B 0 T ∧
    ContinuousOn B (Icc 0 T) ∧ B =ᵐ[ν] Pair ∧
    (∀ᵐ t ∂ν, HasDerivAt B (Rate t) t) ∧
    (∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T,
      B t - B s = ∫ r in s..t, Rate r) ∧
    (∀ η : ℝ → ℝ, ContDiff ℝ 1 η →
      Integrable (fun r => deriv η r * Pair r + η r * Rate r) ν ∧
      (∫ r, deriv η r * Pair r + η r * Rate r ∂ν) = η T * B T - η 0 * B 0) ∧
    (∀ z : ℝ → ℝ, ContinuousOn z (Icc 0 T) → z =ᵐ[ν] Pair → EqOn z B (Icc 0 T))

open private scalar_ac_of_weak from
  RicciFlow.Analysis.Parabolic.TimeSobolev.WeakMovingMassEnergy in
/-- Polarization gives the full signed pairing law at weak time regularity. -/
theorem exists_weak_moving_mass_pairing
    {X L : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {T : ℝ} (hT : 0 < T) (i : X →L[ℝ] L)
    (J R : Icc (0 : ℝ) T → L →L[ℝ] L →L[ℝ] ℝ)
    (hJ : Continuous J) (hR : ∀ a b, Continuous (fun t => R t a b))
    {N : ℝ} (hN : 0 ≤ N) (hRb : ∀ t, ‖R t‖ ≤ N)
    (hsym : ∀ t x y, J t x y = J t y x)
    (hRsym : ∀ t x y, R t x y = R t y x)
    (hd : ∀ (a b : L) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T),
      HasDerivWithinAt (fun r => J (projIcc 0 T hT.le r) a b)
        (R ⟨t, ht⟩ a b) (Icc 0 T) t)
    (U V : timeL2 X T) (p q : timeH1 (X →L[ℝ] ℝ) T)
    (hp : p.toFun =ᵐ[timeMeasure T]
      (fun t => (J (projIcc 0 T hT.le t) (i (U t))).comp i))
    (hq : q.toFun =ᵐ[timeMeasure T]
      (fun t => (J (projIcc 0 T hT.le t) (i (V t))).comp i)) :
    weakMovingMassPairingContract hT i J R U V p q := by
  let ν := timeMeasure T
  let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
  let Energy := fun (W : timeL2 X T) t => J (pt t) (i (W t)) (i (W t))
  let QR := fun (W : timeL2 X T) (r : timeH1 (X →L[ℝ] ℝ) T) t =>
    2 * r.deriv t (W t) - R (pt t) (i (W t)) (i (W t))
  let Pair := fun t => J (pt t) (i (U t)) (i (V t))
  let Rate := fun t => p.deriv t (V t) + q.deriv t (U t) -
    R (pt t) (i (U t)) (i (V t))
  have hsum : (p + q).toFun =ᵐ[ν]
      (fun t => (J (pt t) (i ((U + V) t))).comp i) := by
    filter_upwards [hp, hq, Lp.coeFn_add U V,
      ae_restrict_mem (μ := volume) measurableSet_Icc] with t hpt hqt hUV ht
    rw [timeH1.toFun_add p q ht, hpt, hqt, hUV]
    ext z
    simp only [Pi.add_apply, map_add, add_apply, ContinuousLinearMap.comp_apply, pt]
  obtain ⟨hEU, hQU, EU, _hAU, _hCU, _haU, _hdU, _hFU, hTU, _huU⟩ :=
    exists_weak_moving_mass_energy hT i J R hJ hR hN hRb hsym hd U p hp
  obtain ⟨hEV, hQV, EV, _hAV, _hCV, _haV, _hdV, _hFV, hTV, _huV⟩ :=
    exists_weak_moving_mass_energy hT i J R hJ hR hN hRb hsym hd V q hq
  obtain ⟨hES, hQS, ES, _hAS, _hCS, _haS, _hdS, _hFS, hTS, _huS⟩ :=
    exists_weak_moving_mass_energy hT i J R hJ hR hN hRb hsym hd (U + V) (p + q) hsum
  have hPair : Pair =ᵐ[ν] fun t => (Energy (U + V) t - Energy U t - Energy V t) / 2 := by
    filter_upwards [Lp.coeFn_add U V] with t ht
    dsimp only [Pair, Energy]
    rw [ht]
    simp only [Pi.add_apply, map_add, add_apply]
    rw [hsym (pt t) (i (V t)) (i (U t))]
    ring
  have hRate : Rate =ᵐ[ν] fun t => (QR (U + V) (p + q) t - QR U p t - QR V q t) / 2 := by
    have hpq : (p + q).deriv = p.deriv + q.deriv := timeH1.deriv_add p q
    filter_upwards [Lp.coeFn_add U V, Lp.coeFn_add p.deriv q.deriv] with t hUV hpqt
    dsimp only [Rate, QR]
    rw [hpq, hpqt, hUV]
    simp only [Pi.add_apply, map_add, add_apply]
    rw [hRsym (pt t) (i (V t)) (i (U t))]
    ring
  have hP : Integrable Pair ν := (((hES.sub hEU).sub hEV).div_const 2).congr hPair.symm
  have hQ : Integrable Rate ν := (((hQS.sub hQU).sub hQV).div_const 2).congr hRate.symm
  refine ⟨hP, hQ, scalar_ac_of_weak hT hP hQ ?_⟩
  intro η hη _hηc hηs
  have h0 : η 0 = 0 := image_eq_zero_of_notMem_tsupport (fun h => (hηs h).1.false)
  have hT0 : η T = 0 := image_eq_zero_of_notMem_tsupport (fun h => (hηs h).2.false)
  obtain ⟨hiU, hvU⟩ := hTU η hη
  obtain ⟨hiV, hvV⟩ := hTV η hη
  obtain ⟨hiS, hvS⟩ := hTS η hη
  simp only [h0, hT0, zero_mul, sub_self] at hvU hvV hvS
  have hiP : Integrable (fun r => deriv η r * Pair r) ν :=
    IntegrableOn.continuousOn_mul hη.continuous_deriv_one.continuousOn hP isCompact_Icc
  have hiQ : Integrable (fun r => η r * Rate r) ν :=
    IntegrableOn.continuousOn_mul hη.continuous.continuousOn hQ isCompact_Icc
  have he : (fun r => deriv η r * Pair r + η r * Rate r) =ᵐ[ν]
      (fun r => ((deriv η r * Energy (U + V) r + η r * QR (U + V) (p + q) r) -
        (deriv η r * Energy U r + η r * QR U p r) -
        (deriv η r * Energy V r + η r * QR V q r)) / 2) := by
    filter_upwards [hPair, hRate] with r hpr hqr
    rw [hpr, hqr]
    ring
  have hz : (∫ r, deriv η r * Pair r + η r * Rate r ∂ν) = 0 := by
    rw [integral_congr_ae he, integral_div]
    have hsplit : (∫ r, (deriv η r * Energy (U + V) r + η r * QR (U + V) (p + q) r) -
        (deriv η r * Energy U r + η r * QR U p r) -
        (deriv η r * Energy V r + η r * QR V q r) ∂ν) =
        ((∫ r, deriv η r * Energy (U + V) r + η r * QR (U + V) (p + q) r ∂ν) -
          (∫ r, deriv η r * Energy U r + η r * QR U p r ∂ν)) -
          (∫ r, deriv η r * Energy V r + η r * QR V q r ∂ν) := by
      exact (integral_sub (hiS.sub hiU) hiV).trans
        (congrArg (fun a => a - ∫ r, deriv η r * Energy V r + η r * QR V q r ∂ν)
          (integral_sub hiS hiU))
    rw [hsplit, hvS, hvU, hvV]
    norm_num
  rw [integral_add hiP hiQ] at hz
  linarith

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev

namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- The actual physical product of two selected native scalar trajectories satisfies
absolute continuity, the signed gradient/curvature rate, and every endpoint pairing law. -/
def nativeScalarMassPairingContract
    (S : SolutionOn (I := I) (M := M) D) {c T : ℝ} (hT : 0 < T)
    (F : NativeSlabEvolution (c := c) S hT) : Prop :=
  let q := S.family.metric c
  let g := fun t => S.family.metric (c - t)
  let ν := timeMeasure T
  let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
  let hb := fun t (ht : t ∈ Icc (0 : ℝ) T) =>
    F.metricBound (c - t) ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩
  let e := scalarMetricFamilyEnergy q g hb
  let j := scalarH1ToL2 q
  ∀ u v : Lp ℝ 2 (riemannianVolumeMeasure I M q),
    let U := F.scalarH1 u
    let V := F.scalarH1 v
    let vu := F.scalarL2 u
    let vv := F.scalarL2 v
    let Pair := fun t => ∫ x, vu (pt t) x * vv (pt t) x
      ∂riemannianVolumeMeasure I M (g (pt t))
    let Rate := fun t => -e (pt t) (U t) (V t) - e (pt t) (V t) (U t) -
      ∫ x, metricScalarAt (g (pt t)) x * (j (U t) x * j (V t) x)
        ∂riemannianVolumeMeasure I M (g (pt t))
    Integrable Pair ν ∧ Integrable Rate ν ∧
    AbsolutelyContinuousOnInterval Pair 0 T ∧ ContinuousOn Pair (Icc 0 T) ∧
    Pair 0 = ⟪u, v⟫_ℝ ∧
    (∀ᵐ t ∂ν, HasDerivAt Pair (Rate t) t) ∧
    (∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T,
      Pair t - Pair s = ∫ r in s..t, Rate r) ∧
    (∀ η : ℝ → ℝ, ContDiff ℝ 1 η →
      Integrable (fun r => deriv η r * Pair r + η r * Rate r) ν ∧
      (∫ r, deriv η r * Pair r + η r * Rate r ∂ν) =
        η T * Pair T - η 0 * ⟪u, v⟫_ℝ)

open private native_scalar_initial from
  RicciFlow.Geometry.Flow.RicciFlow.NativeCoherentRowFamily in
/-- The original moving-volume product obeys the native weak pairing law,
including the curvature correction and both time endpoints. -/
theorem native_scalar_mass_pairing
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T : ℝ} (hT : 0 < T) (hKD : Icc (c - T) c ⊆ D.regular)
    (F : NativeSlabEvolution (c := c) S hT) :
    nativeScalarMassPairingContract S hT F := by
  unfold nativeScalarMassPairingContract
  intro q g ν pt hb e j u v U V vu vv Pair Rate
  let J := scalarL2MetricFamilyMass q g hb
  have hreg (t) (ht : t ∈ Icc (0 : ℝ) T) : c - t ∈ D.regular :=
    hKD ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩
  have hSc (t) (ht : t ∈ Icc (0 : ℝ) T) :=
    F.scalarBound (c - t) ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩
  obtain ⟨R, hRval, hsame, hRc, _hftc, hderiv, A, hA, hbd, hLip⟩ :=
    reversed_scalarL2_mass_variation S hS hT
      (zero_le_one.trans F.curvatureConstant_ge_one) hreg hb hSc
  have hJ : Continuous J := by
    have hl : LipschitzWith ⟨A, zero_le_one.trans hA⟩ J := by
      apply LipschitzWith.of_dist_le_mul
      intro s t
      simpa only [dist_eq_norm, Subtype.dist_eq, Real.dist_eq, Real.norm_eq_abs,
        NNReal.coe_mk] using! hLip t s
    exact hl.continuous
  have hRcont (a b : Lp ℝ 2 (riemannianVolumeMeasure I M q)) :
      Continuous (fun t => R t a b) :=
    hRc.comp ((continuous_id : Continuous (fun t : Icc (0 : ℝ) T => t)).prodMk
      (continuous_const (y := (a, b))))
  have hRb (t : Icc (0 : ℝ) T) : ‖R t‖ ≤ A := by
    apply ContinuousLinearMap.opNorm_le_bound₂ _ (zero_le_one.trans hA)
    intro a b
    exact (hbd t a b).2.1
  have hsym (t : Icc (0 : ℝ) T) (a b : Lp ℝ 2 (riemannianVolumeMeasure I M q)) :
      J t a b = J t b a := by
    rw [(scalarL2MetricFamilyMass_pair q g hb t a b).2,
      (scalarL2MetricFamilyMass_pair q g hb t b a).2]
    apply integral_congr_ae
    exact ae_of_all _ fun x => mul_comm _ _
  obtain ⟨p, hp, hpd, _hpi, hva, _hpt⟩ := F.scalarWeak u
  obtain ⟨r, hr, hrd, _hri, hwa, _hrt⟩ := F.scalarWeak v
  have hp' : p.toFun =ᵐ[ν] fun t => (J (pt t) (j (U t))).comp j := by
    filter_upwards [hp] with t ht
    rw [ht]
    ext z
    exact (hsame (pt t) (U t) z).symm
  have hr' : r.toFun =ᵐ[ν] fun t => (J (pt t) (j (V t))).comp j := by
    filter_upwards [hr] with t ht
    rw [ht]
    ext z
    exact (hsame (pt t) (V t) z).symm
  obtain ⟨hiPair, hiRate, B, hAC, hBC, hBa, hBD, hFTC, hTest, hUnique⟩ :=
    exists_weak_moving_mass_pairing hT j J R hJ hRcont (zero_le_one.trans hA)
      hRb hsym (fun t a b => (hbd t a b).2.2) hderiv U V p r hp' hr'
  have hval (t : ℝ) : Pair t = J (pt t) (vu (pt t)) (vv (pt t)) :=
    (scalarL2MetricFamilyMass_pair q g hb (pt t) (vu (pt t)) (vv (pt t))).2.symm
  have hPc : Continuous Pair := by
    have he : Pair = fun t => J (pt t) (vu (pt t)) (vv (pt t)) := funext hval
    rw [he]
    exact (((hJ.comp continuous_projIcc).clm_apply
      (vu.continuous.comp continuous_projIcc)).clm_apply
      (vv.continuous.comp continuous_projIcc))
  have hPa : Pair =ᵐ[ν] fun t => J (pt t) (j (U t)) (j (V t)) := by
    filter_upwards [hva, hwa] with t ht hs
    rw [hval, ht, hs]
  have hRa : (fun t => p.deriv t (V t) + r.deriv t (U t) -
      R (pt t) (j (U t)) (j (V t))) =ᵐ[ν] Rate := by
    filter_upwards [hpd, hrd] with t ht hs
    rw [ht, hs, (hRval (pt t) (j (U t)) (j (V t))).2]
    rfl
  have heq : EqOn Pair B (Icc (0 : ℝ) T) := hUnique Pair hPc.continuousOn hPa
  have hzero : Pair 0 = ⟪u, v⟫_ℝ := by
    rw [hval]
    have hpt0 : pt 0 = ⟨0, le_rfl, hT.le⟩ := projIcc_of_mem hT.le ⟨le_rfl, hT.le⟩
    rw [hpt0, native_scalar_initial S hT F u, native_scalar_initial S hT F v,
      (scalarL2MetricFamilyMass_pair q g hb ⟨0, le_rfl, hT.le⟩ u v).2]
    simp only [g, sub_zero, q]
    rw [L2.inner_def]
    apply integral_congr_ae
    exact ae_of_all _ fun x => mul_comm _ _
  refine ⟨hiPair.congr hPa.symm, hiRate.congr hRa,
    hAC.congr (by simpa only [uIcc_of_le hT.le] using heq.symm),
    hPc.continuousOn, hzero, ?_, ?_, ?_⟩
  · have hint : ∀ᵐ t ∂ν, t ∈ Ioo (0 : ℝ) T := by
      have hi := ae_restrict_mem (μ := (volume : Measure ℝ))
        (measurableSet_Ioo : MeasurableSet (Ioo (0 : ℝ) T))
      simpa only [ν, Measure.restrict_congr_set Ioo_ae_eq_Icc, timeMeasure] using hi
    filter_upwards [hBD, hRa, hint] with t ht hrx hti
    rw [hrx] at ht
    apply ht.congr_of_eventuallyEq
    exact Filter.eventually_of_mem (Icc_mem_nhds hti.1 hti.2) fun x hx => heq hx
  · intro s hs t ht
    rw [heq hs, heq ht, hFTC s hs t ht]
    apply intervalIntegral.integral_congr_ae_restrict
    exact ae_mono (Measure.restrict_mono
      (uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ht)) le_rfl) hRa
  · intro η hη
    obtain ⟨hi, hid⟩ := hTest η hη
    have he : (fun t => deriv η t * J (pt t) (j (U t)) (j (V t)) + η t *
        (p.deriv t (V t) + r.deriv t (U t) - R (pt t) (j (U t)) (j (V t)))) =ᵐ[ν]
        (fun t => deriv η t * Pair t + η t * Rate t) := by
      filter_upwards [hPa, hRa] with t hpv hrv
      rw [hpv, hrv]
    refine ⟨hi.congr he, ?_⟩
    rw [← integral_congr_ae he, hid, ← heq ⟨hT.le, le_rfl⟩,
      ← heq ⟨le_rfl, hT.le⟩, hzero]

end DifferentialGeometry.PDE.RicciFlow
end

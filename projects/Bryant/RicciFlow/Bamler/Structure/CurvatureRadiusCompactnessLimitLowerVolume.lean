/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.CurvatureRadiusCompactnessVolumeTransfer
import RicciFlow.Bamler.Structure.CurvatureRadiusCompactnessLocalVolume
import RicciFlow.Bamler.MetricFlow.ParabolicLimitStageIdentification
import RicciFlow.Bamler.MetricFlow.ParabolicStageExists
import RicciFlow.Bamler.MetricFlow.ChartRealization

/-! # Lower volume in the actual limiting regular slice

The compact individual balls of an actual `ParabolicStage` capture smaller
source regular-slice balls. Smooth metric convergence transfers their volume
floors to the stage limit; Claim 9.24.1 identifies the latter with the actual
limiting regular slice. This is the quantitative transfer used in Bamler III,
`Lem_tdrrm_h`. Source lower floors and the unscathed limiting neighborhood are
separate geometric inputs, supplied by the original-flow and §15(g) producers.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open DifferentialGeometry.Topology RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal NNReal
universe u v
namespace Bamler.MetricFlow.SmoothConvergence
variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}
  {hI : ∀ o, (P o).times.OrdConnected} {hIn : ∀ o, (P o).times.Nontrivial}
  {hcompat : RegularPartsCompatible P} {xs : ∀ n, (P (some n)).flow.SpaceTime}
  {D Tm Tp a b r : ℝ}
attribute [local instance] borelOf
private local instance (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) :
    SigmaCompactSpace St.domain := isSigmaCompact_iff_sigmaCompactSpace.mp
  (Geometry.isSigmaCompact_of_isOpen (𝓡 St.dim) St.domain.isOpen)

attribute [-instance] Subtype.instMeasurableSpace in
private theorem ParabolicStage.eventually_volume_source_ball_le
    (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r)
    (h0 : (0 : ℝ) ∈ Icc a b) {ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ < r) :
    ∀ᶠ k in atTop,
      regularBallVolume hI hIn hcompat (some (St.sub k)) (xs (St.sub k)) (ρ / 8) ≤
        ENNReal.ofReal ((2 : ℝ) ^ St.dim) *
          riemannianVolumeMeasure (𝓡 St.dim) St.domain (St.limit 0)
            (riemannianClosedBallOf (St.limit 0) ⟨St.center, St.center_mem⟩ (ρ / 2)) := by
  have : BorelSpace St.domain := borelSpace_borelOf _
  have : Nonempty St.domain := ⟨⟨St.center, St.center_mem⟩⟩
  let p : St.domain := ⟨St.center, St.center_mem⟩
  let K := riemannianClosedBallOf (St.limit 0) p (ρ / 2)
  have hK : IsCompact K := (St.ball ρ hρr).1.of_isClosed_subset
    (Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _) fun y hy =>
      subset_closure (lt_of_le_of_lt hy
        ((ENNReal.ofReal_lt_ofReal_iff hρ).2 (by linarith)))
  filter_upwards [St.metric_tendsto K hK 0 (1 - (4 : ℝ)⁻¹) (by norm_num)] with k hk
  set t := ((xs (St.sub k)).time : ℝ)
  have ht : t ∈ (St.chart k).times := by simpa using St.times_mem k 0 h0
  have hcenter : (St.chart k).toSpaceTime (St.toCarrier k p, ⟨t, ht⟩) = xs (St.sub k) :=
    St.center_eq k ht
  have hto : t ∈ (St.chart k).openTimes :=
    (St.chart k).mem_openTimes_of_isRegularPoint (St.toCarrier k p, ⟨t, ht⟩)
      (hcenter.symm ▸ St.mem_regularPart k)
  let Φ := partialDiffeomorphOfInjOnOpen (St.toCarrier k) isOpen_univ
    ((St.isLocalDiffeomorph k).isLocalDiffeomorphOn _) (St.injective k).injOn
  have hcomp (y : St.domain) (hy : y ∈ K) (w : TangentSpace (𝓡 St.dim) y) :
      (St.limit 0).inner y w w ≤ 4 * ((St.chart k).metric t).inner (St.toCarrier k y)
        (mfderiv (𝓡 St.dim) (𝓡 (St.chart k).dim) (St.toCarrier k) y w)
        (mfderiv (𝓡 St.dim) (𝓡 (St.chart k).dim) (St.toCarrier k) y w) ∧
      ((St.chart k).metric t).inner (St.toCarrier k y)
        (mfderiv (𝓡 St.dim) (𝓡 (St.chart k).dim) (St.toCarrier k) y w)
        (mfderiv (𝓡 St.dim) (𝓡 (St.chart k).dim) (St.toCarrier k) y w) ≤
        4 * (St.limit 0).inner y w w := by
    simpa only [add_zero, localPullMetric_inner] using
      inner_comparison_of_metricDerivNormSupOn_lt hK (by norm_num : (1 : ℝ) < 4)
        (hk 0 h0) hy w
  have hcap := PartialDiffeomorph.ball_subset_image_closedBall_of_metric_lower
    (St.limit 0) ((St.chart k).metric t) Φ p (by positivity : 0 < ρ / 2)
    (by norm_num : (0 : ℝ) < 2) hK (fun _ _ => mem_univ _)
    (fun y hy w => by
      rw [show (2 : ℝ) ^ 2 = 4 by norm_num]
      exact (hcomp y hy w).1)
  have hquarter : ρ / 2 / 2 = ρ / 4 := by ring
  rw [hquarter] at hcap
  have hc : IsCompact (closure (riemannianBallOf ((St.chart k).metric t)
      (St.toCarrier k p) (ρ / 4))) :=
    (hK.image (St.isLocalDiffeomorph k).contMDiff.continuous).of_isClosed_subset
      isClosed_closure (closure_minimal hcap
        (hK.image (St.isLocalDiffeomorph k).contMDiff.continuous).isClosed)
  have hcapSlice := (St.chart k).sliceBall_subset_image_riemannianBallOf
    (hI (some (St.sub k))) (hIn (some (St.sub k))) (hcompat (some (St.sub k)))
    (St.toCarrier k p) hto (by positivity : 0 < ρ / 4) hc
  have heighth : ρ / 4 / 2 = ρ / 8 := by ring
  rw [heighth] at hcapSlice
  let 𝓢 := regularSpacetime hI hIn hcompat (some (St.sub k))
  have heq : (St.chart k).toRegularPartChart (St.toCarrier k p, ⟨t, hto⟩) =
      (⟨xs (St.sub k), St.mem_regularPart k⟩ : (P (some (St.sub k))).flow.regularPart) :=
    Subtype.ext hcenter
  have hslice : 𝓢.sliceVolume t
      (𝓢.sliceBall ⟨xs (St.sub k), St.mem_regularPart k⟩ (ρ / 8)) ≤
      riemannianVolumeMeasure (𝓡 (St.chart k).dim) (St.chart k).Carrier
        ((St.chart k).metric t)
        (riemannianBallOf ((St.chart k).metric t) (St.toCarrier k p) (ρ / 4)) := by
    apply RicciFlowSpacetime.sliceVolume_le_of_subset_chartSliceImage
      (𝓢 := 𝓢) (φ := (St.chart k).toRegularPartChart) ⟨St.chart k, rfl⟩ hto
    rw [heq] at hcapSlice
    rintro z hz
    obtain ⟨y, hy, rfl⟩ := hcapSlice hz
    exact ⟨y, hy, hto, rfl⟩
  have hv := PartialDiffeomorph.volume_ball_le_mul_volume_closedBall_of_metric_bounds
    (St.limit 0) ((St.chart k).metric t) Φ p (by positivity : 0 < ρ / 2)
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 4) hK
    (fun _ _ => mem_univ _) (fun y hy w => by
      rw [show (2 : ℝ) ^ 2 = 4 by norm_num]
      exact (hcomp y hy w).1)
    (fun y hy w => (hcomp y hy w).2)
  have hcst : Real.sqrt ((4 : ℝ) ^ St.dim) = (2 : ℝ) ^ St.dim := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 St.dim, pow_mul]
    exact Real.sqrt_sq (by positivity)
  simp only [finrank_euclideanSpace_fin, hcst, hquarter] at hv
  rw [regularBallVolume, dite_eq_left (St.mem_regularPart k)]
  exact hslice.trans hv


attribute [-instance] Subtype.instMeasurableSpace in
/-- An eventual source volume floor at `ρ/8` gives a floor on the actual limiting
regular-slice ball at `ρ`. Compact carrier balls come from the actual parabolic
stage. The limiting neighborhood is identified by Claim 9.24.1. -/
theorem ParabolicStage.le_regularBallVolume_of_eventually_lower {H : ℝ≥0}
    (hS : Setting P C J H) (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r)
    {xInf : (P none).flow.SpaceTime}
    (hconv : C.PointConvergesWithin (fun o => (extend xInf xs o).time)
      (fun o => (extend xInf xs o).point) J)
    (hx : xInf ∈ (P none).flow.regularPart) {ρ T₁m T₁p α : ℝ}
    (hρ : 0 < ρ) (hρr : ρ < r) (hT₁m : 0 < T₁m) (hT₁p : 0 < T₁p)
    (haT : a ≤ -T₁m) (hbT : T₁p ≤ b)
    (hbot : ∃ s ∈ I none, s ≤ (xInf.time : ℝ) - T₁m)
    (htop : ∃ s ∈ I none, (xInf.time : ℝ) + T₁p ≤ s)
    (hU : (regularSpacetime hI hIn hcompat none).IsOpenUnscathed ⟨xInf, hx⟩ ρ T₁m T₁p)
    (hR : Subtype.val '' (regularSpacetime hI hIn hcompat none).openParabolicNbhd
      ⟨xInf, hx⟩ ρ T₁m T₁p ⊆ smoothSet C J hI hIn hcompat)
    (hvolume : ∀ᶠ k in atTop, ENNReal.ofReal α ≤
      regularBallVolume hI hIn hcompat (some (St.sub k)) (xs (St.sub k)) (ρ / 8)) :
    ENNReal.ofReal (α / (2 : ℝ) ^ St.dim) ≤
      regularBallVolume hI hIn hcompat none xInf ρ := by
  have : BorelSpace St.domain := borelSpace_borelOf _
  let p : St.domain := ⟨St.center, St.center_mem⟩
  let U := riemannianBallOf (St.limit 0) p ρ
  let 𝓢 := regularSpacetime hI hIn hcompat none
  have h0 : (0 : ℝ) ∈ Ioo (-T₁m) T₁p := ⟨by linarith, hT₁p⟩
  have h0ab : (0 : ℝ) ∈ Ioo a b := ⟨by linarith, by linarith⟩
  obtain ⟨κ, hκ, X, -, hinj, himage, hiso, hb, -⟩ := St.claim9241_ab hS hconv
    strictMono_id hx hρ hT₁m hT₁p hρr.le haT hbT hbot htop hU hR
  let c : St.domain → (P none).flow.SpaceTime := fun y => X (0, y)
  have htime : ∀ q ∈ Ioo (-T₁m) T₁p ×ˢ U,
      ((X q).time : ℝ) = (xInf.time : ℝ) + q.1 := by
    rintro ⟨σ, y⟩ hq
    obtain ⟨φ, W, -, hyW, -, δ, hδ, -, χ, -, hX⟩ := hiso (σ, y) hq
    obtain ⟨ht, hX'⟩ := hX σ ⟨by linarith, by linarith⟩
    rw [(hX' y hyW).1]
    rfl
  have hmem (y : St.domain) (hy : y ∈ U) :
      c y ∈ Subtype.val '' 𝓢.openParabolicNbhd ⟨xInf, hx⟩ ρ T₁m T₁p :=
    himage ▸ mem_image_of_mem X (show (0, y) ∈ Ioo (-T₁m) T₁p ×ˢ U from ⟨h0, hy⟩)
  have hreg (y : St.domain) (hy : y ∈ U) : c y ∈ (P none).flow.regularPart := by
    obtain ⟨w, -, hw⟩ := hmem y hy
    exact hw ▸ w.2
  have hinjU : InjOn c U := fun y hy y' hy' he =>
    congrArg Prod.snd (hinj (mk_mem_prod h0 hy) (mk_mem_prod h0 hy') he)
  have hchart : ∀ y ∈ U, ∃ φ : (P none).flow.RegularChart, φ.dim = St.dim ∧
      ∃ W : Set St.domain, IsOpen W ∧ y ∈ W ∧ W ⊆ U ∧
      ∃ χ : St.domain → φ.Carrier, ContMDiffOn (𝓡 St.dim) (𝓡 φ.dim) ∞ χ W ∧
      ∃ ht : (xInf.time : ℝ) ∈ φ.times, ∀ y' ∈ W,
        c y' = φ.toSpaceTime (χ y', ⟨_, ht⟩) ∧
        ∀ e₁ e₂ : TangentSpace (𝓡 St.dim) y',
          (φ.metric xInf.time).inner (χ y')
            (mfderiv (𝓡 St.dim) (𝓡 φ.dim) χ y' e₁)
            (mfderiv (𝓡 St.dim) (𝓡 φ.dim) χ y' e₂) = (St.limit 0).inner y' e₁ e₂ := by
    intro y hy
    obtain ⟨φ, W, hWo, hyW, hWU, δ, hδ, -, χ, hχ, hX⟩ := hiso (0, y) ⟨h0, hy⟩
    obtain ⟨ht, hX'⟩ := hX 0 ⟨by linarith, by linarith⟩
    have hd : φ.dim = St.dim := St.dim_eq_of_pointConvergesWithin hS hκ h0ab
      (smoothSet_subset_comp_strictMono (St.strictMono_sub.comp hκ) (hR (hmem y hy)))
      (by
        obtain ⟨s, hs, hts⟩ := htop
        refine ⟨s, hs, ?_⟩
        rw [htime (0, y) ⟨h0, hy⟩]
        dsimp
        linarith)
      (hb (0, y) ⟨h0, hy⟩) φ (χ y) ⟨_, ht⟩ (hX' y hyW).1.symm
    refine ⟨φ, hd, W, hWo, hyW, hWU, χ, hχ, ?_⟩
    refine ⟨by simpa only [add_zero] using ht, ?_⟩
    intro y' hy'
    simpa only [add_zero] using hX' y' hy'
  have hopen : IsOpen U := isOpen_lt
    (Geometry.Riemannian.continuous_riemannianEDist _ _) continuous_const
  have hv : riemannianVolumeMeasure (𝓡 St.dim) St.domain (St.limit 0) U ≤
      𝓢.sliceVolume xInf.time (Subtype.val ⁻¹' (c '' U)) := by
    exact volume_le_regularPartSpacetime_sliceVolume_of_chartwise_isometry
      (hI none) (hIn none) (hcompat none) (St.limit 0) hopen hinjU hreg hchart
  have hsub : Subtype.val ⁻¹' (c '' U) ⊆ 𝓢.sliceBall ⟨xInf, hx⟩ ρ := by
    rintro z ⟨y, hy, heq⟩
    have hzP : z ∈ 𝓢.openParabolicNbhd ⟨xInf, hx⟩ ρ T₁m T₁p := by
      obtain ⟨w, hw, heq'⟩ := hmem y hy
      exact Subtype.ext (heq'.trans heq) ▸ hw
    have hzt : 𝓢.time z = 𝓢.time ⟨xInf, hx⟩ := by
      change ((z : (P none).flow.SpaceTime).time : ℝ) = (xInf.time : ℝ)
      rw [← heq]
      simpa only [add_zero] using htime (0, y) ⟨h0, hy⟩
    obtain ⟨w, hw, s, -, hsurv⟩ := 𝓢.mem_parabolicNbhd.1 hzP.1
    obtain rfl : s = 𝓢.time w := by rw [← hsurv.time_eq, hzt, hw.1]
    rw [hsurv.unique (𝓢.survivesTo_self w)]
    exact hw
  have htarget : riemannianVolumeMeasure (𝓡 St.dim) St.domain (St.limit 0) U ≤
      regularBallVolume hI hIn hcompat none xInf ρ := by
    rw [regularBallVolume, dite_eq_left hx]
    exact hv.trans (RicciFlowSpacetime.sliceVolume_mono hsub)
  have hsmall : riemannianClosedBallOf (St.limit 0) p (ρ / 2) ⊆ U := fun y hy =>
    lt_of_le_of_lt hy ((ENNReal.ofReal_lt_ofReal_iff hρ).2 (half_lt_self hρ))
  obtain ⟨k, hklo, hkup⟩ := (hvolume.and
    (St.eventually_volume_source_ball_le (Ioo_subset_Icc_self h0ab) hρ hρr)).exists
  have hfloor : ENNReal.ofReal α ≤ ENNReal.ofReal ((2 : ℝ) ^ St.dim) *
      regularBallVolume hI hIn hcompat none xInf ρ :=
    hklo.trans (hkup.trans (mul_le_mul_right ((measure_mono hsmall).trans htarget) _))
  have hpow : 0 < (2 : ℝ) ^ St.dim := by positivity
  rw [ENNReal.ofReal_div_of_pos hpow]
  exact (ENNReal.div_le_iff' (ENNReal.ofReal_pos.mpr hpow).ne' ENNReal.ofReal_ne_top).mpr
    (by simpa only [mul_comm] using hfloor)

attribute [-instance] Subtype.instMeasurableSpace in
/-- The positive volume floor depends only on the source floor and `H`. The stage
dimension is bounded using the actual concentrated source flow. -/
theorem ParabolicStage.le_regularBallVolume_uniform_of_eventually_lower {H : ℝ≥0}
    (hS : Setting P C J H) (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r)
    {xInf : (P none).flow.SpaceTime}
    (hconv : C.PointConvergesWithin (fun o => (extend xInf xs o).time)
      (fun o => (extend xInf xs o).point) J)
    (hx : xInf ∈ (P none).flow.regularPart) {ρ T₁m T₁p α : ℝ}
    (hρ : 0 < ρ) (hρr : ρ < r) (hT₁m : 0 < T₁m) (hT₁p : 0 < T₁p)
    (haT : a ≤ -T₁m) (hbT : T₁p ≤ b)
    (hbot : ∃ s ∈ I none, s ≤ (xInf.time : ℝ) - T₁m)
    (htop : ∃ s ∈ I none, (xInf.time : ℝ) + T₁p ≤ s)
    (hU : (regularSpacetime hI hIn hcompat none).IsOpenUnscathed ⟨xInf, hx⟩ ρ T₁m T₁p)
    (hR : Subtype.val '' (regularSpacetime hI hIn hcompat none).openParabolicNbhd
      ⟨xInf, hx⟩ ρ T₁m T₁p ⊆ smoothSet C J hI hIn hcompat)
    (hvolume : ∀ᶠ k in atTop, ENNReal.ofReal α ≤
      regularBallVolume hI hIn hcompat (some (St.sub k)) (xs (St.sub k)) (ρ / 8)) (hα : 0 < α) :
    0 < α / (2 : ℝ) ^ ⌊(H : ℝ) / 4⌋₊ ∧
      ENNReal.ofReal (α / (2 : ℝ) ^ ⌊(H : ℝ) / 4⌋₊) ≤
        regularBallVolume hI hIn hcompat none xInf ρ := by
  let p : St.domain := ⟨St.center, St.center_mem⟩
  have ht : ((xs (St.sub 0)).time : ℝ) ∈ (St.chart 0).times := by
    simpa only [add_zero] using St.times_mem 0 0 (show (0 : ℝ) ∈ Icc a b from
      ⟨by linarith, by linarith⟩)
  have ho : ((xs (St.sub 0)).time : ℝ) ∈ (St.chart 0).openTimes :=
    (St.chart 0).mem_openTimes_of_isRegularPoint (St.toCarrier 0 p, ⟨_, ht⟩)
      ((St.center_eq 0 ht).symm ▸ St.mem_regularPart 0)
  have hd : (St.chart 0).dim = St.dim :=
    (dim_eq_of_isLocalDiffeomorphAt (St.isLocalDiffeomorph 0 p)).symm
  let z := (St.chart 0).toSliceManifold ho hd (St.toCarrier 0 p)
  have hn : St.dim ≤ ⌊(H : ℝ) / 4⌋₊ := ParabolicStage.dim_le_floor
    (hS.ordConnected_times (some (St.sub 0)))
    (by rw [hS.times_eq]; exact hS.leftOpen (some (St.sub 0)))
    (hS.hConcentrated _) (hS.almostAlwaysIntrinsic _) z
  refine ⟨div_pos hα (by positivity), ?_⟩
  have hh := St.le_regularBallVolume_of_eventually_lower hS hconv hx hρ hρr hT₁m hT₁p
    haT hbT hbot htop hU hR hvolume
  apply le_trans (ENNReal.ofReal_le_ofReal ?_) hh
  apply div_le_div_of_nonneg_left hα.le (by positivity)
  exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn

end Bamler.MetricFlow.SmoothConvergence

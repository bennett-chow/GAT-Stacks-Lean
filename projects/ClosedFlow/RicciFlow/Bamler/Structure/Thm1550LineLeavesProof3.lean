/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550LineLeavesProof2
import RicciFlow.Bamler.MetricFlow.SliceMeasurableEmbedding
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensityContinuity
import DifferentialGeometry.Geometry.Metric.Family.JointSmoothness

/-! # Theorem 15.50 (v) line leaves: Tonelli in one regular chart

Bamler III, arXiv:2009.03243v2, proof of Theorem 15.50 (v), TeX lines 5398–5430. This file
proves `Elc1550ChartPieceMeasurableStatement` (`Thm1550LineLeavesProof2.lean`), and with it the
two lag-measurability leaves `Thm1550LineTruncSliceMeasurableStatement` and
`Thm1550LineDeltaSliceMeasurableStatement`.

Fix a regular chart `φ`, a Borel set `A ⊆ φ(M' × {s ∈ openTimes φ | s < 𝔱(z)})` and a reference
metric `q = g'_0` on `M'`. On `U = {s ∈ openTimes φ | s < 𝔱(z)} × M'` (open) the kernel
`K(z; φ(p, s))` (`contMDiffOn_regularPartHeatKernel`), the weight `w(φ(p, s))`
(`Elc1550ChartContinuousBefore`), the volume ratio `dg'_s / dq` (the chart metrics form a smooth
Ricci flow; `riemannianVolumeDensity_family_continuousOn`) and the chart map `φ(p, s)` are
continuous, so the integrand `Φ(s, p)` below is jointly Borel and `s ↦ ∫ Φ(s, ·) dq` is
measurable (`StronglyMeasurable.integral_prod_right'`). At each lag `σ > 0` this integral at
`s = 𝔱(z) - σ` is the piece integral: `ν_{z;s}` restricted to the chart image is the push
forward of `K(z; φ(·, s)) dg'_s` (`comap_kernel_eq_withDensity_regularPartHeatKernel`,
`restrict_range_slice_of_sigmaCompact`), and `dg'_s = ρ(s, ·) dq`
(`riemannianVolumeMeasure_eq_withDensity`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Function
open DifferentialGeometry.Integral.Measure RicciFlow.Analysis.Heat.SmoothKernel
open DifferentialGeometry.Geometry.Curvature
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

/-- **`Elc1550ChartPieceMeasurableStatement` holds** (Tonelli in one regular chart). -/
theorem elc1550ChartPieceMeasurable : Elc1550ChartPieceMeasurableStatement.{u} := by
  classical
  intro I F hI hIn hIl n w hw hwm z hwc δ hδ τ Kmax hτ hK φ A hA hAsub
  let mST : MeasurableSpace F.SpaceTime := borel F.SpaceTime
  have bST : BorelSpace F.SpaceTime := ⟨rfl⟩
  let mC : MeasurableSpace φ.Carrier := borelOf φ.Carrier
  have bC : BorelSpace φ.Carrier := borelSpace_borelOf φ.Carrier
  have : SecondCountableTopology φ.Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin φ.dim)) φ.Carrier
  set O : Set ℝ := {s | s ∈ φ.openTimes ∧ s < z.time} with hOdef
  have hOo : IsOpen O := isOpen_openTimes_inter_Iio hI hIl φ z.time z.time.2
  set U : Set (ℝ × φ.Carrier) := O ×ˢ univ with hUdef
  have hUm : MeasurableSet U := (hOo.prod isOpen_univ).measurableSet
  set q := φ.metric 0 with hqdef
  set μ := riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier q with hμdef
  have : SigmaFinite μ := riemannianVolumeMeasure_sigmaFinite q
  -- the continuous factors on `U`, extended by constants
  set kf : ℝ × φ.Carrier → ℝ :=
    U.piecewise (fun x => φ.chartValue (F.regularPartHeatKernel z) x.1 x.2) (fun _ => 0)
    with hkfdef
  have hkfm : Measurable kf :=
    (contMDiffOn_regularPartHeatKernel hI hIl φ z).continuousOn.measurable_piecewise
      continuousOn_const hUm
  set wf : ℝ × φ.Carrier → ℝ := U.piecewise (fun x => φ.chartValue w x.1 x.2) (fun _ => 0)
    with hwfdef
  have hwfm : Measurable wf := (hwc φ).measurable_piecewise continuousOn_const hUm
  have hρc : ContinuousOn (fun x : ℝ × φ.Carrier =>
      riemannianVolumeDensity q (φ.metric x.1) x.2) U := by
    rintro ⟨s, p⟩ ⟨hs, -⟩
    obtain ⟨a, b, hsab, habN, habO⟩ := exists_Icc_mem_subset_of_mem_nhds (hOo.mem_nhds hs)
    have hab : a ≤ b := hsab.1.trans hsab.2
    have hgs : RicciFlow.Geometry.Metric.Family.LocallySmoothOn φ.metric (Icc a b) :=
      φ.isRicciFlowOn.locallySmooth a (habO ⟨le_rfl, hab⟩).1.1 b (habO ⟨hab, le_rfl⟩).1.1 hab
    have hρ := riemannianVolumeDensity_family_continuousOn q φ.metric fun α i j =>
      (chartGramMatrix_joint_contMDiffOn φ.metric (Icc a b) hgs.contMDiffOn α i j).continuousOn
    exact (hρ.continuousAt (prod_mem_nhds habN univ_mem)).continuousWithinAt
  set ρf : ℝ × φ.Carrier → ℝ :=
    U.piecewise (fun x => riemannianVolumeDensity q (φ.metric x.1) x.2) (fun _ => 0)
    with hρfdef
  have hρfm : Measurable ρf := hρc.measurable_piecewise continuousOn_const hUm
  -- the chart map on `U`
  let Ψ0 : ℝ × φ.Carrier → F.SpaceTime := fun x =>
    if h : x.1 ∈ φ.times then φ.toSpaceTime (x.2, ⟨x.1, h⟩) else z
  have hΨc : ContinuousOn Ψ0 U := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : U.domRestrict Ψ0 = fun x : U => φ.toSpaceTime (x.1.2, ⟨x.1.1, x.2.1.1.1⟩) := by
      funext x
      exact dite_eq_left x.2.1.1.1
    rw [heq]
    exact φ.isOpenEmbedding_toSpaceTime.continuous.comp
      ((continuous_snd.comp continuous_subtype_val).prodMk
        ((continuous_fst.comp continuous_subtype_val).subtype_mk _))
  set Ψ : ℝ × φ.Carrier → F.SpaceTime := U.piecewise Ψ0 (fun _ => z) with hΨdef
  have hΨm : Measurable Ψ := hΨc.measurable_piecewise continuousOn_const hUm
  -- the integrand
  have hψc : Continuous (fun a => elc1550LevelCut δ a) :=
    Real.smoothTransition.continuous.comp ((continuous_id.sub continuous_const).div_const δ)
  set G : ℝ × φ.Carrier → ℝ := fun x =>
    (-Real.log (kf x) - (n : ℝ) / 2 * Real.log (4 * Real.pi * ((z.time : ℝ) - x.1))) *
      elc1550LevelCut δ ((4 * Real.pi * ((z.time : ℝ) - x.1)) ^ ((n : ℝ) / 2) * kf x) * wf x
    with hGdef
  have hlag : Measurable fun x : ℝ × φ.Carrier => 4 * Real.pi * ((z.time : ℝ) - x.1) :=
    measurable_const.mul (measurable_const.sub measurable_fst)
  have hGm : Measurable G :=
    ((hkfm.log.neg.sub (measurable_const.mul hlag.log)).mul
      (hψc.measurable.comp ((hlag.pow_const _).mul hkfm))).mul hwfm
  set B : Set (ℝ × φ.Carrier) := U ∩ Ψ ⁻¹' A with hBdef
  have hBm : MeasurableSet B := hUm.inter (hΨm hA)
  set Φ : ℝ × φ.Carrier → ℝ := B.indicator fun x => ρf x * (kf x * G x) with hΦdef
  have hΦm : Measurable Φ := (hρfm.mul (hkfm.mul hGm)).indicator hBm
  have hH : StronglyMeasurable fun s => ∫ p, Φ (s, p) ∂μ :=
    hΦm.stronglyMeasurable.integral_prod_right'
  -- the integral at each lag is the piece integral
  have hslice : ∀ σ : ℝ, 0 < σ →
      ∫ p, Φ ((z.time : ℝ) - σ, p) ∂μ = elc1550L2Piece F n w δ z A σ := by
    intro σ hσ0
    by_cases hsO : (z.time : ℝ) - σ ∈ O
    · have h : 0 < σ ∧ (z.time : ℝ) - σ ∈ I := ⟨hσ0, φ.times_subset hsO.1.1⟩
      have hs : (z.time : ℝ) - σ ∈ φ.openTimes := hsO.1
      have hsT : (z.time : ℝ) - σ < z.time := hsO.2
      unfold elc1550L2Piece
      rw [dite_eq_left h]
      have hcomap := comap_kernel_eq_withDensity_regularPartHeatKernel hI hIl φ z hs hsT
      have hrange := RegularChart.restrict_range_slice_of_sigmaCompact hs.1 hcomap
      have he := φ.measurableEmbedding_slice_of_sigmaCompact hs.1
      have hSsub : {y : F.Slice ⟨_, h.2⟩ | (⟨⟨_, h.2⟩, y⟩ : F.SpaceTime) ∈ A} ⊆
          range (φ.slice ⟨_, hs.1⟩) := by
        intro y hy
        obtain ⟨q', -, hq'eq⟩ := hAsub hy
        exact ⟨q'.1, (φ.eq_slice_of_toSpaceTime_eq (t := ⟨_, hs.1⟩) hq'eq).2⟩
      rw [← Measure.restrict_restrict_of_subset hSsub, hrange, he.setIntegral_map]
      have hBs : MeasurableSet (φ.slice ⟨_, hs.1⟩ ⁻¹'
          {y : F.Slice ⟨_, h.2⟩ | (⟨⟨_, h.2⟩, y⟩ : F.SpaceTime) ∈ A}) :=
        (φ.isOpenEmbedding_toSpaceTime.continuous.comp (continuous_id.prodMk continuous_const :
          Continuous fun p : φ.Carrier => (p, (⟨_, hs.1⟩ : φ.times)))).measurable hA
      have hxU : ∀ p : φ.Carrier, ((z.time : ℝ) - σ, p) ∈ U := fun p => ⟨hsO, mem_univ p⟩
      have hkf : ∀ p, kf ((z.time : ℝ) - σ, p) =
          F.regularPartHeatKernel z (φ.toSpaceTime (p, ⟨_, hs.1⟩)) := fun p => by
        rw [hkfdef, piecewise_eq_of_mem _ _ _ (hxU p), φ.chartValue_of_mem _ hs.1]
      have hkm : Measurable fun p : φ.Carrier =>
          F.regularPartHeatKernel z (φ.toSpaceTime (p, ⟨_, hs.1⟩)) := by
        have hc := hkfm.comp (measurable_prodMk_left (x := (z.time : ℝ) - σ))
        rwa [show kf ∘ Prod.mk ((z.time : ℝ) - σ) = _ from funext hkf] at hc
      have hρm : Measurable fun p : φ.Carrier =>
          riemannianVolumeDensity q (φ.metric ((z.time : ℝ) - σ)) p :=
        (riemannianVolumeDensity_contMDiff _ _).continuous.measurable
      rw [← integral_indicator hBs, integral_withDensity_eq_integral_toReal_smul
        hkm.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
        riemannianVolumeMeasure_eq_withDensity q (φ.metric ((z.time : ℝ) - σ)),
        integral_withDensity_eq_integral_toReal_smul hρm.ennreal_ofReal
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      beta_reduce
      have hreg : φ.toSpaceTime (p, ⟨_, hs.1⟩) ∈ F.regularPart := ⟨φ, hs.2, (p, ⟨_, hs.1⟩), rfl⟩
      have hK0 : 0 ≤ F.regularPartHeatKernel z (φ.toSpaceTime (p, ⟨_, hs.1⟩)) :=
        regularPartHeatKernel_nonneg hI hIl hreg hsT
      have hρ0 := (riemannianVolumeDensity_pos q (φ.metric ((z.time : ℝ) - σ)) p).le
      have hΨx : Ψ ((z.time : ℝ) - σ, p) = φ.toSpaceTime (p, ⟨_, hs.1⟩) := by
        rw [hΨdef, piecewise_eq_of_mem _ _ _ (hxU p)]
        exact dite_eq_left hs.1
      have hwf : wf ((z.time : ℝ) - σ, p) = w (φ.toSpaceTime (p, ⟨_, hs.1⟩)) := by
        rw [hwfdef, piecewise_eq_of_mem _ _ _ (hxU p), φ.chartValue_of_mem _ hs.1]
      have hρf : ρf ((z.time : ℝ) - σ, p) =
          riemannianVolumeDensity q (φ.metric ((z.time : ℝ) - σ)) p := by
        rw [hρfdef, piecewise_eq_of_mem _ _ _ (hxU p)]
      by_cases hpA : φ.toSpaceTime (p, ⟨_, hs.1⟩) ∈ A
      · have hpB : ((z.time : ℝ) - σ, p) ∈ B := ⟨hxU p, by rw [mem_preimage, hΨx]; exact hpA⟩
        rw [hΦdef, indicator_of_mem hpB, indicator_of_mem (show p ∈ φ.slice ⟨_, hs.1⟩ ⁻¹'
          {y : F.Slice ⟨_, h.2⟩ | (⟨⟨_, h.2⟩, y⟩ : F.SpaceTime) ∈ A} from hpA)]
        simp only [hGdef, hkf, hwf, hρf, sub_sub_cancel, ENNReal.toReal_ofReal hK0,
          ENNReal.toReal_ofReal hρ0, smul_eq_mul]
        rfl
      · have hpB : ((z.time : ℝ) - σ, p) ∉ B := fun hB => hpA (by
          have h2 := hB.2
          rwa [mem_preimage, hΨx] at h2)
        rw [hΦdef, indicator_of_notMem hpB, indicator_of_notMem (show p ∉ φ.slice ⟨_, hs.1⟩ ⁻¹'
          {y : F.Slice ⟨_, h.2⟩ | (⟨⟨_, h.2⟩, y⟩ : F.SpaceTime) ∈ A} from hpA)]
        simp
    · have hΦ0 : ∀ p, Φ ((z.time : ℝ) - σ, p) = 0 := fun p =>
        indicator_of_notMem (fun hB => hsO hB.1.1) _
      simp only [hΦ0, integral_zero]
      unfold elc1550L2Piece
      split_ifs with h
      · have hS : {y : F.Slice ⟨_, h.2⟩ | (⟨⟨_, h.2⟩, y⟩ : F.SpaceTime) ∈ A} = ∅ := by
          refine eq_empty_of_forall_notMem fun y hy => hsO ?_
          obtain ⟨q', hq', hq'eq⟩ := hAsub hy
          have ht : (q'.2 : ℝ) = (z.time : ℝ) - σ :=
            congrArg (fun x : F.SpaceTime => (x.time : ℝ)) hq'eq
          exact ht ▸ hq'
        rw [hS, Measure.restrict_empty, integral_zero_measure]
      · rfl
  have hae : (fun σ => ∫ p, Φ ((z.time : ℝ) - σ, p) ∂μ) =ᵐ[volume.restrict (Ioc (τ / 2) τ)]
      fun σ => elc1550L2Piece F n w δ z A σ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with σ hσ
    exact hslice σ ((half_pos hτ).trans hσ.1)
  exact ((hH.comp_measurable (measurable_const.sub measurable_id)).aestronglyMeasurable).congr hae

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`Thm1550LineTruncSliceMeasurableStatement` holds.** -/
theorem thm1550LineTruncSliceMeasurable (k : ℕ) :
    Thm1550LineTruncSliceMeasurableStatement.{u} E k :=
  thm1550LineTruncSliceMeasurable_of_chartPiece elc1550ChartPieceMeasurable k

/-- **`Thm1550LineDeltaSliceMeasurableStatement` holds.** -/
theorem thm1550LineDeltaSliceMeasurable (k : ℕ) :
    Thm1550LineDeltaSliceMeasurableStatement.{u} E k :=
  thm1550LineDeltaSliceMeasurable_of_chartPiece elc1550ChartPieceMeasurable k

end RicciFlow.Bamler.Structure

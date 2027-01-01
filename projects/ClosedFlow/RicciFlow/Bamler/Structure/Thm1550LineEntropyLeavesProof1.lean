/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550LineLeavesProof3
import RicciFlow.Bamler.Structure.Thm1550LineEntropyIntegrableProof

/-! # Theorem 15.50 (v): the lag measurability of `∫ |h| dν` and the measurability child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.50 (v),
TeX lines 5398–5430. This file proves two of the three children of
`Thm1550LineEntropyIntegrableStatement` (`Thm1550LineEntropyIntegrableProof.lean`):

* `thm1550LineAbsEntSliceMeasurable`: `Thm1550LineAbsEntSliceMeasurableStatement`;
* `thm1550LineDeltaMeasurable`: `Thm1550LineDeltaMeasurableStatement`, from the proved
  `thm1550LineDeltaSliceMeasurable` (`Thm1550LineLeavesProof3.lean`) and
  `thm1550LineDeltaMeasurable_of_slice` (`Thm1550LineChildrenProofF.lean`);

and so `Thm1550LineEntropyIntegrableStatement` over the moment child
`Thm1550LineEntropyMomentStatement` alone (`thm1550LineEntropyIntegrable_of_moment`).

The integrand `|h|` is unbounded, so the lag measurability goes through the Lebesgue integral
`∫⁻_{ℛ_s} ofReal |h| dν` (`elc1550ELAbsLint`), whose real part is the Bochner integral
`elc1550AbsEntSlice` for a nonnegative measurable integrand
(`integral_eq_lintegral_of_nonneg_ae`, valid also when `|h|` is not integrable). On the countable
Borel chart partition of `ℛ` before `𝔱(z)` (`elc1550L2_exists_partition`) the Lebesgue integral
is the sum of the piece integrals (`lintegral_iUnion`), and each piece integral is measurable in
the lag by Tonelli in one regular chart (`Measurable.lintegral_prod_right'`), exactly as in
`elc1550ChartPieceMeasurable`.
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

/-- `∫⁻_{A_s} ofReal |h| dν_{z;s}` over the slice `A_s = {y | (s, y) ∈ A}` of a piece `A` of
space-time, `s = 𝔱(z) - σ`, `h = -log K(z; ·) - (n/2) log(4πσ)` (junk `0` off the domain). -/
def elc1550ELAbsPiece {I : Set ℝ} (F : MetricFlow.{u} I) (n : ℕ) (z : F.SpaceTime)
    (A : Set F.SpaceTime) (σ : ℝ) : ℝ≥0∞ :=
  open scoped Classical in
  if h : 0 < σ ∧ (z.time : ℝ) - σ ∈ I then
    ∫⁻ y in {y : F.Slice ⟨_, h.2⟩ | (⟨⟨_, h.2⟩, y⟩ : F.SpaceTime) ∈ A},
        ENNReal.ofReal |-Real.log (F.regularPartHeatKernel z ⟨⟨_, h.2⟩, y⟩) -
          (n : ℝ) / 2 * Real.log (4 * Real.pi * σ)|
      ∂F.kernel ⟨_, h.2⟩ z.time (show (z.time : ℝ) - σ ≤ z.time from sub_le_self _ h.1.le)
        z.point
  else 0

/-- `∫⁻_{ℛ_s} ofReal |h| dν_{z;s}`, `s = 𝔱(z) - σ` (junk `0` off the domain). -/
def elc1550ELAbsLint {I : Set ℝ} (F : MetricFlow.{u} I) (n : ℕ) (z : F.SpaceTime) (σ : ℝ) :
    ℝ≥0∞ :=
  open scoped Classical in
  if h : 0 < σ ∧ (z.time : ℝ) - σ ∈ I then
    ∫⁻ y in regularSlice F ⟨_, h.2⟩,
        ENNReal.ofReal |-Real.log (F.regularPartHeatKernel z ⟨⟨_, h.2⟩, y⟩) -
          (n : ℝ) / 2 * Real.log (4 * Real.pi * σ)|
      ∂F.kernel ⟨_, h.2⟩ z.time (show (z.time : ℝ) - σ ≤ z.time from sub_le_self _ h.1.le)
        z.point
  else 0

/-! ## Tonelli in one regular chart -/

/-- **The piece integral is measurable in the lag** (Tonelli in one regular chart; the Lebesgue
version of `elc1550ChartPieceMeasurable`). -/
theorem elc1550EL_absPiece_aemeasurable {I : Set ℝ} {F : MetricFlow.{u} I}
    (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (n : ℕ) (z : F.SpaceTime)
    (φ : F.RegularChart) (A : Set F.SpaceTime) (hA : MeasurableSet[borel F.SpaceTime] A)
    (hAsub : A ⊆ elc1550L2ChartImage φ z.time) {τ : ℝ} (hτ : 0 < τ) :
    AEMeasurable (fun σ => elc1550ELAbsPiece F n z A σ) (volume.restrict (Ioc (τ / 2) τ)) := by
  classical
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
  set G : ℝ × φ.Carrier → ℝ := fun x =>
    |-Real.log (kf x) - (n : ℝ) / 2 * Real.log (4 * Real.pi * ((z.time : ℝ) - x.1))|
    with hGdef
  have hlag : Measurable fun x : ℝ × φ.Carrier => 4 * Real.pi * ((z.time : ℝ) - x.1) :=
    measurable_const.mul (measurable_const.sub measurable_fst)
  have hGm : Measurable G := (hkfm.log.neg.sub (measurable_const.mul hlag.log)).abs
  set B : Set (ℝ × φ.Carrier) := U ∩ Ψ ⁻¹' A with hBdef
  have hBm : MeasurableSet B := hUm.inter (hΨm hA)
  set Φ : ℝ × φ.Carrier → ℝ≥0∞ := B.indicator fun x =>
    ENNReal.ofReal (ρf x) * (ENNReal.ofReal (kf x) * ENNReal.ofReal (G x)) with hΦdef
  have hΦm : Measurable Φ :=
    (hρfm.ennreal_ofReal.mul (hkfm.ennreal_ofReal.mul hGm.ennreal_ofReal)).indicator hBm
  have hH : Measurable fun s => ∫⁻ p, Φ (s, p) ∂μ := hΦm.lintegral_prod_right'
  -- the integral at each lag is the piece integral
  have hslice : ∀ σ : ℝ, 0 < σ →
      ∫⁻ p, Φ ((z.time : ℝ) - σ, p) ∂μ = elc1550ELAbsPiece F n z A σ := by
    intro σ hσ0
    by_cases hsO : (z.time : ℝ) - σ ∈ O
    · have h : 0 < σ ∧ (z.time : ℝ) - σ ∈ I := ⟨hσ0, φ.times_subset hsO.1.1⟩
      have hs : (z.time : ℝ) - σ ∈ φ.openTimes := hsO.1
      have hsT : (z.time : ℝ) - σ < z.time := hsO.2
      unfold elc1550ELAbsPiece
      rw [dite_eq_left h]
      have hcomap := comap_kernel_eq_withDensity_regularPartHeatKernel hI hIl φ z hs hsT
      have hrange := RegularChart.restrict_range_slice_of_sigmaCompact hs.1 hcomap
      have he := φ.measurableEmbedding_slice_of_sigmaCompact hs.1
      have hSsub : {y : F.Slice ⟨_, h.2⟩ | (⟨⟨_, h.2⟩, y⟩ : F.SpaceTime) ∈ A} ⊆
          range (φ.slice ⟨_, hs.1⟩) := by
        intro y hy
        obtain ⟨q', -, hq'eq⟩ := hAsub hy
        exact ⟨q'.1, (φ.eq_slice_of_toSpaceTime_eq (t := ⟨_, hs.1⟩) hq'eq).2⟩
      rw [← Measure.restrict_restrict_of_subset hSsub, hrange, he.restrict_map,
        he.lintegral_map]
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
      rw [← lintegral_indicator hBs, lintegral_withDensity_eq_lintegral_mul_non_measurable _
        hkm.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
        riemannianVolumeMeasure_eq_withDensity q (φ.metric ((z.time : ℝ) - σ)),
        lintegral_withDensity_eq_lintegral_mul_non_measurable _ hρm.ennreal_ofReal
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      refine lintegral_congr fun p => ?_
      have hΨx : Ψ ((z.time : ℝ) - σ, p) = φ.toSpaceTime (p, ⟨_, hs.1⟩) := by
        rw [hΨdef, piecewise_eq_of_mem _ _ _ (hxU p)]
        exact dite_eq_left hs.1
      have hρf : ρf ((z.time : ℝ) - σ, p) =
          riemannianVolumeDensity q (φ.metric ((z.time : ℝ) - σ)) p := by
        rw [hρfdef, piecewise_eq_of_mem _ _ _ (hxU p)]
      by_cases hpA : φ.toSpaceTime (p, ⟨_, hs.1⟩) ∈ A
      · have hpB : ((z.time : ℝ) - σ, p) ∈ B := ⟨hxU p, by rw [mem_preimage, hΨx]; exact hpA⟩
        rw [hΦdef, indicator_of_mem hpB, Pi.mul_apply, Pi.mul_apply,
          indicator_of_mem (show p ∈ φ.slice ⟨_, hs.1⟩ ⁻¹'
            {y : F.Slice ⟨_, h.2⟩ | (⟨⟨_, h.2⟩, y⟩ : F.SpaceTime) ∈ A} from hpA)]
        simp only [hGdef, hkf, hρf, sub_sub_cancel]
        rfl
      · have hpB : ((z.time : ℝ) - σ, p) ∉ B := fun hB => hpA (by
          have h2 := hB.2
          rwa [mem_preimage, hΨx] at h2)
        rw [hΦdef, indicator_of_notMem hpB, Pi.mul_apply, Pi.mul_apply,
          indicator_of_notMem (show p ∉ φ.slice ⟨_, hs.1⟩ ⁻¹'
            {y : F.Slice ⟨_, h.2⟩ | (⟨⟨_, h.2⟩, y⟩ : F.SpaceTime) ∈ A} from hpA)]
        simp
    · have hΦ0 : ∀ p, Φ ((z.time : ℝ) - σ, p) = 0 := fun p =>
        indicator_of_notMem (fun hB => hsO hB.1.1) _
      simp only [hΦ0, lintegral_zero]
      unfold elc1550ELAbsPiece
      split_ifs with h
      · have hS : {y : F.Slice ⟨_, h.2⟩ | (⟨⟨_, h.2⟩, y⟩ : F.SpaceTime) ∈ A} = ∅ := by
          refine eq_empty_of_forall_notMem fun y hy => hsO ?_
          obtain ⟨q', hq', hq'eq⟩ := hAsub hy
          have ht : (q'.2 : ℝ) = (z.time : ℝ) - σ :=
            congrArg (fun x : F.SpaceTime => (x.time : ℝ)) hq'eq
          exact ht ▸ hq'
        rw [hS, Measure.restrict_empty, lintegral_zero_measure]
      · rfl
  have hae : (fun σ => ∫⁻ p, Φ ((z.time : ℝ) - σ, p) ∂μ) =ᵐ[volume.restrict (Ioc (τ / 2) τ)]
      fun σ => elc1550ELAbsPiece F n z A σ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with σ hσ
    exact hslice σ ((half_pos hτ).trans hσ.1)
  exact (hH.comp (measurable_const.sub measurable_id)).aemeasurable.congr hae

/-! ## The slice integral over `ℛ` -/

/-- **The Lebesgue slice integral is the sum of the piece integrals** of a countable Borel
partition of `ℛ` before `𝔱(z)`. -/
theorem elc1550EL_absLint_eq_tsum {I : Set ℝ} (F : MetricFlow.{u} I) (hI : I.OrdConnected)
    (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (n : ℕ) (z : F.SpaceTime) (A : ℕ → Set F.SpaceTime)
    (hAm : ∀ j, MeasurableSet[borel F.SpaceTime] (A j)) (hAd : Pairwise (Disjoint on A))
    (hAU : ⋃ j, A j = {y | y ∈ F.regularPart ∧ (y.time : ℝ) < z.time}) (σ : ℝ) :
    elc1550ELAbsLint F n z σ = ∑' j, elc1550ELAbsPiece F n z (A j) σ := by
  let mST : MeasurableSpace F.SpaceTime := borel F.SpaceTime
  have bST : BorelSpace F.SpaceTime := ⟨rfl⟩
  unfold elc1550ELAbsLint elc1550ELAbsPiece
  by_cases h : 0 < σ ∧ (z.time : ℝ) - σ ∈ I
  · simp only [dite_eq_left h]
    have hsT : (z.time : ℝ) - σ < z.time := by linarith [h.1]
    have hacc : IsLeftAccumulationTime I (z.time - σ) :=
      isLeftAccumulationTime_of_leftOpen hI hIl h.2
    have hinc := F.continuous_sliceInclusion ⟨_, h.2⟩ hacc
    have hB : ∀ j, MeasurableSet {y : F.Slice ⟨_, h.2⟩ | (⟨⟨_, h.2⟩, y⟩ : F.SpaceTime) ∈ A j} :=
      fun j => hinc.measurable (hAm j)
    have hBd : Pairwise (Disjoint on fun j =>
        {y : F.Slice ⟨_, h.2⟩ | (⟨⟨_, h.2⟩, y⟩ : F.SpaceTime) ∈ A j}) :=
      fun i j hij => (hAd hij).preimage _
    have hU : regularSlice F ⟨_, h.2⟩ =
        ⋃ j, {y : F.Slice ⟨_, h.2⟩ | (⟨⟨_, h.2⟩, y⟩ : F.SpaceTime) ∈ A j} := by
      ext y
      change _ ∈ F.regularPart ↔ y ∈ ⋃ j, _
      rw [mem_iUnion]
      change _ ↔ ∃ j, (⟨⟨_, h.2⟩, y⟩ : F.SpaceTime) ∈ A j
      rw [← mem_iUnion, hAU]
      exact ⟨fun hy => ⟨hy, hsT⟩, fun hy => hy.1⟩
    rw [hU, lintegral_iUnion hB hBd]
  · simp only [dite_eq_right h, tsum_zero]

/-- **`σ ↦ ∫⁻_{ℛ_{𝔱(z)-σ}} ofReal |h| dν` is a.e. measurable on `(τ/2, τ]`.** -/
theorem elc1550EL_absLint_aemeasurable {I : Set ℝ} (F : MetricFlow.{u} I) (hI : I.OrdConnected)
    (hIn : I.Nontrivial) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (n : ℕ) (z : F.SpaceTime) {τ : ℝ}
    (hτ : 0 < τ) :
    AEMeasurable (fun σ => elc1550ELAbsLint F n z σ) (volume.restrict (Ioc (τ / 2) τ)) := by
  obtain ⟨A, hAm, hAd, hAc, hAU⟩ := elc1550L2_exists_partition (F := F) hI hIn hIl z.time.2
  have hpiece : ∀ j, AEMeasurable (fun σ => elc1550ELAbsPiece F n z (A j) σ)
      (volume.restrict (Ioc (τ / 2) τ)) := by
    intro j
    rcases hAc j with h0 | ⟨φ, hφ⟩
    · have hz : (fun σ => elc1550ELAbsPiece F n z (A j) σ) = fun _ => 0 := by
        funext σ
        unfold elc1550ELAbsPiece
        split_ifs with h
        · rw [h0]
          simp
        · rfl
      rw [hz]
      exact aemeasurable_const
    · exact elc1550EL_absPiece_aemeasurable hI hIl n z φ (A j) (hAm j) hφ hτ
  have heq : (fun σ => elc1550ELAbsLint F n z σ) =
      fun σ => ∑' j, elc1550ELAbsPiece F n z (A j) σ :=
    funext fun σ => elc1550EL_absLint_eq_tsum F hI hIl n z A hAm hAd hAU σ
  rw [heq]
  exact AEMeasurable.tsum hpiece

/-- **The Bochner slice integral of `|h|` is the real part of the Lebesgue one** (for a
nonnegative measurable integrand this holds also when `|h|` is not integrable). -/
theorem elc1550EL_absEntSlice_eq_toReal {I : Set ℝ} (F : MetricFlow.{u} I)
    (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (n : ℕ) (z : F.SpaceTime) (σ : ℝ) :
    elc1550AbsEntSlice F n z σ = (elc1550ELAbsLint F n z σ).toReal := by
  unfold elc1550AbsEntSlice elc1550ELAbsLint
  by_cases h : 0 < σ ∧ (z.time : ℝ) - σ ∈ I
  · simp only [dite_eq_left h]
    have hsT : (z.time : ℝ) - σ < z.time := by linarith [h.1]
    have hKm := elc1550F_measurable_regularPartHeatKernel hI hIl z ⟨_, h.2⟩ hsT
    exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => abs_nonneg _)
      (hKm.log.neg.sub measurable_const).abs.aestronglyMeasurable
  · simp only [dite_eq_right h, ENNReal.toReal_zero]

/-- **`σ ↦ ∫_{ℛ_{𝔱(z)-σ}} |h| dν` is a.e. strongly measurable on `(τ/2, τ]`** over a general
metric flow. -/
theorem elc1550EL_absEntSlice_aestronglyMeasurable {I : Set ℝ} (F : MetricFlow.{u} I)
    (hI : I.OrdConnected) (hIn : I.Nontrivial) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (n : ℕ)
    (z : F.SpaceTime) {τ : ℝ} (hτ : 0 < τ) :
    AEStronglyMeasurable (fun σ => elc1550AbsEntSlice F n z σ)
      (volume.restrict (Ioc (τ / 2) τ)) := by
  have heq : (fun σ => elc1550AbsEntSlice F n z σ) =
      fun σ => (elc1550ELAbsLint F n z σ).toReal :=
    funext fun σ => elc1550EL_absEntSlice_eq_toReal F hI hIl n z σ
  rw [heq]
  exact (elc1550EL_absLint_aemeasurable F hI hIn hIl n z hτ).ennreal_toReal.aestronglyMeasurable

/-! ## The two children -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`Thm1550LineAbsEntSliceMeasurableStatement` holds.** -/
theorem thm1550LineAbsEntSliceMeasurable (k : ℕ) :
    Thm1550LineAbsEntSliceMeasurableStatement.{u} E k := by
  intro _ Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv hgram hhess htime
    htie hker t hat ht0 τ hτ hτa z hz
  have hI0 : R.times = Iic 0 := hZ.2.1
  have hIo : R.times.OrdConnected := by rw [hI0]; exact ordConnected_Iic
  have hIn' : R.times.Nontrivial := by
    rw [hI0]
    exact ⟨-1, mem_Iic.2 (by norm_num), 0, mem_Iic.2 le_rfl, by norm_num⟩
  have hIl : ∀ s ∈ R.times, ∃ s' ∈ R.times, s' < s := by
    intro s hs
    rw [hI0] at hs ⊢
    exact ⟨s - 1, mem_Iic.2 (by linarith [mem_Iic.1 hs]), by linarith⟩
  exact elc1550EL_absEntSlice_aestronglyMeasurable R.flow hIo hIn' hIl _ ⟨t, z⟩ hτ

/-- **`Thm1550LineDeltaMeasurableStatement` holds.** -/
theorem thm1550LineDeltaMeasurable (k : ℕ) : Thm1550LineDeltaMeasurableStatement.{u} E k :=
  thm1550LineDeltaMeasurable_of_slice (thm1550LineDeltaSliceMeasurable k)

/-- **`Thm1550LineEntropyIntegrableStatement` over the moment child alone.** -/
theorem thm1550LineEntropyIntegrable_of_moment {k : ℕ}
    (hMom : Thm1550LineEntropyMomentStatement.{u} E k) :
    Thm1550LineEntropyIntegrableStatement.{u} E k :=
  thm1550LineEntropyIntegrable_of_children (thm1550LineDeltaMeasurable k) hMom
    (thm1550LineAbsEntSliceMeasurable k)

end RicciFlow.Bamler.Structure

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalUnitHeatMeasure
import RicciFlow.Geometry.Measure.ChartVolumeDistortion
import RicciFlow.Geometry.Measure.EuclideanVolumeApplication
import RicciFlow.Geometry.Operator.Gradient.EuclideanChart
import RicciFlow.MeasureTheory.Integral.WindowDensityTransport
import RicciFlow.MeasureTheory.Integral.CapturedChartWeight
import RicciFlow.Analysis.ODE.CompactLocalization
import DifferentialGeometry.Geometry.Operator.NormGradSqScaling

/-! # A single high-mass Euclidean metric chart controls the original pointed Nash entropy -/
noncomputable section
open Set Filter MeasureTheory Real Bamler Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Euclidean
open scoped Topology ENNReal Manifold ContDiff
universe u
namespace BryantBlueprint.PhysicalSourceSlabs
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩
variable {S : ClosedFlowSource.{u}} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {R : PhysicalTangentSequence S Q} (B : PhysicalSourceSlabs R)

/-- Only the metric, the cutoff and the true physical probability of its inner window
are supplied. The spatial heat potential itself and all of its bounds come from the
original closed flow. Both metric inequalities use the heat-lag rescaling. -/
theorem exists_physical_metric_chart_nash_tolerance {ε : ℝ} (hε : 0 < ε) :
    ∃ β ∈ Ioo (0 : ℝ) 1, ∀ (j : ℕ) (s t : physicalWindow j) (hst : s < t),
      (s : ℝ) - 1 ∈ physicalWindow j → ((t : ℝ) - s) ≤ β → ∀ p : S.Space,
      let g := (B.originalSolution j).base.metric
      let K := B.normalizedKernel j
      let ν := conjugateKernelMeasure g K t p s
      let G := scaleMetric ((t : ℝ) - s)⁻¹ (inv_pos.mpr (sub_pos.mpr hst)) (g s)
      ∀ (U : Opens (Euc 4)) (e : Euc 4 → S.Space), IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ e U →
      InjOn e U → Measurable e → ∀ T L : Set (Euc 4), IsCompact T → IsCompact L → T ⊆ L →
      L ⊆ U → ∀ χ : Euc 4 → ℝ, ContDiff ℝ 2 χ → tsupport χ ⊆ L → (∀ x ∈ L, (χ x) ^ 2 ≤ 1) →
      (∀ x ∈ T, χ x = 1) → (∀ x ∈ L, ‖fderiv ℝ χ x‖ ^ 2 ≤ β ^ 2) →
      (∀ x ∈ L, ∀ v : Euc 4, let D := mfderiv (𝓡 4) (𝓡 4) e x v
        ‖v‖ ^ 2 ≤ (1 + β) * G.inner (e x) D D ∧ G.inner (e x) D D ≤ (1 + β) * ‖v‖ ^ 2) →
      1 - β ≤ ν.real (e '' T) → -ε ≤ pointedNashEntropy g K s t p := by
  obtain ⟨η,hη,H⟩ := B.exists_original_physical_chart_nash_tolerance hε
  let β := η/8
  have hβ : 0 < β := div_pos hη.1 (by norm_num)
  have hβ1 : β < 1 := by dsimp [β]; linarith [hη.2]
  let c := 1+β
  have hc : 0 < c := add_pos zero_lt_one hβ
  have heq : c^2 ≤ 1+η/2 := by
    dsimp only [c,β]
    nlinarith [mul_le_mul_of_nonneg_left hη.2.le hη.1.le]
  refine ⟨β,⟨hβ,hβ1⟩,?_⟩
  intro j s t hst hwait hlag p g K ν G U e he hi hm T L hT hL hTL hLU χ hχ hs hχle hone hcut
    hgeom hcap
  let F := kernelPotential g K s t p
  let Ω := riemannianVolumeMeasure (𝓡 4) S.Space G
  let W (y : S.Space) := ENNReal.ofReal (((4*π)⁻¹ * exp (-F y/2))^2)
  have hvol : ν = Ω.withDensity W := B.physical_heat_measure_unit_volume j s t hst p
  have hK : IsEvolvingHeatKernel g s t K := B.rescaled j s t hst (ordConnected_Ioc.out s.2 t.2)
  let : IsProbabilityMeasure ν := hK.isProbabilityMeasure_conjugate le_rfl hst.le le_rfl p
  have hF : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ F := kernelPotential_contMDiff hK le_rfl hst le_rfl p
  have hW : Measurable W := by dsimp [W]; have := hF.continuous; fun_prop
  have hEU (y : Euc 4) (hy : y ∈ U) := (he ⟨y,hy⟩).contMDiffAt
  have hsm : ContDiffOn ℝ ∞ (F ∘ e) U := by
    apply contMDiffOn_iff_contDiffOn.mp
    exact hF.comp_contMDiffOn (fun x hx => (hEU x hx).contMDiffWithinAt)
  obtain ⟨b,hb,_,hbs,hbone,_⟩ := ParametricODE.exists_smooth_compact_cutoff hL U.isOpen hLU
  let f (x : Euc 4) := b x • F (e x)
  have hf : ContDiff ℝ ∞ f := ParametricODE.contDiff_cutoff_smul U.isOpen hb hbs hsm
  have hfeq (x : Euc 4) (hx : x ∈ L) : f =ᶠ[𝓝 x] F ∘ e := by
    filter_upwards [nhds_le_nhdsSet hx hbone] with y hy
    simp [f,hy]
  have hFf (x : Euc 4) (hx : x ∈ L) : F (e x) = f x := (hfeq x hx).eq_of_nhds.symm
  have hei (Z : Set (Euc 4)) (hZ : IsCompact Z) (hZU : Z ⊆ U) : MeasurableSet (e '' Z) :=
    (hZ.image_of_continuousOn fun x hx =>
      (hEU x (hZU hx)).continuousAt.continuousWithinAt).measurableSet
  let m := chartHeatMeasure f L
  have hc4 : Real.sqrt (c ^ Module.finrank ℝ (Euc 4)) = c^2 := by
    rw [finrank_euclideanSpace_fin, show (4:ℕ)=2*2 by decide, pow_mul,Real.sqrt_sq (sq_nonneg _)]
  have hborn : (inferInstance : MeasurableSpace (Euc 4)) = borel (Euc 4) :=
    BorelSpace.measurable_eq
  have hg (x : Euc 4) (v : TangentSpace (𝓡 4) x) :
      (euclideanMetric (E := Euc 4)).inner x v v = ‖(show Euc 4 from v)‖^2 :=
    (euclideanMetric_inner x v v).trans (real_inner_self_eq_norm_sq (show Euc 4 from v))
  have hraw (P : Set S.Space) (hP : MeasurableSet P) := by
    let Z := e ⁻¹' P ∩ L
    have hZ : MeasurableSet Z := (hm hP).inter hL.measurableSet
    have hZb : @MeasurableSet _ (borel (Euc 4)) Z := hborn ▸ hZ
    have Hc := chart_volume_distortion (euclideanMetric (E := Euc 4)) G e U he hi hZb
      (inter_subset_right.trans hLU) hc hc (fun x hx v => by
        rw [hg]; exact hgeom x hx.2 v)
    have hZh : e '' Z = P ∩ e '' L := image_preimage_inter e L P
    rw [hc4, riemannianVolumeMeasure_euclideanMetric_apply Z, hZh] at Hc
    exact Hc
  have hh : (volume.restrict L).map e ≤ ENNReal.ofReal (c^2) • Ω.restrict (e '' L) ∧
      Ω.restrict (e '' L) ≤ ENNReal.ofReal (c^2) • (volume.restrict L).map e := by
    constructor <;> apply Measure.le_iff.mpr <;> intro P hP
    · simpa only [Measure.smul_apply, smul_eq_mul, Measure.map_apply hm hP,
        Measure.restrict_apply hP, Measure.restrict_apply (hm hP)] using (hraw P hP).1
    · simpa only [Measure.smul_apply, smul_eq_mul, Measure.map_apply hm hP,
        Measure.restrict_apply hP, Measure.restrict_apply (hm hP)] using (hraw P hP).2
  let w := fun x => ENNReal.ofReal ((unitHeatAmplitude f x)^2)
  obtain ⟨hup',hlo'⟩ := map_withDensity_comparison_on e hm L hL.measurableSet (hei L hL hLU)
    w W hW (fun x hx => by simp only [w,W, unitHeatAmplitude,hFf x hx]) hh.1 hh.2
  change m.map e ≤ ENNReal.ofReal (c^2) • (Ω.withDensity W).restrict (e '' L) at hup'
  change (Ω.withDensity W).restrict (e '' L) ≤ ENNReal.ofReal (c^2) • m.map e at hlo'
  rw [← hvol] at hup' hlo'
  have hup : m.map e ≤ ENNReal.ofReal (c^2) • ν :=
    hup'.trans (fun P => mul_le_mul le_rfl (Measure.restrict_le_self P) bot_le bot_le)
  have hlow : ν (e '' T) ≤ ENNReal.ofReal (c^2) * m.map e (e '' T) := by
    have h := hlo' (e '' T)
    rwa [Measure.restrict_apply (hei T hT (hTL.trans hLU)),inter_eq_left.mpr (image_mono hTL)] at h
  have hae : ∀ᵐ x ∂m, x ∈ L :=
    withDensity_absolutelyContinuous _ _ |>.ae_le (ae_restrict_mem hL.measurableSet)
  have hq := cutoff_mass_of_captured_window e hm (fun x => (χ x)^2)
    (hχ.continuous.pow 2).measurable
    (ae_of_all _ fun x => sq_nonneg _) (hae.mono hχle) (e '' T) (hei T hT (hTL.trans hLU))
    (hae.mono fun x hx hy => by
      obtain ⟨z,hz,heq⟩ := hy
      have heq' := hi (hLU (hTL hz)) (hLU hx) heq
      rw [← heq', hone _ hz, one_pow])
    (sq_nonneg c) (sq_nonneg c) hup hlow
  have hmass : (∫ x, (χ x)^2 ∂m) ∈ Icc (1-η) (1+η) := by
    have hmn : 0 ≤ ∫ x, (χ x)^2 ∂m := integral_nonneg (fun _ => sq_nonneg _)
    constructor
    · by_contra! hd
      have h := (hcap.trans hq.1).trans
        (mul_le_mul_of_nonneg_right heq hmn)
      have hh := mul_lt_mul_of_pos_left hd (show 0 < 1+η/2 by linarith [hη.1])
      dsimp only [β] at h
      nlinarith [sq_nonneg η]
    · linarith only [hq.2,heq,hη.1]
  refine H j s t hst hwait (by dsimp [β] at hlag; linarith [hη.1]) p f χ
    (hf.of_le (by norm_num)) hχ L hL hs e hm hFf ?_ hχle ?_ ?_ hmass
  · exact hup.trans (fun P =>
      mul_le_mul (ENNReal.ofReal_le_ofReal (by linarith [hη.1])) (le_refl (ν P)) bot_le bot_le)
  · intro x hx
    exact (hcut x hx).trans (sq_le_sq' (by linarith [hη.1]) (by dsimp [β]; linarith [hη.1]))
  · intro x hx
    have hd := fderiv_sq_le_chart_normGradSq G e F f (hfeq x hx)
      ((he ⟨x,hLU hx⟩).mdifferentiableAt (by simp)) (hF.mdifferentiableAt (by simp)) hc.le
      (fun v => (hgeom x hx v).2)
    have hG (y : S.Space) : normGradSqFun G F y = ((t : ℝ)-s) * normGradSqFun (g s) F y := by
      rw [normGradSqFun_scaleMetric,inv_inv]
    rw [hG] at hd
    exact hd.trans (mul_le_mul_of_nonneg_right (by dsimp [c,β]; linarith [hη.1])
      (mul_nonneg (sub_nonneg.mpr hst.le) (normGradSqFun_nonneg _ _ _)))

end BryantBlueprint.PhysicalSourceSlabs

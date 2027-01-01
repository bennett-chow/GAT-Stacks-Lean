/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NashWeakChart
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernelBounds
import RicciFlow.Analysis.Heat.Evolving.CompactFiniteRemainder

/-! # The fixed intrinsic heat row in a possibly incomplete regular chart -/
noncomputable section
open Set Filter MeasureTheory Topology Manifold Bamler Bamler.MetricFlow
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff ENNReal NNReal Topology
namespace BryantBlueprint

attribute [local instance] borelOf

/-- Fixed terminal pole conditions on an earlier-time local heat density.
The mass in the chart may be strictly smaller than the full past probability. -/
structure LocalAdjointRow {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N] [T2Space N] [SigmaCompactSpace N]
    (g : ℝ → SmoothRiemannianMetric J N) (a T : ℝ) (p : N) (v : ℝ → N → ℝ) : Prop where
  smooth : KernelSmoothOn (I := J) (fun _ _ y r => v r y) a T
  adjoint : ∀ r ∈ Ioo a T, ∀ y, HasDerivAt (fun s => v s y)
    (-sliceLaplacian g r (v r) y - volumeRateWithin g a T r y * v r y) r
  mass : ∀ r ∈ Ico a T, Integrable (v r) (riemannianVolumeMeasure J N (g r)) ∧
    (∀ y, 0 ≤ v r y) ∧ (∫ y, v r y ∂riemannianVolumeMeasure J N (g r)) ≤ 1
  terminal : ∀ f : N → ℝ, ContMDiff J 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f →
    Tendsto (fun r => ∫ y, v r y * f y ∂riemannianVolumeMeasure J N (g r))
      (𝓝[Ico a T] T) (𝓝 (f p))

universe u
variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- The intrinsic row of every regular-chart pole satisfies all the local
Duhamel hypotheses on a chart slab ending at that pole. -/
theorem localAdjointRow_regularPartHeatKernel {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (hI : I.OrdConnected) (hl : ∀ t ∈ I, ∃ r ∈ I, r < t) (φ : F.RegularChart)
    (p : φ.Carrier) (T : φ.times) {a : ℝ} (ha : a < T) (hi : Ico a (T : ℝ) ⊆ φ.openTimes) :
    LocalAdjointRow φ.metric a T p
      (φ.chartValue (F.regularPartHeatKernel (φ.toSpaceTime (p,T)))) := by
  classical
  have := borelSpace_borelOf φ.Carrier
  let x := φ.toSpaceTime (p,T)
  let v := φ.chartValue (F.regularPartHeatKernel x)
  let U : Set ℝ := {s | s ∈ φ.openTimes ∧ s < x.time}
  have ho : IsOpen U := isOpen_openTimes_inter_Iio hI hl φ _ x.time.property
  have hU (r) (hr : r ∈ Ico a (T : ℝ)) : r ∈ U := ⟨hi hr,hr.2⟩
  constructor
  · intro q hq
    let W : Set ((ℝ × φ.Carrier) × (ℝ × φ.Carrier)) := Prod.snd ⁻¹' (U ×ˢ (univ : Set φ.Carrier))
    have hw : q ∈ W := ⟨hU _ ⟨hq.1,hq.2.1.trans_le hq.2.2⟩,mem_univ _⟩
    refine ⟨W,((ho.prod isOpen_univ).preimage continuous_snd).mem_nhds hw,
      fun q => v q.2.1 q.2.2,?_,fun _ _ => rfl⟩
    exact (contMDiffOn_regularPartHeatKernel hI hl φ x).comp contMDiff_snd.contMDiffOn
      (fun _ h => h)
  · intro r hr y
    let d' := (r + T)/2
    have hrd' : r < d' := by dsimp [d']; linarith [hr.2]
    have hd'T : d' < (T : ℝ) := by dsimp [d']; linarith [hr.2]
    have hh := (isConjugateHeatOn_regularPartHeatKernel hI hl φ x (hi ⟨le_rfl,ha⟩)
      (hi ⟨hr.1.le.trans hrd'.le,hd'T⟩) hd'T (hr.1.trans hrd').le).equation r ⟨hr.1,hrd'⟩ y
    rw [volumeRateWithin_eq_half_traceTimeDerivMetric φ.metric hr]
    exact hh
  · intro r hr
    have hk := φ.mem_kernelTimes_of_mem_nhdsWithin hI (hi hr).2 (φ.times_subset (hi hr).1)
      x.time.property hr.2
    have he : v r = φ.kernelDensity x r := funext
      (chartValue_regularPartHeatKernel hI hl φ x (hi hr) hr.2)
    have hc : Continuous (v r) := he ▸ φ.continuous_kernelDensity x hk
    have hn (y) : 0 ≤ v r y := he ▸ φ.kernelDensity_nonneg x hk y
    have hmass := φ.lintegral_chartValue_regularPartHeatKernel_le_one hI hl x (hi hr) hr.2
    have hf : Integrable (v r) (riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric r)) :=
      ⟨hc.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (Eventually.of_forall hn)).2
        (hmass.trans_lt ENNReal.one_lt_top)⟩
    refine ⟨hf,hn,?_⟩
    apply (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp
    rw [ofReal_integral_eq_lintegral_ofReal hf (Eventually.of_forall hn),ENNReal.ofReal_one]
    exact hmass
  · intro f hf hc
    obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hf.continuous
    let r (s : ℝ) : φ.times :=
      if h : s ∈ Ico a (T : ℝ) then ⟨s,(hi h).1⟩ else ⟨a,(hi ⟨le_rfl,ha⟩).1⟩
    have hr (s) : (r s : ℝ) ∈ Ico a (T : ℝ) := by
      dsimp only [r]
      split <;> rename_i h
      · exact h
      · exact ⟨le_rfl,ha⟩
    have he : (fun s => (r s : ℝ)) =ᶠ[𝓝[Ico a (T : ℝ)] (T : ℝ)] id := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      simp only [r,dite_eq_left hs,id_eq]
    have ht := tendsto_regularChart_heat_test hF hI hl φ p T r (fun s => hi (hr s))
      (fun s => (hr s).2) (tendsto_id.mono_left nhdsWithin_le_nhds |>.congr' he.symm)
      f hf.continuous (fun y => hC y)
    exact ht.congr' (he.mono fun s hs => by simp only [hs,id_eq])

end BryantBlueprint

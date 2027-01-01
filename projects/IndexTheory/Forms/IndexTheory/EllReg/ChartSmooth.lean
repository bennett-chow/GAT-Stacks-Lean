import IndexTheory.EllReg.ParamIntegral
import DifferentialGeometry.Analysis.Integration.Measure.ChartIntegral
import DifferentialGeometry.Analysis.Integration.Measure.LocalRestriction
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Smoothness of integrals against an integrable weight on a manifold

`contMDiffOn_setIntegral_mul`: if `w` is integrable on a compact set `K₀` inside a chart domain and
`G z x` is `Cⁿ` jointly in a manifold parameter `z` and the point `x` near `K₀`, then
`z ↦ ∫_{K₀} G z x · w x dvol` is `Cⁿ`. The integral is moved to the chart, where Mathlib's
convolution-with-parameter lemma applies (`contMDiffOn_integral_smul`).
-/

noncomputable section

open Bundle Manifold Set Filter Topology MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff

namespace IndexTheory

namespace EllReg

section Chart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M]

private local instance csMeasE : MeasurableSpace E := borel E
private local instance csBorelE : BorelSpace E := ⟨rfl⟩
private local instance csMeasM : MeasurableSpace M := borel M
private local instance csBorelM : BorelSpace M := ⟨rfl⟩

/-- **Integrals against an integrable weight are smooth in a manifold parameter.** -/
theorem contMDiffOn_setIntegral_mul {n : ℕ∞}
    {EZ : Type*} [NormedAddCommGroup EZ] [NormedSpace ℝ EZ]
    {HZ : Type*} [TopologicalSpace HZ] {IZ : ModelWithCorners ℝ EZ HZ} [IZ.Boundaryless]
    {Z : Type*} [TopologicalSpace Z] [ChartedSpace HZ Z] [IsManifold IZ n Z]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (c : M) {K₀ : Set M} (hK₀ : IsCompact K₀)
    {W : Set M} (hW : IsOpen W) (hK₀W : K₀ ⊆ W) (hWs : W ⊆ (chartAt E c).source)
    {w : M → ℝ} (hw : Integrable w ((riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g).restrict K₀))
    {G : Z → M → ℝ} {O : Set Z} (hO : IsOpen O)
    (hG : ContMDiffOn (IZ.prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) n (fun q : Z × M => G q.1 q.2) (O ×ˢ W)) :
    ContMDiffOn IZ 𝓘(ℝ, ℝ) n (fun z => ∫ x in K₀, G z x * w x
      ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g) O := by
  let μ := riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g
  let κ := extChartAt 𝓘(ℝ, E) c
  have hsrc : κ.source = (chartAt E c).source := extChartAt_source (I := 𝓘(ℝ, E)) c
  have hK₀s : K₀ ⊆ κ.source := hsrc ▸ hK₀W.trans hWs
  let Ω : Set E := κ.target ∩ κ.symm ⁻¹' W
  have hΩ : IsOpen Ω := (continuousOn_extChartAt_symm c).isOpen_inter_preimage
    (isOpen_extChartAt_target c) hW
  have hK' : IsCompact (κ '' K₀) := hK₀.image_of_continuousOn
    ((continuousOn_extChartAt c).mono hK₀s)
  have hK'Ω : κ '' K₀ ⊆ Ω := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨κ.map_source (hK₀s hx), by
      simp only [mem_preimage]; rw [κ.left_inv (hK₀s hx)]; exact hK₀W hx⟩
  obtain ⟨L, hL, hK'L, hLΩ⟩ := exists_compact_between hK' hΩ hK'Ω
  obtain ⟨ζ', hζ1, hζ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, E)
    (n := (⊤ : ℕ∞)) hK'.isClosed hK'L
  let ζ : E → ℝ := ζ'
  have hζ : ContDiff ℝ ∞ ζ := contMDiff_iff_contDiff.mp ζ'.contMDiff
  have hζL : ∀ y ∉ L, ζ y = 0 := hζ0
  have hζK : ∀ y ∈ κ '' K₀, ζ y = 1 := fun y hy => (eventually_nhdsSet_iff_forall.mp hζ1) y hy |>.self_of_nhds
  -- the chart measure
  let ν : Measure E := ((modelHaar (E := E)).restrict κ.target).withDensity
    (fun y => ENNReal.ofReal (chartDensity g c (κ.symm y)))
  have hloc : chartLocalMeasure (I := 𝓘(ℝ, E)) g c = Measure.map κ.symm ν :=
    chartLocalMeasure_def g c
  have hκm : AEMeasurable κ.symm ν :=
    ((continuousOn_extChartAt_symm c).aemeasurable (isOpen_extChartAt_target c).measurableSet).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hrestr : μ.restrict K₀ = (chartLocalMeasure (I := 𝓘(ℝ, E)) g c).restrict K₀ :=
    riemannianVolumeMeasure_restrict_eq_chartLocalMeasure_restrict g c hK₀ (hK₀W.trans hWs)
  have hae_t : ∀ᵐ y ∂ν, y ∈ κ.target :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem
      (isOpen_extChartAt_target c).measurableSet)
  -- the weight in the chart
  let wt : E → ℝ := fun y => K₀.indicator w (κ.symm y)
  have hwI : Integrable (K₀.indicator w) (chartLocalMeasure (I := 𝓘(ℝ, E)) g c) := by
    rw [integrable_indicator_iff hK₀.measurableSet, IntegrableOn, ← hrestr]
    exact hw
  have hwt : Integrable wt ν := by
    have h := (integrable_map_measure (hloc ▸ hwI.aestronglyMeasurable) hκm).mp (hloc ▸ hwI)
    exact h
  -- the integrand in the chart
  let h : Z → E → ℝ := fun z y => ζ y * G z (κ.symm y)
  have hhk : ∀ z ∈ O, ∀ y ∉ L, h z y = 0 := fun z _ y hy => by simp only [h, hζL y hy, zero_mul]
  have hh : ContMDiffOn (IZ.prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) n ↿h (O ×ˢ univ) := by
    intro q hq
    apply ContMDiffAt.contMDiffWithinAt
    by_cases hyL : q.2 ∈ L
    · have hyΩ := hLΩ hyL
      have hsymm : ContMDiffAt (IZ.prod 𝓘(ℝ, E)) (IZ.prod 𝓘(ℝ, E)) n
          (fun q : Z × E => (q.1, κ.symm q.2)) q := by
        refine contMDiffAt_fst.prodMk ?_
        have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) n κ.symm q.2 :=
          ((contMDiffOn_extChartAt_symm (n := ∞) c).contMDiffAt
            ((isOpen_extChartAt_target c).mem_nhds hyΩ.1)).of_le (WithTop.coe_le_coe.mpr le_top)
        exact h1.comp q contMDiffAt_snd
      have hGq : ContMDiffAt (IZ.prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) n (fun q : Z × M => G q.1 q.2)
          (q.1, κ.symm q.2) :=
        hG.contMDiffAt ((hO.prod hW).mem_nhds ⟨hq.1, hyΩ.2⟩)
      have hcomp := hGq.comp q hsymm
      have hζq : ContMDiffAt (IZ.prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) n (fun q : Z × E => ζ q.2) q :=
        ((hζ.of_le (WithTop.coe_le_coe.mpr le_top)).contMDiff.comp contMDiff_snd) q
      exact hζq.mul hcomp
    · have hev : ↿h =ᶠ[𝓝 q] fun _ => 0 := by
        filter_upwards [continuous_snd.continuousAt.eventually
          (hL.isClosed.isOpen_compl.mem_nhds hyL)] with q' hq'
        show ζ q'.2 * G q'.1 (κ.symm q'.2) = 0
        rw [hζL q'.2 hq', zero_mul]
      exact contMDiffAt_const.congr_of_eventuallyEq hev
  have hint := contMDiffOn_integral_smul (μ := ν) hwt.locallyIntegrable hO hL hhk hh
  refine hint.congr (fun z hz => ?_)
  -- identify the integrals
  have hGK : ContinuousOn (G z) W := by
    have h1 := hG.continuousOn
    have h2 := h1.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x (hx : x ∈ W) => (⟨hz, hx⟩ : (z, x) ∈ O ×ˢ W))
    exact h2
  have hGw : AEStronglyMeasurable (fun x => G z x * w x)
      ((chartLocalMeasure (I := 𝓘(ℝ, E)) g c).restrict K₀) := by
    rw [← hrestr]
    exact ((hGK.mono hK₀W).aestronglyMeasurable hK₀.measurableSet).mul hw.aestronglyMeasurable
  have hind : AEStronglyMeasurable (K₀.indicator fun x => G z x * w x)
      (Measure.map κ.symm ν) := by
    rw [← hloc, aestronglyMeasurable_indicator_iff hK₀.measurableSet]
    exact hGw
  calc ∫ x in K₀, G z x * w x ∂μ
      = ∫ x in K₀, G z x * w x ∂(chartLocalMeasure (I := 𝓘(ℝ, E)) g c) := by rw [hrestr]
    _ = ∫ x, K₀.indicator (fun x => G z x * w x) x ∂(Measure.map κ.symm ν) := by
        rw [integral_indicator hK₀.measurableSet, hloc]
    _ = ∫ y, K₀.indicator (fun x => G z x * w x) (κ.symm y) ∂ν := integral_map hκm hind
    _ = ∫ y, wt y • h z y ∂ν := by
        refine integral_congr_ae ?_
        filter_upwards [hae_t] with y hy
        by_cases hyK : κ.symm y ∈ K₀
        · have hζy : ζ y = 1 := by
            refine hζK y ⟨κ.symm y, hyK, ?_⟩
            exact κ.right_inv hy
          simp only [wt, h, indicator_of_mem hyK, hζy, smul_eq_mul, one_mul]
          ring
        · simp only [wt, h, indicator_of_notMem hyK, smul_eq_mul, zero_mul]

end Chart

end EllReg

end IndexTheory

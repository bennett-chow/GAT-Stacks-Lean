/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorShiftedMoment
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorSuperlevelCapture
import RicciFlow.MeasureTheory.MovingMeasureFatou

/-! # First moment of the genuine limit heat potential -/
noncomputable section
open Set Filter MeasureTheory Function Bamler Manifold DifferentialGeometry
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence Bamler.SmoothFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Topology ENNReal NNReal Manifold
universe u
namespace BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact nonzero
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
  {t : ℝ} {G : MetricFlow.{u} (Iic (0 : ℝ))} {ν : G.ConjugateHeatFlow}
  {E : InteriorTangentSequence B t (ofConjugateHeatFlowSupport ν)}
  {p : (ofConjugateHeatFlowSupport ν).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩}
  (A : E.ZoomAtlas p)


local notation "P" => ofConjugateHeatFlowSupport ν

/-- The actual limiting probability has shifted first potential moment bounded by the
original Nash normalization. The limit observable can be any measurable representative
of the potential on the full-measure regular part. -/
theorem ZoomAtlas.ae_shifted_potential_moment (hH : (P).flow.IsHConcentrated (bamlerHn 4)) :
    ∀ᵐ s : ℝ, ∀ (hs : s < 0) (b : ℝ)
    (ψ : (P).flow.Slice ⟨s,hs.le⟩ → ℝ), Measurable ψ → (∀ x, 0 ≤ ψ x) →
    (∀ (i : A.chartIndex) (hi : s ∈ interior (A.chart i).lim.times) x,
      ψ ((A.chart i).lim.slice ⟨s,interior_subset hi⟩ x) = A.potential i s x + b) →
    (∀ᶠ i in atTop, ∀ y : S.Space, -b ≤ kernelPotential (E.slabSolution i).base.metric
      (E.zoomKernel i) s 0 (E.point i).val y) →
    ∫⁻ x, ENNReal.ofReal (ψ x) ∂((P).conjugate.probability ⟨s,hs.le⟩).toMeasure ≤
      ENNReal.ofReal (E.entropy + 2 + b) := by
  classical
  obtain ⟨ρ,hρ,Z,_,_,_,hnull,_,_,hwise⟩ :=
    A.setting.converges.exists_subsequence_timewise (A.setting.ordConnected none)
  filter_upwards [A.ae_full_interior_chart_domain hH,measure_eq_zero_iff_ae_notMem.mp hnull]
    with s hfull hz
  intro hs b ψ hm hp hc hb
  let Ω := ((P).conjugate.probability ⟨s,hs.le⟩).toMeasure
  let idx := A.index ∘ ρ
  let m := fun n => E.physicalKernelMeasure (idx n) s
  let f := fun n => kernelPotential (E.slabSolution (idx n)).base.metric (E.zoomKernel (idx n))
    s 0 (E.point (idx n)).val
  let g := fun n y => f n y + b
  have ht : Tendsto idx atTop atTop := A.strictMono.tendsto_atTop.comp hρ.tendsto_atTop
  have he := (E.tendsto_physical_shiftedMoment hs hb).comp ht
  change Tendsto (fun n => ∫⁻ y, ENNReal.ofReal (g n y) ∂m n) atTop
    (𝓝 (ENNReal.ofReal (E.entropy + 2 + b))) at he
  rw [← he.liminf_eq]
  apply Ω.lintegral_le_liminf_of_superlevel m ψ g (Eventually.of_forall hp) hm.aemeasurable
  · filter_upwards [ht.eventually hb,ht.eventually (E.eventually_subset_window s 0
      (fun _ h => h.2))] with n hn hw
    have hf : Continuous (f n) := (kernelPotential_contMDiff (E.slab_kernel (idx n) s 0 hs hw)
      le_rfl hs le_rfl _).continuous
    refine ⟨Eventually.of_forall fun y => ?_, (hf.add continuous_const).measurable.aemeasurable⟩
    change 0 ≤ f n y + b
    linarith only [show -b ≤ f n y from hn y]
  · intro a _ q hq
    let V := {x | a < ψ x}
    have hV : MeasurableSet V := measurableSet_lt measurable_const hm
    have hset : A.interiorChartDomain ⟨s,hs.le⟩ ∩ V =ᵐ[Ω] V := by
      filter_upwards [hfull hs.le hs] with x hx
      exact propext (and_iff_right hx)
    have hq' : (q : ℝ≥0∞) < Ω (A.interiorChartDomain ⟨s,hs.le⟩ ∩ V) :=
      (measure_congr hset).symm ▸ hq
    have h := A.eventually_superlevel_mass hs hρ (hwise s ⟨hs.le,hz⟩) V hV q hq' (a := a-b)
      (fun i hi x hx => by
        change a < ψ _ at hx
        rw [hc i hi x] at hx
        linarith)
    filter_upwards [h] with n hn
    apply hn.trans (measure_mono ?_)
    intro y hy
    change a-b < f n y at hy
    change a < f n y + b
    linarith

end BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence

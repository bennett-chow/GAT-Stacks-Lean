/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorExceptionalVolume
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalCoordinateImage
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! # Original closed-flow side and top images of omitted bounded-height points -/
noncomputable section
open Set Filter MeasureTheory Bamler Manifold DifferentialGeometry
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Structure RicciFlow.Bamler.Entropy
open scoped Topology ENNReal NNReal Manifold ContDiff
universe u
namespace BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact nonzero
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
  {t : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))} (E : InteriorTangentSequence B t Q)

private theorem measurable_image_open_inter_closed {M Y : Type*} [TopologicalSpace M]
    [TopologicalSpace.MetrizableSpace M] [CompactSpace M] [TopologicalSpace Y]
    [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] {q : M → Y} (hq : Continuous q)
    {U V : Set M} (hU : IsOpen U) (hV : IsClosed V) : MeasurableSet (q '' (U ∩ V)) := by
  let : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  obtain ⟨C,hC,_,hCU,_⟩ := hU.exists_iUnion_isClosed
  rw [← hCU,iUnion_inter,image_iUnion]
  apply MeasurableSet.iUnion
  intro n
  exact (((hC n).inter hV).isCompact.image hq).isClosed.measurableSet

/-- With any closed physical mark and any smooth uniformly Lipschitz coordinates,
the original flow bounds the two exceptional image volumes by the unmarked conjugate
mass and its square root. The constant works for all choices at each retained stage. -/
theorem eventually_omitted_coordinate_images {s : ℝ} (hs : s < 0) (b : ℝ) (K L : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop,
      let g := (E.slabSolution i).base.metric
      let f := kernelPotential g (E.zoomKernel i) s 0 (E.point i).val
      let ν := conjugateKernelMeasure g (E.zoomKernel i) 0 (E.point i).val s
      ∀ (Z : S.Space → Euc 3) (w : S.Space → ℝ), Continuous Z →
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ w →
        (∀ x y, edist (Z x) (Z y) ≤ K * riemannianEDistOf (g s) x y) →
        (∀ x y, edist (w x) (w y) ≤ L * riemannianEDistOf (g s) x y) →
        ∀ P : Set S.Space, IsClosed P →
        let D := Pᶜ ∩ f ⁻¹' Iic b
        let U := (fun x => (Z x,w x)) '' D
        let V := (fun x => (Z x,f x)) '' D
        MeasurableSet U ∧ MeasurableSet V ∧
          (volume.prod volume) U ≤ (K : ℝ≥0∞)^3 * ((L:ℝ≥0∞) * ENNReal.ofReal (C * ν.real Pᶜ)) ∧
          (volume.prod volume) V ≤ (K : ℝ≥0∞)^3 * ENNReal.ofReal (C * Real.sqrt (ν.real Pᶜ)) := by
  obtain ⟨C,hC,hVol⟩ := E.eventually_volume_gradient_sublevel_bound hs b
  refine ⟨C,hC,?_⟩
  filter_upwards [hVol,E.eventually_subset_window s 0 (fun _ h => h.2)] with i hi hwindow
  let g := (E.slabSolution i).base.metric
  let f := kernelPotential g (E.zoomKernel i) s 0 (E.point i).val
  let ν := conjugateKernelMeasure g (E.zoomKernel i) 0 (E.point i).val s
  let W := riemannianVolumeMeasure (𝓡 4) S.Space (g s)
  let : IsFiniteMeasure W := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g s)
  let : TopologicalSpace.MetrizableSpace S.Space := Manifold.metrizableSpace (𝓡 4) S.Space
  have hk := E.slab_kernel i s 0 hs hwindow
  let : IsProbabilityMeasure ν := hk.isProbabilityMeasure_conjugate le_rfl hs.le le_rfl _
  have hf := kernelPotential_contMDiff hk le_rfl hs le_rfl (E.point i).val
  dsimp only
  intro Z w hZ hw hZLip hwLip P hP
  let D := Pᶜ ∩ f ⁻¹' Iic b
  have hcl : IsClosed (f ⁻¹' Iic b) := isClosed_Iic.preimage hf.continuous
  have hD : MeasurableSet D := hP.measurableSet.compl.inter hcl.measurableSet
  have hside := measurable_image_open_inter_closed (hZ.prodMk hw.continuous) hP.isOpen_compl hcl
  have htop := measurable_image_open_inter_closed (hZ.prodMk hf.continuous) hP.isOpen_compl hcl
  have hsub := hi D hD (fun _ hx => hx.2)
  have hm : ν.real D ≤ ν.real Pᶜ := measureReal_mono inter_subset_left
  have hside' := SphericalEnd.physical_coordinate_image_le_volume (g s) Z hZLip w hw hwLip
    hD hside
  have htop' := SphericalEnd.physical_height_image_le_coarea (g s) Z hZLip f hf hD htop
  refine ⟨hside,htop,hside'.trans (mul_le_mul_right (mul_le_mul_right ?_ _) _),
    htop'.trans (mul_le_mul_right ?_ _)⟩
  · change W D ≤ ENNReal.ofReal (C * ν.real Pᶜ)
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (hsub.1.trans (mul_le_mul_of_nonneg_left hm hC))
  · let u := fun x => Real.sqrt (normGradSqFun (g s) f x)
    have hcont : Continuous u := (normGradSqFun_continuous (g s) hf).sqrt
    have hint : IntegrableOn u D W :=
      (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace u)).integrableOn
    change (∫⁻ x in D, ENNReal.ofReal (u x) ∂W) ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ => Real.sqrt_nonneg _)]
    exact ENNReal.ofReal_le_ofReal
      (hsub.2.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hm) hC))

end BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence

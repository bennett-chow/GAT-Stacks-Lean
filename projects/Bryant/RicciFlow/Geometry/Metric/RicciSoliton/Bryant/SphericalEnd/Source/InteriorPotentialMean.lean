/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorZoomEnergy
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorZoomNash
import RicciFlow.Bamler.Entropy.KernelPotentialLower

/-! # Lower bounds and the normalization of the genuine physical potentials -/
noncomputable section
open Set Filter MeasureTheory Bamler Manifold DifferentialGeometry
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Structure RicciFlow.Bamler.Entropy
open RicciFlow.Bamler.HeatKernelBootstrap
open scoped Topology ENNReal NNReal Manifold
universe u
namespace BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact nonzero
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
  {t : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))} (E : InteriorTangentSequence B t Q)

/-- The pointed Nash entropy gives the exact limiting first potential moment. -/
theorem tendsto_physical_potential_mean {s : ℝ} (hs : s < 0) :
    Tendsto (fun i => let g := (E.slabSolution i).base.metric
      let K := E.zoomKernel i
      let p := (E.point i).val
      ∫ x, kernelPotential g K s 0 p x ∂conjugateKernelMeasure g K 0 p s)
      atTop (𝓝 (E.entropy + 2)) := by
  have hN := (E.slab_nash_tendsto (neg_pos.mpr hs)).add_const 2
  simp only [neg_neg] at hN
  apply hN.congr'
  filter_upwards [E.eventually_subset_window s 0 (fun _ h => h.2)] with i hw
  let g := (E.slabSolution i).base.metric
  let K := E.zoomKernel i
  let p := (E.point i).val
  change pointedNashEntropy g K s 0 p + 2 =
    ∫ x, kernelPotential g K s 0 p x ∂conjugateKernelMeasure g K 0 p s
  have h := pointedNashEntropy_eq_integral_potential (E.slab_kernel i s 0 hs hw) le_rfl hs le_rfl p
  change pointedNashEntropy g K s 0 p =
    (∫ x, kernelPotential g K s 0 p x ∂conjugateKernelMeasure g K 0 p s) - _ at h
  simp only [finrank_euclideanSpace_fin,Nat.cast_ofNat] at h
  linarith only [h]

/-- At a fixed negative time, the actual compact-stage potentials share a global lower
bound. It follows from the accumulated Nash bound and the scalar bound on an almost
selfsimilar time band via Bamler's entropy-normalized heat kernel upper estimate. -/
theorem exists_eventual_physical_potential_lower {s : ℝ} (hs : s < 0) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ᶠ i in atTop, ∀ y : S.Space,
      -b ≤ kernelPotential (E.slabSolution i).base.metric
        (E.zoomKernel i) s 0 (E.point i).val y := by
  let r := Real.sqrt (-s)
  have hr : 0 < r := Real.sqrt_pos.mpr (neg_pos.mpr hs)
  have hr₂ : r^2 = -s := Real.sq_sqrt (neg_nonneg.mpr hs.le)
  have hε : (1/2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hb : s ∈ Icc (splittingStart 0 (1/2) r) (splittingEnd 0 (1/2) r) := by
    change s ∈ Icc (0 - (1/2 : ℝ)⁻¹*r^2) (0 - (1/2)*r^2)
    rw [hr₂]
    constructor <;> norm_num <;> linarith
  obtain ⟨a,ha⟩ := E.exists_slab_entropy_floor
  let b := max 0 (-a + Real.log (kernelBound 4 (1/2)) + 4 / 2 * Real.log (4 * Real.pi))
  refine ⟨b,le_max_left _ _,?_⟩
  filter_upwards [E.eventually_zoom_isAlmostSelfsimilar hε hr,
    E.eventually_subset_window s 0 (fun _ h => h.2)] with i hi hw
  have hreg : Ioo s 0 ⊆ (E.interval i).regular := fun v hv =>
    ⟨(hw (left_mem_Icc.mpr hs.le)).1.trans hv.1,hv.2⟩
  let : PathConnectedSpace S.Space := S.pathConnectedSpace (R.time 0) (R.pole 0)
  have hS := (E.slab_ricci i).isSolutionOn_of_ordConnected ordConnected_Ioc hs hw
  have hdef : -(-(1/2 : ℝ) * r⁻¹^2) * (0 - s) ≤ 1/2 := by
    rw [zero_sub,← hr₂,inv_pow]
    field_simp [hr.ne']
    linarith
  intro y
  have hlow := kernelPotential_ge_neg_entropy_bound (E.slabSolution i) hS
      (E.slab_kernel i s 0 hs hw)
      (metricFamilyLocallySmoothOn_of_locallySmoothOn (E.slab_ricci i).metric_local_extension hw)
      hreg hw le_rfl hs le_rfl (by simp) _ (hi.scalar_lower s hb) _ (by norm_num) hdef
      (E.point i).val (Y := -a) (by
        rw [neg_neg]
        exact ha i s (hw (left_mem_Icc.mpr hs.le)) 0 (E.greatest i).1 hs _) y
  simp only [finrank_euclideanSpace_fin,Nat.cast_ofNat] at hlow
  exact hlow

end BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence

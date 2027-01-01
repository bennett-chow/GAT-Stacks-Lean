/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorZoomSlabs
import RicciFlow.Bamler.Entropy.KernelPotentialGradientEnergy

/-! # The uniform weighted gradient bound on the original zoomed Ricci flows -/
noncomputable section
open Set Filter MeasureTheory Bamler Manifold DifferentialGeometry
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Structure RicciFlow.Bamler.Entropy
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

/-- At each negative time, the weighted squared gradient of the genuine compact-flow
logarithmic heat density has asymptotic upper bound two in units of the heat lag. -/
theorem eventually_potential_gradient_energy_le {s ε : ℝ} (hs : s < 0) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ i in atTop, let g := (E.slabSolution i).base.metric
      let K := E.zoomKernel i
      let p := (E.point i).val
      (-s) * (∫ y, normGradSqFun (g s) (kernelPotential g K s 0 p) y
        ∂conjugateKernelMeasure g K 0 p s) ≤ 2 + ε := by
  let r := Real.sqrt (-s)
  have hr : 0 < r := Real.sqrt_pos.mpr (neg_pos.mpr hs)
  have hr₂ : r^2 = -s := Real.sq_sqrt (neg_nonneg.mpr hs.le)
  have hband : s ∈ Icc (splittingStart 0 ε r) (splittingEnd 0 ε r) := by
    have hi : 1 ≤ ε⁻¹ := (one_le_inv₀ hε.1).mpr hε.2.le
    constructor
    · change 0 - ε⁻¹ * r^2 ≤ s
      nlinarith only [hr₂,mul_le_mul_of_nonneg_right hi (sq_nonneg r)]
    · change s ≤ 0 - ε * r^2
      nlinarith only [hr₂,mul_le_mul_of_nonneg_right hε.2.le (sq_nonneg r)]
  filter_upwards [E.eventually_zoom_isAlmostSelfsimilar hε hr,
    E.eventually_subset_window s 0 (fun _ h => h.2)] with i hi hw
  let J := E.interval i
  let g := (E.slabSolution i).base.metric
  let K := E.zoomKernel i
  let p := (E.point i).val
  have hreg : Ioo s 0 ⊆ J.regular := by
    intro v hv
    exact ⟨(hw (left_mem_Icc.mpr hs.le)).1.trans hv.1,hv.2⟩
  have hS := (E.slab_ricci i).isSolutionOn_of_ordConnected ordConnected_Ioc hs hw
  have hh := kernelPotential_gradient_energy_le (E.slabSolution i) hS (E.slab_kernel i s 0 hs hw)
    (metricFamilyLocallySmoothOn_of_locallySmoothOn (E.slab_ricci i).metric_local_extension hw)
    le_rfl hs le_rfl hreg hw p (hi.scalar_lower s hband)
  simp only [finrank_euclideanSpace_fin, Nat.cast_ofNat, zero_sub, inv_pow, hr₂] at hh
  have h := mul_le_mul_of_nonneg_left hh (neg_nonneg.mpr hs.le)
  refine h.trans_eq ?_
  field_simp [hs.ne]
  ring

end BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence

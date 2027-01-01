/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorZoomEnergy
import RicciFlow.Bamler.Entropy.KernelWeightedMeasure
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.PotentialSublevelMeasure
import RicciFlow.MeasureTheory.Integral.SqrtProducts

/-! # Control of omitted physical volume and gradient integrals at bounded potential -/
noncomputable section
open Set Filter MeasureTheory Bamler Manifold DifferentialGeometry
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Entropy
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

/-- On any physical subset at bounded potential, small conjugate probability controls
both its ordinary volume and the ordinary-volume integral of the potential gradient.
The constants are independent of the set and of the compact approximation. -/
theorem eventually_volume_gradient_sublevel_bound {s : ℝ} (hs : s < 0) (b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop,
      let g := (E.slabSolution i).base.metric
      let K := E.zoomKernel i
      let p := (E.point i).val
      let f := kernelPotential g K s 0 p
      let ν := conjugateKernelMeasure g K 0 p s
      let V := riemannianVolumeMeasure (𝓡 4) S.Space (g s)
      ∀ D : Set S.Space, MeasurableSet D → (∀ x ∈ D, f x ≤ b) →
        V.real D ≤ C * ν.real D ∧
        (∫ x in D, Real.sqrt (normGradSqFun (g s) f x) ∂V) ≤ C * Real.sqrt (ν.real D) := by
  let c := Real.exp b / perelmanDensityPrefactor 4 (-s)
  let d := Real.sqrt ((2+1/2)/(-s))
  have hc : 0 ≤ c := div_nonneg (Real.exp_pos _).le (prefactor_pos _ (neg_pos.mpr hs)).le
  let C := max c (c * d)
  refine ⟨C,hc.trans (le_max_left _ _),?_⟩
  filter_upwards [E.eventually_potential_gradient_energy_le hs (ε := 1/2) (by norm_num),
    E.eventually_subset_window s 0 (fun _ h => h.2)] with i hi hw
  let g := (E.slabSolution i).base.metric
  let K := E.zoomKernel i
  let p := (E.point i).val
  let f := kernelPotential g K s 0 p
  let ν := conjugateKernelMeasure g K 0 p s
  let V := riemannianVolumeMeasure (𝓡 4) S.Space (g s)
  let U := normGradSqFun (g s) f
  have hK := E.slab_kernel i s 0 hs hw
  let : IsProbabilityMeasure ν := hK.isProbabilityMeasure_conjugate le_rfl hs.le le_rfl p
  have hf := kernelPotential_contMDiff hK le_rfl hs le_rfl p
  have hE : ν = perelmanWeightedMeasure V 4 (-s) f := by
    simpa only [finrank_euclideanSpace_fin,zero_sub] using
      conjugateKernelMeasure_eq_perelmanWeightedMeasure hK le_rfl hs le_rfl p
  have hu : Continuous U := normGradSqFun_continuous (g s) hf
  have hU : Integrable U ν :=
    hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hU₀ : ∀ x, 0 ≤ U x := normGradSqFun_nonneg _ _
  have hUI : (∫ x, U x ∂ν) ≤ (2+1/2)/(-s) := (le_div_iff₀ (neg_pos.mpr hs)).mpr
    (by rw [mul_comm]; exact hi)
  dsimp only
  intro D hD hDb
  have h1 := integrableOn_and_setIntegral_le_perelmanWeightedMeasure V 4 (neg_pos.mpr hs)
    hf.continuous.measurable hD (B := b) hDb (fun _ => zero_le_one)
    (F := fun _ => 1) (by rw [← hE]; exact (integrable_const 1).integrableOn)
  rw [← hE] at h1
  have h1' : V.real D ≤ c * ν.real D := by
    simpa only [setIntegral_const, smul_eq_mul, mul_one] using h1.2
  have hUi : Integrable (fun x => Real.sqrt (U x)) ν :=
    hu.sqrt.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2 := integrableOn_and_setIntegral_le_perelmanWeightedMeasure V 4 (neg_pos.mpr hs)
    hf.continuous.measurable hD (B := b) hDb (fun x => Real.sqrt_nonneg (U x))
    (by rw [← hE]; exact hUi.integrableOn)
  rw [← hE] at h2
  have hcs := integral_sqrt_mul_sqrt_le (μ := ν.restrict D) hU.integrableOn
    (integrable_const (1 : ℝ)) hU₀ (fun _ => zero_le_one)
  simp only [Real.sqrt_one, mul_one, setIntegral_const, smul_eq_mul] at hcs
  have hlocal := (setIntegral_le_integral hU (Eventually.of_forall hU₀) (s := D)).trans hUI
  refine ⟨h1'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) measureReal_nonneg),?_⟩
  calc
    _ ≤ c * (∫ x in D, Real.sqrt (U x) ∂ν) := h2.2
    _ ≤ c * (d * Real.sqrt (ν.real D)) := by
      apply mul_le_mul_of_nonneg_left _ hc
      exact hcs.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hlocal) (Real.sqrt_nonneg _))
    _ ≤ C * Real.sqrt (ν.real D) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)

end BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceKernelConvergence
import RicciFlow.MeasureTheory.WassersteinOne.LowerSemicontinuity
import RicciFlow.MeasureTheory.WassersteinOne.PrimalTopology
import Mathlib.MeasureTheory.Measure.DiracProba

/-! # Transfer of physical trajectory drift at two retained comparison times -/
noncomputable section
open Set MeasureTheory Filter TopologicalSpace
open MeasureTheory.ProbabilityMeasure Bamler Bamler.MetricFlow
open scoped ENNReal Topology
universe u v w
namespace RicciFlow.VolumeDichotomy

private theorem mapped_dirac_kernel_cost {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] (f : X → Y) (iso : Isometry f) (x : X)
    (μ : ProbabilityMeasure X) :
    wassersteinOnePrimal (diracProba (f x)) (μ.map f) = ∫⁻ y, edist x y ∂(μ : Measure X) := by
  rw [show diracProba (f x) = (Measure.dirac (f x)).toProbabilityMeasure from rfl,
    wassersteinOnePrimal_dirac]
  change (∫⁻ y, edist (f x) y ∂(μ : Measure X).map f) = _
  rw [lintegral_map (by fun_prop) iso.continuous.measurable]
  exact lintegral_congr (fun y => iso.edist_eq x y)

/-- At a pair of retained times, a uniform drift estimate from the actual earlier points
to the later-pole kernels passes through the prescribed comparison. The limit pole lies
in the support of the given conjugate flow. -/
theorem closed_dirac_kernel_moment_of_retained_comparison
    {ι : Type w} {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {A J : Set ℝ}
    (C : Correspondence.{u, v} F A) (μ : ∀ i, (F i).ConjugateHeatFlow)
    (φ : ℕ → ι) (j : ι) (s t : A) [SeparableSpace (C.Space s)] [CompleteSpace (C.Space s)]
    (hs : ∀ n, (s : ℝ) ∈ C.times (φ n)) (ht : ∀ n, (t : ℝ) ∈ C.times (φ n))
    (hsj : (s : ℝ) ∈ C.times j) (htj : (t : ℝ) ∈ C.times j)
    (st : s ≤ t) (hsJ : (s : ℝ) ∈ J) (htJ : (t : ℝ) ∈ J)
    (hd : Tendsto (fun n => C.fDistanceWithin (φ n) j (μ (φ n)) (μ j) J) atTop (𝓝 0))
    (x : (F j).Slice ⟨t, C.subset_domain j htj⟩)
    (hx : x ∈ ((μ j).probability ⟨t, C.subset_domain j htj⟩ : Measure _).support)
    (xn : ∀ n, (F (φ n)).Slice ⟨t, C.subset_domain (φ n) (ht n)⟩)
    (hxn : Tendsto (fun n => C.embedding (φ n) ⟨t, ht n⟩ (xn n)) atTop
      (𝓝 (C.embedding j ⟨t, htj⟩ x)))
    (y : (F j).Slice ⟨s, C.subset_domain j hsj⟩)
    (yn : ∀ n, (F (φ n)).Slice ⟨s, C.subset_domain (φ n) (hs n)⟩)
    (hyn : Tendsto (fun n => C.embedding (φ n) ⟨s, hs n⟩ (yn n)) atTop
      (𝓝 (C.embedding j ⟨s, hsj⟩ y))) (B : ℝ≥0∞)
    (bound : ∀ᶠ n in atTop, (∫⁻ z, edist (yn n) z ∂(F (φ n)).kernel
      ⟨s, C.subset_domain (φ n) (hs n)⟩ ⟨t, C.subset_domain (φ n) (ht n)⟩ st (xn n)) ≤ B) :
    (∫⁻ z, edist y z ∂(F j).kernel ⟨s, C.subset_domain j hsj⟩
      ⟨t, C.subset_domain j htj⟩ st x) ≤ B := by
  let ρn n := (F (φ n)).kernelProbability ⟨s, C.subset_domain (φ n) (hs n)⟩
    ⟨t, C.subset_domain (φ n) (ht n)⟩ st (xn n)
  let ρ := (F j).kernelProbability ⟨s, C.subset_domain j hsj⟩ ⟨t, C.subset_domain j htj⟩ st x
  have limit : Tendsto (fun n => (ρn n).map (C.embedding (φ n) ⟨s, hs n⟩)) atTop
      (𝓝 (ρ.map (C.embedding j ⟨s, hsj⟩))) := tendsto_of_wassersteinOnePrimal_tendsto_zero
        (C.tendsto_kernelTransportCost_of_supported_target μ φ j s t hs ht hsj htj st hsJ htJ
          hd x hx xn hxn)
  have dirac := (continuous_diracProba.tendsto (C.embedding j ⟨s, hsj⟩ y)).comp hyn
  have cost := wassersteinOnePrimal_le_of_tendsto dirac limit (C := B) (by
    filter_upwards [bound] with n hn
    exact (mapped_dirac_kernel_cost _ (C.isometry_embedding (φ n) ⟨s, hs n⟩)
      (yn n) (ρn n)).le.trans hn)
  exact (mapped_dirac_kernel_cost _ (C.isometry_embedding j ⟨s, hsj⟩) y ρ).ge.trans cost

end RicciFlow.VolumeDichotomy

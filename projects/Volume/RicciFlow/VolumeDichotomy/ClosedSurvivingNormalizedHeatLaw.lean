/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOrdinaryKernelSurvivingMass

/-! # The distribution of the normalized ordinary density on surviving domains -/
noncomputable section
open Set Function MeasureTheory TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Integral.Measure Bamler Bamler.MetricFlow
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.VolumeDichotomy
attribute [local instance] borelOf
private local instance {M : Type*} [TopologicalSpace M] (U : Opens M) : MeasurableSpace U := borel U
private local instance {M : Type*} [TopologicalSpace M] (U : Opens M) : BorelSpace U := ⟨rfl⟩
universe u
variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- On equally rescaled four-dimensional pole pairs the distribution of the
dimensionless density is invariant, including its value at density zero.
The measure on each side is the actual transition measure restricted to its
specified regular domain. -/
theorem closedRegularChart_surviving_normalized_density_law (A : F.RegularChart)
    (hI : I.OrdConnected) (past : ∀ t ∈ I, ∃ s ∈ I, s < t)
    {s t κ : ℝ} (hs : s ∈ A.openTimes) (ht : t ∈ A.openTimes)
    (X Y : F.SpaceTime) (sx : s < X.time) (ty : t < Y.time)
    (age : (Y.time : ℝ) - t = κ * ((X.time : ℝ) - s))
    (U V : Opens A.Carrier) [SigmaCompactSpace V] (D : U → V) (mD : Measurable D) :
    let e := A.slice ⟨s,hs.1⟩ ∘ (Subtype.val : U → A.Carrier)
    let j := A.slice ⟨t,ht.1⟩ ∘ (Subtype.val : V → A.Carrier)
    let μ := F.kernel ⟨s,A.times_subset hs.1⟩ X.time sx.le X.point
    let ν := F.kernel ⟨t,A.times_subset ht.1⟩ Y.time ty.le Y.point
    let a (y : U) := F.regularPartHeatKernel X (A.toSpaceTime (y.val,⟨s,hs.1⟩))
    let b (y : V) := F.regularPartHeatKernel Y (A.toSpaceTime (y.val,⟨t,ht.1⟩))
    let c := 4 * Real.pi * ((X.time : ℝ)-s)
    let d := 4 * Real.pi * ((Y.time : ℝ)-t)
    (μ.comap e).map D = ν.comap j → (∀ x, a x = κ^2 * b (D x)) →
      (μ.comap e).map (fun x => c^2 * a x) = (ν.comap j).map (fun y => d^2 * b y) := by
  intro e j μ ν a b c d transport weight
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  have mb : Measurable b :=
    (closedRegularChart_native_open_domain_kernel_density A hI past ht Y ty V).1.measurable
  have md : Measurable (fun y => d^2 * b y) := measurable_const.mul mb
  have scale : d = κ*c := by dsimp only [c,d]; rw [age]; ring
  have eqn : (fun x => c^2 * a x) = (fun y => d^2 * b y) ∘ D := by
    funext x
    simp only [comp_apply,weight x,scale]
    ring
  rw [eqn,← Measure.map_map md mD,transport]

end RicciFlow.VolumeDichotomy

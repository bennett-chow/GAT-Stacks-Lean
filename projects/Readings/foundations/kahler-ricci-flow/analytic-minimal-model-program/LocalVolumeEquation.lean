/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.ImplicitSolution
import Mathlib.Tactic.FieldSimp

/-! # Reading the smooth scalar equation from the measure equation

A local log density is determined by testing open subsets. No derivative
of the density appears in the passage to pointwise equality.
-/

open Filter Set
open scoped ENNReal Topology

namespace MeasureTheory

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ ν : Measure X} {O : Set X} {r s : X → ℝ}

/-- A continuous log density for one measure relative to another on an
open patch. Its values off the patch can be chosen by local extension. -/
def HasLogDensityOn (ν μ : Measure X) (O : Set X) (r : X → ℝ) : Prop :=
  Continuous r ∧ ∀ U ⊆ O, IsOpen U →
    ν U = (μ.withDensity fun x => ENNReal.ofReal (Real.exp (r x))) U

variable [μ.IsOpenPosMeasure]

private theorem log_density_le (ho : IsOpen O) (fin : ν univ ≠ ⊤)
    (hr : HasLogDensityOn ν μ O r) (hs : HasLogDensityOn ν μ O s)
    (x : X) (hx : x ∈ O) : r x ≤ s x := by
  by_contra! lt
  let U := O ∩ {y | s y < r y}
  have hu : IsOpen U := ho.inter (isOpen_lt hs.1 hr.1)
  have hpos := (hu.measure_pos μ ⟨x, hx, lt⟩).ne'
  have le : U ⊆ O := inter_subset_left
  have fr := hr.2 U le hu
  have fs := hs.2 U le hu
  rw [withDensity_apply _ hu.measurableSet] at fr fs
  have hlt : ∀ᵐ y ∂μ.restrict U, ENNReal.ofReal (Real.exp (s y)) <
      ENNReal.ofReal (Real.exp (r y)) := by
    filter_upwards [ae_restrict_mem hu.measurableSet] with y hy
    exact (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr (Real.exp_lt_exp.mpr hy.2)
  have hb := ne_top_of_le_ne_top fin (measure_mono (subset_univ U))
  have strict := lintegral_strict_mono (μ := μ.restrict U) (by simp [hpos])
    (Real.continuous_exp.comp hr.1).measurable.ennreal_ofReal.aemeasurable
    (by rw [← fs]; exact hb) hlt
  exact strict.ne (fs.symm.trans fr)

/-- Full support and finiteness make a continuous logarithmic density
unique at every point of the open patch. -/
theorem HasLogDensityOn.eqOn (hr : HasLogDensityOn ν μ O r) (hs : HasLogDensityOn ν μ O s)
    (ho : IsOpen O) (fin : ν univ ≠ ⊤) : EqOn r s O :=
  fun x hx => le_antisymm (log_density_le ho fin hr hs x hx) (log_density_le ho fin hs hr x hx)

variable {P : Set (X → ℝ)} {m : (X → ℝ) → Measure X} {u a : X → ℝ} {h : ℝ}

/-- At a smooth node the local log density is the potential increment
divided by twice the step, throughout the patch. -/
theorem SolvesExponentialStep.log_density (sol : SolvesExponentialStep P m μ h a u)
    (hm : IsLocalFixedMass P m) (ha : Continuous a) (ho : IsOpen O)
    (hr : HasLogDensityOn (m u) μ O r) :
    EqOn r (fun x => (u x - a x) / (2 * h)) O := by
  refine hr.eqOn ⟨((hm.continuous u sol.1).sub ha).div_const _, ?_⟩ ho (hm.finite u sol.1)
  intro U _ _
  rw [sol.2]
  rfl

/-- On a normal chart, ℓ is the log reference density in the same
coordinates and scale as the determinant. The second identity expresses
the chosen background primitives using the very same ℓ. -/
theorem SolvesExponentialStep.local_potential_equation {E : Type*}
    [TopologicalSpace E] [Zero E] {χ : E → X} {F A ℓ logVol : E → ℝ}
    (sol : SolvesExponentialStep P m μ h a u)
    (hm : IsLocalFixedMass P m) (hh : 0 < h) (ha : Continuous a) (ho : IsOpen O)
    (hr : HasLogDensityOn (m u) μ O r) (hc : ContinuousAt χ 0) (hx : χ 0 ∈ O)
    (hv : ∀ᶠ z in 𝓝 0, logVol z = r (χ z) + ℓ z)
    (hb : ∀ᶠ z in 𝓝 0, 4 * (F z - A z) = u (χ z) - a (χ z) + 2 * h * ℓ z) :
    logVol =ᶠ[𝓝 0] fun z => (2 / h) * (F z - A z) := by
  filter_upwards [hc (ho.mem_nhds hx), hv, hb] with z hz he hd
  rw [he, sol.log_density hm ha ho hr hz]
  field_simp
  linarith

end MeasureTheory

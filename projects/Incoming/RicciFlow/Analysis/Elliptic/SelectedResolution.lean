/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.RegularSelection
import RicciFlow.Analysis.Elliptic.ApproximateChartLaw

/-! # A resolution limit from the interior estimates

The extension hypothesis concerns bounded smooth strictly positive
regular potentials. We first verify those facts for a single limit.
Only then do we invoke the extension and the mass identities.
-/

open Filter Real Set
open scoped Topology ComplexOrder ContDiff

namespace MeasureTheory.RegularMassChart

variable {X Y I : Type*} [MeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
  {d : ℕ} {C : RegularMassChart X Y d} {τ σ : Measure X} {θ : Measure Y}
  {D : I → LeviMean Y} {V : ℕ → Y → ℝ} {v : Y → ℝ} {h : ℝ} {F : X → ℝ}
  {K L : X → Set (Fin d → ℂ)} {P : Set (Y → ℝ)} {mass : (Y → ℝ) → Measure Y}

/-- A geometric input on bounded smooth regular potentials.
The extension must be admissible and the mass formula must hold
already for this extension, before it is known to be continuous. -/
def ExtendsRegularMetrics (C : RegularMassChart X Y d) (τ : Measure X)
    (P : Set (Y → ℝ)) (mass : (Y → ℝ) → Measure Y) (a b : ℝ) : Prop :=
  ∀ u : X → ℝ, (∀ x, u x ∈ Icc a b) →
    (∀ x, ContDiffAt ℝ ∞ (u ∘ C.chart x) 0) →
    (∀ x, (C.spatialMatrix u x).PosDef) →
    ∃ w ∈ P, w ∘ C.inclusion = u ∧ Measurable w ∧ (∀ y, w y ≤ b) ∧
      (∀ᵐ y ∂mass w, y ∈ range C.inclusion) ∧
      (mass w).restrict (range C.inclusion) =
        (τ.withDensity (fun x => ENNReal.ofReal (C.spatialMatrix u x).topCoefficient)).map
          C.inclusion

/-- The hypotheses no longer include a selected sequence, a
candidate regular solution, convergence in measure or smoothness of
a limiting potential. Interior estimates at all orders, uniform value
bounds and the listed geometric hypotheses remain inputs. -/
theorem HasResolutionLimit.of_interior_estimates
    (count : IsLindelof (range C.inclusion))
    (est : ∀ x, C.HasInteriorEstimates x V (K x) (L x))
    {a b q : ℝ} (values : ∀ j, ∀ y ∈ range C.inclusion, V j y ∈ Icc a b)
    (margin : C.HasPatchMargins D K V) (law : C.HasApproximateLaw V h v F)
    (ext : C.ExtendsRegularMetrics τ P mass a b)
    (cont : HasPowerContinuity P mass θ) (vol : HasHigherDensity (σ.map C.inclusion) θ)
    (mi : Measurable C.inclusion) (mv : Measurable v) (old : ∀ y, q ≤ v y) (hh : 0 < h)
    (mf : Measurable F) (ref : σ = τ.withDensity (fun x => ENNReal.ofReal (exp (F x)))) :
    ∃ w ∈ P, mass w = exponentialStep (σ.map C.inclusion) h v w ∧
      Continuous w ∧ C.HasResolutionLimit D τ σ h (v ∘ C.inclusion) (w ∘ C.inclusion) := by
  obtain ⟨m, u, sm, lim, patches⟩ := select_regular_limit count est
  have bounds := regular_limit_bounds lim values
  have p := patches u (fun _ _ => rfl)
  have seq := law.subsequence sm
  obtain ⟨w, adm, eq, mw, le, null, volume⟩ := ext (u ∘ C.inclusion)
    (fun x => bounds _ (mem_range_self x))
    (fun x => (p x).regular 0 (interior_subset (p x).inside))
    (fun x => (seq.regular p x).1)
  have same : EqOn w u (range C.inclusion) := by
    rintro _ ⟨x, rfl⟩
    exact congrFun eq x
  rw [← eq] at volume
  exact ⟨w, adm, HasResolutionLimit.of_chart_bounds cont adm vol mi mw mv
    (fun y => sub_le_sub (le y) (old y)) hh null volume (patches w same)
    (margin.subsequence sm) mf ref seq⟩

end MeasureTheory.RegularMassChart

/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.RegularMassChart
import RicciFlow.Analysis.Elliptic.FlatQuadratic
import RicciFlow.Analysis.Elliptic.FlatContinuity

/-! # The two determinant descriptions of geometric mass

The smooth spatial and product volume laws are stated separately.
The latter concerns arbitrary potentials, with a test of every complex
direction. A single chart choice and a single spatial coordinate volume
are used throughout.
-/

open AddCircle Filter
open scoped ContDiff

namespace MeasureTheory.RegularMassChart

variable {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y]
  {n : ℕ} {p M : ℝ} {C : RegularMassChart X Y n}
  {μ : Measure X} {ν : Measure (AddCircle p × AddCircle p)}

/-- Regular data for an admissible smooth spatial approximant.
The coordinate volume μ here need not be the reference in the
exponential equation. -/
def HasSpatialVolume (C : RegularMassChart X Y n) (μ : Measure X)
    (u : X → ℝ) (σ : Measure X) : Prop :=
  (∃ a : Y → ℝ, Continuous a ∧ u = a ∘ C.inclusion) ∧
    (∀ x, ContDiffAt ℝ ∞ (u ∘ C.chart x) 0) ∧
    (∀ x v, 0 ≤ (C.spatialMatrix u x).chartValue v) ∧
    Measurable (fun x => (C.spatialMatrix u x).topCoefficient) ∧
    σ = μ.withDensity fun x => ENNReal.ofReal (C.spatialMatrix u x).topCoefficient

/-- Uniform approximation in the admissible spatial class by potentials
for which the geometric volume has a determinant description. -/
def HasDenseSpatialVolumes (C : RegularMassChart X Y n) (μ : Measure X)
    (P : Set (X → ℝ)) (m : (X → ℝ) → Measure X) : Prop :=
  ∀ u ∈ P, ∃ a : ℕ → X → ℝ, TendstoUniformly a u atTop ∧
    ∀ j, a j ∈ P ∧ C.HasSpatialVolume μ (a j) (m (a j))

/-- The geometric criterion for a product potential to be admissible,
and the value of its normalized mass on the regular charts. -/
def HasProductVolumes (C : RegularMassChart X Y n) (μ : Measure X)
    (ν : Measure (AddCircle p × AddCircle p)) (M : ℝ)
    (Q : Set (X × AddCircle p × AddCircle p → ℝ))
    (q : (X × AddCircle p × AddCircle p → ℝ) → Measure (X × AddCircle p × AddCircle p)) :
    Prop :=
  ∀ w, (∃ a : Y × AddCircle p × AddCircle p → ℝ, Continuous a ∧
    w = a ∘ Prod.map C.inclusion id) →
    (∀ y, ContDiffAt ℝ ∞ (C.productLift w y) 0) →
    (∀ y v, 0 ≤ (C.productMatrix M w y).chartValue v) →
    w ∈ Q ∧ q w = (μ.prod ν).withDensity fun y => ENNReal.ofReal (C.density M w y)

/-- In the geometric criterion, positivity on every product direction
follows from spatial positivity and positivity on the torus. -/
theorem HasSpatialVolume.nonneg_sum {u : X → ℝ} {σ : Measure X}
    (data : C.HasSpatialVolume μ u σ)
    {b : AddCircle p × AddCircle p → ℝ} (hb : b ∈ flatPositive p M)
    (y : X × AddCircle p × AddCircle p) (v : Fin n ⊕ Unit → ℂ) :
    0 ≤ (C.productMatrix M (fun z => u z.1 + b z.2) y).chartValue v := by
  rw [productMatrix_sum]
  exact Matrix.chartValue_adjoinFlat_nonneg (data.2.2.1 _) (hb.2 _).le _

/-- Multiplication of densities and the determinant calculation give
the exact product measure before taking any limit. -/
theorem HasSpatialVolume.product_density [SFinite ν] {u : X → ℝ} {σ : Measure X}
    (data : C.HasSpatialVolume μ u σ) (hM : 0 < M)
    {b : AddCircle p × AddCircle p → ℝ} (hb : b ∈ flatPositive p M) :
    ((μ.prod ν).withDensity fun y => ENNReal.ofReal
      (C.density M (fun z => u z.1 + b z.2) y)) =
      σ.prod (normalizedFlatVolume ν M b) := by
  have flat : Continuous (fun z => 1 + flatLevi b z / M) :=
    continuous_const.add ((continuous_flatLevi hb.1).div_const _)
  rw [data.2.2.2.2, normalizedFlatVolume,
    prod_withDensity data.2.2.2.1.ennreal_ofReal flat.measurable.ennreal_ofReal]
  congr 1
  funext y
  have pos : 0 ≤ 1 + flatLevi b y.2 / M := by
    rw [← div_self hM.ne']
    rw [← add_div]
    exact div_nonneg (hb.2 y.2).le hM.le
  rw [density_sum _ _ _ hM, ENNReal.ofReal_mul' pos]

end MeasureTheory.RegularMassChart

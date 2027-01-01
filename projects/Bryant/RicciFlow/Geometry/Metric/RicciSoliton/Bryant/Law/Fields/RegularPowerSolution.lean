/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.RegularSoliton
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.PowerSolution

/-! # The bounded drift correction on the whole regular orbifold locus

The forcing of a cutoff rotation vanishes near the compact core. Consequently
its truncation at any finite upper level is compactly supported even though the
regular locus omits the singularities. The variational solver therefore applies
on the regular part with the same uniform power bound up to the deleted points.
-/

noncomputable section
open Set Filter Bundle Manifold Topology DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.DivergenceTheorem BryantBlueprint
open scoped Manifold ContDiff Topology
namespace BryantOrbifold
variable {X : Type*} [TopologicalSpace X] [T3Space X] [SecondCountableTopology X] {A : Atlas X}
  {g : RiemannianMetric A} {f : SmoothFunction A}
local notation "Vec" => Cₛ^∞⟮model; V, (TangentSpace model : A.regularOpen → Type _)⟯

omit [T3Space X] [SecondCountableTopology X] in
/-- A closed slab contained in the regular part is compact in its actual
manifold topology. -/
theorem Atlas.compact_regular_slab (A : Atlas X) {f : SmoothFunction A}
    (hpr : IsProperMap (f : X → ℝ)) {s t : ℝ} (hreg : ∀ x : X, s ≤ f x → A.Regular x) :
    IsCompact {p : A.regularOpen | f p.val ∈ Icc s t} := by
  let H := (f : X → ℝ) ⁻¹' Icc s t
  have hH : IsCompact H := hpr.isCompact_preimage isCompact_Icc
  have hsub : H ⊆ range (Subtype.val : A.regularOpen → X) := by
    intro x hx
    exact ⟨⟨x, hreg x hx.1⟩, rfl⟩
  exact IsInducing.subtypeVal.isCompact_preimage' hH hsub

/-- An end-supported forcing has compact support below every finite level of
the potential on the regular manifold. -/
def SmoothFunction.powerSource (f : SmoothFunction A) (hpr : IsProperMap (f : X → ℝ))
    (Q : Vec) {s : ℝ} (hreg : ∀ x : X, s ≤ f x → A.Regular x)
    (hz : ∀ y : A.regularOpen, f y.val < s → Q y = 0) : PowerSource f.regularPotential where
  field := Q
  compactBelow t := by
    refine ⟨{p : A.regularOpen | f p.val ∈ Icc s t}, A.compact_regular_slab hpr hreg, ?_⟩
    intro x hx hnot
    exact hz x (lt_of_not_ge fun h => hnot ⟨h, hx⟩)

/-- Uniformly bounded smooth drift correction on the entire regular locus,
including arbitrarily small deleted neighborhoods of every singular point. -/
theorem SolitonEquations.exists_regular_power_solution (hs : SolitonEquations g f)
    [Nonempty A.regularOpen] (hpr : IsProperMap (f : X → ℝ)) (Q : Vec)
    {s : ℝ} (hreg : ∀ x : X, s ≤ f x → A.Regular x)
    (hz : ∀ y : A.regularOpen, f y.val < s → Q y = 0)
    {a e B : ℝ} (he : 0 < e) (ha : 2 * (1 + e) ≤ a) (hB : 0 < B)
    (hQ : ∀ x : A.regularOpen, √(g.regularMetric.inner x (Q x) (Q x)) ≤
        B * (a + f x.val) ^ (-e - 1)) :
    ∃ S : Vec, (∀ x, weightedVectorLaplacian g.regularMetric (-f.regularPotential) S x = Q x) ∧
      ∀ x : A.regularOpen, √(g.regularMetric.inner x (S x) (S x)) ≤
        (4 * B / e) * (a + f x.val) ^ (-e) := by
  let _ : LocallyCompactSpace A.regularOpen := ChartedSpace.locallyCompactSpace V _
  exact hs.regular.exists_smooth_power_solution (f.powerSource hpr Q hreg hz) he ha hB hQ

end BryantOrbifold

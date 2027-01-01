/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticOrbifoldRegularSource
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.OrbifoldExterior.ConditionalEnd

/-! # Transporting a normalized spherical end through the full regular locus -/
noncomputable section
open Set Filter Manifold DifferentialGeometry DifferentialGeometry.Geometry
open BryantBlueprint
open scoped Topology Manifold ContDiff
universe u
namespace BryantOrbifold
variable {X : Type u} [MetricSpace X] {A : Atlas X} [SecondCountableTopology X]
  {g : RiemannianMetric A} {f : SmoothFunction A}
local instance : LocallyCompactSpace A.regularOpen := ChartedSpace.locallyCompactSpace V _

/-- View the full regular manifold as an exterior by putting the threshold strictly
below a lower bound for the potential. The metric is the canonical regular metric. -/
def smoothExteriorOfAllRegular (hR : ∀ p, A.Regular p) {a : ℝ} (ha : ∀ x, a < f x) :
    SmoothExterior g f A.regularOpen where
  project := (A.homeomorphOfAllRegular hR).toOpenPartialHomeomorph
  full_source := rfl
  threshold := a
  target_eq := (eq_univ_of_forall ha).symm
  regular p _ := hR p
  coordinates p z _ := A.regularParam_local ⟨p,hR p⟩ z
  metric := g.regularMetric
  potential := f.regularPotential
  potential_project _ := rfl
  inner p z _ v w := (g.regularMetric_param ⟨p,hR p⟩ z v w).symm

/-- The smooth theorem on the full regular locus supplies every estimate in the
original orbifold contract, at the same Hamilton scale and the same minimum. -/
def SphericalEndInput.ofSmoothRegularLocus
    (hR : CylindricalModel g f → ∀ p, A.Regular p)
    (G : SmoothSphericalEndInput g.regularMetric f.regularPotential) : SphericalEndInput g f where
  raw H := by
    let T := A.homeomorphOfAllRegular (hR H)
    obtain ⟨hpos,hproper⟩ := G.raw (H.smoothModel_of_all_regular (hR H))
    have ht := T.symm.isClosedEmbedding.tendsto_cocompact
    refine ⟨?_,hproper.comp ht⟩
    filter_upwards [ht.eventually hpos] with y hy
    exact (g.regularScalar (T.symm y)) ▸ hy
  normalized H p C hC hp he := by
    let R := hR H
    let E : SmoothExterior g f A.regularOpen :=
      smoothExteriorOfAllRegular R (a := f p - 1)
        (fun x => (sub_lt_self _ zero_lt_one).trans_le (hp x))
    let E' := E.rescaleAndShift hC (f p)
    let q : A.regularOpen := ⟨p,R p⟩
    have hE (x : A.regularOpen) : hamiltonEnergy g.regularMetric f.regularPotential x = C := by
      rw [hamiltonEnergy,g.regularScalar,← g.regularEnergy x]
      exact he x.val
    let F := G.normalized (H.smoothModel_of_all_regular R) q C hC (fun x => hp x.val) hE
    exact { Space := A.regularOpen, exterior := E', chart := F.val, estimates := F.property }

end BryantOrbifold

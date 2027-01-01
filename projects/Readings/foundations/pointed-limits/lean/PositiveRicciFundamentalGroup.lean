/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Comparison.BonnetMyers.FundamentalGroup
import DifferentialGeometry.Geometry.Metric.QuadraticBounds.Compact
import DifferentialGeometry.Geometry.Curvature.Metric.Conditions
import DifferentialGeometry.Geometry.Metric.Completeness
import DifferentialGeometry.Topology.FundamentalGroup.Sphere

/-! # Positive Ricci curvature and the fundamental group of a closed manifold -/

noncomputable section
set_option autoImplicit false
open Set Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Topology

namespace RicciFlow.PositiveRicciFundamentalGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- Strict positivity on a compact manifold gives a uniform positive lower
bound on the Ricci tensor evaluated against its own metric. -/
theorem uniform_ricci_lower_of_positive (g : SmoothRiemannianMetric I M)
    (hRic : positiveRicciMetric g) : ∃ c : ℝ, 0 < c ∧ BonnetMyers.RicciBoundedBelow g c := by
  have hslots (x : M) (v : TangentSpace I x) :
      (fun _ : Fin 2 => v) = vec2 (I := I) v v := by
    funext i
    fin_cases i <;> rfl
  obtain ⟨c,hc,hbound⟩ := tensor02_lower_on_of_positive_definite isCompact_univ g
    (metricRicci g) (fun x _ v hv => by
      change 0 < metricRicciAt g x (fun _ : Fin 2 => v)
      rw [hslots]
      exact hRic x v hv)
  refine ⟨c,hc,fun x v => ?_⟩
  have h := hbound x (mem_univ _) v
  change _ ≤ metricRicciAt g x (fun _ : Fin 2 => v) at h
  rwa [hslots, metricRicciAt_apply_eq_ricciTensor] at h
-- End of uniform_ricci_lower_of_positive

variable [ConnectedSpace M]

/-- On a closed connected manifold of dimension at least two, strict Ricci
positivity makes every based fundamental group finite. -/
theorem finite_fundamentalGroup_of_positive_ricci (g : SmoothRiemannianMetric I M)
    (hRic : positiveRicciMetric g) (hdim : 2 ≤ Module.finrank ℝ E) (x : M) :
    Finite (FundamentalGroup M x) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : LocallyPathConnectedSpace H := I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace H M
  let : SemilocallySimplyConnectedSpace M := manifold_semilocallySimplyConnectedSpace (I := I)
  let : Inhabited M := ⟨x⟩
  let : SecondCountableTopology H := ModelWithCorners.secondCountableTopology I
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let : RegularSpace (UniversalCover M) := UniversalCover.uc_regularSpace I
  obtain ⟨c,hc,hbound⟩ := uniform_ricci_lower_of_positive g hRic
  have hdim' : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hdim
  have hn : 0 < (Module.finrank ℝ E : ℝ) - 1 := by linarith
  apply BonnetMyers.bonnet_myers_finite_fundamentalGroup_of_complete_metric g
    (RiemannianMetricComplete.of_compact g) hdim (div_pos hc hn) _ x
  have he : ((Module.finrank ℝ E : ℝ) - 1) * (c / ((Module.finrank ℝ E : ℝ) - 1)) = c := by
    field_simp
  rwa [he]
-- End of finite_fundamentalGroup_of_positive_ricci

/-- The same product of Euclidean spheres that carries the closed shrinking
flow cannot carry any smooth metric of strictly positive Ricci curvature. -/
theorem sphereTwo_times_circle_not_admits_positiveRicci :
    ¬ admitsPositiveRicci (I := ModelWithCorners.prod (𝓡 2) (𝓡 1))
      (M := DifferentialGeometry.Topology.SphereTwo ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  rintro ⟨g,hRic⟩
  let p := DifferentialGeometry.Topology.sphereTwoNorth
  let q := DifferentialGeometry.Topology.circleSphereOneHomeomorph 1
  let e := DifferentialGeometry.Topology.fundamentalGroupProdSphereOneEquivInt p q
  let : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    DifferentialGeometry.Topology.circleSphereOneHomeomorph.surjective.connectedSpace
      DifferentialGeometry.Topology.circleSphereOneHomeomorph.continuous
  let := finite_fundamentalGroup_of_positive_ricci g hRic (by simp) (p,q)
  let : Finite (Multiplicative ℤ) := Finite.of_equiv _ e.toEquiv
  exact not_finite (Multiplicative ℤ)
-- End of sphereTwo_times_circle_not_admits_positiveRicci

end RicciFlow.PositiveRicciFundamentalGroup

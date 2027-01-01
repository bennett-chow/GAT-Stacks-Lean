/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCoveredSpacetimeMetricCompatibility
import RicciFlow.VolumeDichotomy.ClosedCoveredSpacetimeMetricImageTransport
import RicciFlow.VolumeDichotomy.ClosedCoveredSpacetimeMetricGlue
import RicciFlow.VolumeDichotomy.ClosedCoveredSpacetimeMaps

/-! # The canonical full metric on the actual chosen covered spacetime

Every original product parametrization pulls this metric back to precisely
q dt² plus the original physical slice metric. The construction precedes
all radii, cutoffs and localized sets.
-/
noncomputable section
open Set DifferentialGeometry RicciFlow.VolumeDichotomy
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.CoveredSpacetime
universe u
variable {I : Set ℝ} {X : Type u} [TopologicalSpace X] [T2Space X]
  [SecondCountableTopology X] {time : X → ℝ}
  {A : Set (SpacetimeChart I X time)} {n : ℕ}

set_option backward.isDefEq.respectTransparency false in
/-- Actual compatible native charts construct a full smooth metric retaining
the physical clock and every original time-dependent spatial coefficient.
No joint-smoothness, completeness, or substitute metric premise is needed. -/
theorem exists_characteristicProductMetric
    (compatible : ∀ φ ∈ A, ∀ ψ ∈ A, φ.Compatible ψ) (c : ℝ) (positive : 0 < c) :
    letI : IsManifold (coveredSpacetimeModel n) ∞ (CoveredSpacetime A n) :=
      isManifold_of_compatible compatible
    ∃ G : SmoothRiemannianMetric (coveredSpacetimeModel n) (CoveredSpacetime A n),
      ∀ (φ : SpacetimeChart I X time) (hφ : φ ∈ A) (hn : φ.dim = n)
        (p : φ.interiorTimeDomain × φ.Carrier)
        (v w : TangentSpace (𝓘(ℝ).prod (𝓡 φ.dim)) p),
      G.inner (φ.toCoveredSpacetime hφ hn p)
        (mfderiv (𝓘(ℝ).prod (𝓡 φ.dim)) (coveredSpacetimeModel n)
          (φ.toCoveredSpacetime hφ hn) p v)
        (mfderiv (𝓘(ℝ).prod (𝓡 φ.dim)) (coveredSpacetimeModel n)
          (φ.toCoveredSpacetime hφ hn) p w) =
        c * v.1 * w.1 + (φ.metric p.1).inner p.2 v.2 w.2 := by
  have : IsManifold (coveredSpacetimeModel n) ∞ (CoveredSpacetime A n) :=
    isManifold_of_compatible compatible
  let Index := {φ : SpacetimeChart I X time // φ ∈ A ∧ φ.dim = n ∧
    Nonempty (φ.interiorTimeDomain × φ.Carrier)}
  let Φ (i : Index) : PartialDiffeomorph (𝓘(ℝ).prod (𝓡 i.val.dim))
      (coveredSpacetimeModel n) (i.val.interiorTimeDomain × i.val.Carrier)
      (CoveredSpacetime A n) ∞ := by
    have : Nonempty (i.val.interiorTimeDomain × i.val.Carrier) := i.2.2.2
    exact i.val.coveredPartialDiffeomorph compatible i.2.1 i.2.2.1
  let U (i : Index) := characteristicMetricImageDomain (Φ i)
  let g (i : Index) : SmoothRiemannianMetric (coveredSpacetimeModel n) (U i) :=
    characteristicPartialImageMetric (Φ i) (i.val.characteristicProductMetric c positive)
  have covers (z : CoveredSpacetime A n) : ∃ i, z ∈ U i := by
    obtain ⟨φ, hφ, hn, p, hit⟩ := exists_eq_toCoveredSpacetime z
    let i : Index := ⟨φ, hφ, hn, ⟨p⟩⟩
    have : Nonempty (φ.interiorTimeDomain × φ.Carrier) := ⟨p⟩
    refine ⟨i, ?_⟩
    change z ∈ (φ.coveredPartialHomeomorph hφ hn).target
    rw [SpacetimeChart.coveredPartialHomeomorph_target]
    exact ⟨p, hit⟩
  have agree (i j : Index) (z : CoveredSpacetime A n) (hi : z ∈ U i) (hj : z ∈ U j)
      (v w : TangentSpace (coveredSpacetimeModel n) z) :
      (g i).inner ⟨z, hi⟩ v w = (g j).inner ⟨z, hj⟩ v w := by
    have : Nonempty (i.val.interiorTimeDomain × i.val.Carrier) := i.2.2.2
    have : Nonempty (j.val.interiorTimeDomain × j.val.Carrier) := j.2.2.2
    have pi : i.val.toCoveredSpacetime i.2.1 i.2.2.1 ((Φ i).symm z) = z :=
      (Φ i).right_inv' hi
    have pj : j.val.toCoveredSpacetime j.2.1 j.2.2.1 ((Φ j).symm z) = z :=
      (Φ j).right_inv' hj
    apply characteristicPartialImageMetric_overlap (Φ i) (Φ j)
      (i.val.characteristicProductMetric c positive) (j.val.characteristicProductMetric c positive)
      z hi hj ?_ v w
    exact SpacetimeChart.characteristicProductMetric_transition i.val j.val i.2.1 j.2.1
      i.2.2.1 j.2.2.1 (compatible i.val i.2.1 j.val j.2.1)
      ((Φ i).symm z) ((Φ j).symm z) (pi.trans pj.symm) c positive
  obtain ⟨G, charts⟩ := exists_metric_of_compatible_open_subtypes U g covers agree
  refine ⟨G, ?_⟩
  intro φ hφ hn p v w
  have : Nonempty (φ.interiorTimeDomain × φ.Carrier) := ⟨p⟩
  let i : Index := ⟨φ, hφ, hn, ⟨p⟩⟩
  have source : p ∈ (Φ i).source := by
    change p ∈ (φ.coveredPartialHomeomorph hφ hn).source
    rw [SpacetimeChart.coveredPartialHomeomorph_source]
    exact mem_univ p
  change G.inner ((Φ i) p)
    (mfderiv (𝓘(ℝ).prod (𝓡 φ.dim)) (coveredSpacetimeModel n) (Φ i) p v)
    (mfderiv (𝓘(ℝ).prod (𝓡 φ.dim)) (coveredSpacetimeModel n) (Φ i) p w) = _
  calc
    _ = (g i).inner ⟨(Φ i) p, (Φ i).map_source' source⟩
        (mfderiv (𝓘(ℝ).prod (𝓡 φ.dim)) (coveredSpacetimeModel n) (Φ i) p v)
        (mfderiv (𝓘(ℝ).prod (𝓡 φ.dim)) (coveredSpacetimeModel n) (Φ i) p w) :=
      charts i ((Φ i) p) ((Φ i).map_source' source) _ _
    _ = (φ.characteristicProductMetric c positive).inner p v w :=
      characteristicPartialImageMetric_pullback (Φ i)
        (φ.characteristicProductMetric c positive) p source v w
    _ = _ := φ.characteristicProductMetric_inner c positive p v w

end RicciFlow.Geometry.CoveredSpacetime

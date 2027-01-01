/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.TangentGeometry
import RicciFlow.MeasureTheory.Measure.NormalizedHausdorff
import Mathlib.Topology.Connected.Basic

/-! Canonical tangent-link family and the source 4.2 volume identity.
These are exact open contracts, not proofs of cone structure or connectedness. -/

noncomputable section
open Metric Set Filter GromovHausdorff MeasureTheory
open scoped Topology ENNReal
namespace CheegerJiangNaber
universe u

/-- Isometry classes of nonempty compact angular links with diameter at most pi
whose vertex-centered metric cones occur as actual pointed tangents at x.
The diameter condition prevents irrelevant changes to distances beyond the
truncation used in the general cone construction. -/
def tangentLinkGHFamily {X : Type u} [MetricSpace X] (x : X) : Set GHSpace :=
  {q | ∃ (Z : Type u) (_ : MetricSpace Z) (_ : CompactSpace Z) (_ : Nonempty Z),
    diam (univ : Set Z) ≤ Real.pi ∧
    IsTangentCone x (EuclideanCone.vertex : EuclideanCone Z) ∧ toGHSpace Z = q}

/-- Source Theorem 4.2 with canonical link classes and normalized Hausdorff
volumes. Connectedness includes nonemptiness. The second assertion retains
its dimensional factor n and the limit through positive radii. Finiteness of
the link volume is explicit, so an infinite value is not coerced to zero.
Cone existence, connectedness and the volume identity all remain open. -/
def TangentLinkStructureTheorem (n : ℕ) (v : ℝ) : Prop :=
  0 < n → 0 < v →
    ∀ (X : Type u) [MetricSpace X] [ProperSpace X] (p : X),
      IsNoncollapsedRicciLimit n v p →
      letI : MeasurableSpace X := borel X
      letI : BorelSpace X := ⟨rfl⟩
      ∀ x : X, IsConnected (tangentLinkGHFamily x) ∧
        ∀ (Z : Type u) [MetricSpace Z] [CompactSpace Z] [Nonempty Z],
          diam (univ : Set Z) ≤ Real.pi →
          IsTangentCone x (EuclideanCone.vertex : EuclideanCone Z) →
          letI : MeasurableSpace Z := borel Z
          letI : BorelSpace Z := ⟨rfl⟩
          normalizedHausdorffMeasure (n - 1) Z univ < ⊤ ∧
          Tendsto (fun r : ℝ => ENNReal.ofReal (n : ℝ) *
            normalizedHausdorffMeasure n X (ball x r) / ENNReal.ofReal (r ^ n))
            (𝓝[>] 0) (𝓝 (normalizedHausdorffMeasure (n - 1) Z univ))

end CheegerJiangNaber

/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Inputs
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.Geometry.RicciLimit.TangentExistence
import RicciFlow.CheegerNaber2015.RicciLimits.Dimension.PrescribedTangents
import RicciFlow.CheegerNaber2015.RicciLimits.Dimension.ClassicalStrata
import RicciFlow.CheegerJiangNaber.Strata.Cofinality
import RicciFlow.Geometry.Metric.TangentIsometry

/-! Proper tangents and prescribed-scale compactness from the actual smooth
Ricci-limit presentation. These statements do not assert cone structure or
uniqueness, and their imported proofs require only a lower Ricci bound. -/

noncomputable section
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open Metric Set
open scoped Manifold ContDiff NNReal
universe u

namespace CheegerJiangNaber

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2
  PointedRiemannianManifold.t2TangentBundle

variable {n : ℕ} {v : ℝ} {X : Type u} [MetricSpace X] {p : X}

/-- Every point has a proper pointed tangent in the same universe as the limit.
This rules out vacuity of the universal tangent conclusion in the headline
contracts. It does not assume target completeness or noncollapse beyond the
supplied presentation. -/
theorem IsNoncollapsedRicciLimit.exists_proper_tangent
    (h : IsNoncollapsedRicciLimit n v p) (hn : 0 < n) (x : X) :
    ∃ (T : Type u) (_ : MetricSpace T) (_ : ProperSpace T) (z : T), IsTangentCone x z := by
  obtain ⟨P⟩ := h
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨by simpa using hn.ne'⟩
  let : ∀ i, ConnectedSpace (P.manifolds i).M := fun i => (P.normalized i).1
  have hRic i : Geometry.Riemannian.BonnetMyers.RicciBoundedBelow (P.manifolds i).metric
      (((Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1 : ℕ) : ℝ) * (-(1 : ℝ) ^ 2)) := by
    simpa using (P.normalized i).2.2.1
  obtain ⟨T, mT, pT, z, hz⟩ :=
    Geometry.Riemannian.VolumeComparison.exists_proper_tangent_of_riemannian_limit
      (fun i => (P.manifolds i).M) (fun i => (P.manifolds i).metric)
      (fun i => (P.normalized i).2.1) (fun i => (P.manifolds i).basepoint)
      (by norm_num : (0 : ℝ) ≤ 1) hRic p x P.convergence
  let e : T ≃ᵢ ULift.{u} T :=
    { toEquiv := Equiv.ulift.symm
      isometry_toFun := fun _ _ => rfl }
  let : ProperSpace (ULift.{u} T) :=
    e.isometry.antilipschitzWith.properSpace e.continuous e.surjective
  exact ⟨ULift.{u} T, inferInstance, inferInstance, e z, hz.map_target_isometryEquiv e⟩

/-- Prescribed positive rescalings bounded by one admit a proper pointed
subsequential limit. Shrinking to zero is needed only when calling this a tangent. -/
theorem IsNoncollapsedRicciLimit.exists_prescribed_rescaling_limit
    (h : IsNoncollapsedRicciLimit n v p) (hn : 0 < n) (x : X)
    (r : ℕ → ℝ) (hr : ∀ i, 0 < r i) (hr₁ : ∀ i, r i ≤ 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (T : Type) (_ : MetricSpace T) (_ : ProperSpace T) (z : T),
      TendstoPointedGromovHausdorff
        (fun i => RescaledSpace ⟨(r (φ i))⁻¹, inv_pos.mpr (hr (φ i))⟩ X)
        (fun _ => x) z := by
  obtain ⟨P⟩ := h
  let : ∀ i, ConnectedSpace (P.manifolds i).M := fun i => (P.normalized i).1
  exact DifferentialGeometry.exists_prescribed_rescaling_limit hn
    (fun i => (P.manifolds i).M) (fun i => (P.manifolds i).metric)
    (fun i => (P.normalized i).2.1) (fun i => (P.normalized i).2.2.1)
    (fun i => (P.manifolds i).basepoint) p x P.convergence r hr hr₁

/-- Classical singular points in the unit observation ball belong to some
positive-tolerance CJN quantitative stratum. The converse and globalization
are separate obligations; this is not an equality of the two stratifications. -/
theorem IsNoncollapsedRicciLimit.mem_iUnion_localQuantitativeStratum
    [ProperSpace X] (h : IsNoncollapsedRicciLimit n v p) (hn : 0 < n)
    {k : ℕ} {x : X} (hx : x ∈ singularStratum k X) (hball : x ∈ ball p 1) :
    x ∈ ⋃ j : ℕ, localQuantitativeStratum k (1 / ((j : ℝ) + 1)) 0 1 p := by
  obtain ⟨ε, hε, hxε⟩ := exists_quantitativeStratum_of_mem_singularStratum
    (fun r hr hr₁ _ => h.exists_prescribed_rescaling_limit hn x r hr hr₁) hx
  rw [← iUnion_pos_localQuantitativeStratum_eq_invNat]
  exact mem_iUnion.mpr ⟨ε, mem_iUnion.mpr ⟨hε,
    hball, quantitativeStratum_subset_stratumLT k ε 0 hxε⟩⟩

end CheegerJiangNaber

/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialPhysicalInputs
import RicciFlow.Geometry.Flow.RicciFlow.NativeChartMetricOrders

/-! # Uniform comparison on a physical chart -/

noncomputable section

open Filter Set DifferentialGeometry ComplexManifold
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.PDE.RicciFlow
open FCapacityCanonicalApproximation
open scoped Manifold ContDiff Topology

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]

local notation "I" => 𝓘(ℝ, E)
local notation "Frame" => Module.Basis (Fin (Module.finrank ℝ E)) ℝ E
local notation "Bilin" => (E →L[ℝ] E →L[ℝ] ℝ)


open ComplexManifold.PotentialCurrent

local notation "Form₂" => DifferentialForm I G 2
local notation "J" => canonicalRealTangentJ (E := E) (M := G)
local notation "Sc" => C^∞⟮I, G; ℝ⟯

open Metric

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open FCapacityPotentialRicciFlow
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "κ" => Fin (Module.finrank ℂ E)
local notation "Met" => SmoothRiemannianMetric I G
local notation "ω" => canonicalFundamentalForm

variable [T2Space G] [CompactSpace G]


open FCapacityReferenceVolumeRicciProof FCapacityPotentialRicciFlowProof
open private dir_eval from RicciFlow.Geometry.Flow.RicciFlow.NativeDirectionalMaximum

omit [T2Space G] in
theorem spatial_physical_order (x : G) (U : Set E) (h : Met) (g : ℕ → Met) :
    SpatialPhysicalOrder x U h g := by
  unfold SpatialPhysicalOrder
  rintro c comp sub kh kg ⟨a, ha, low⟩ ⟨D, cap⟩
  obtain ⟨hh, ph, _⟩ := native_disc_class_bounds h isCompact_univ kh
  obtain ⟨T, ht, cmp⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (native_chart_metric_orders x (closure U) (ω h) 1 comp sub ph le_rfl)).exists
  have ht₀ := zero_le_one.trans ht
  let A := max 1 a⁻¹
  let B := A ^ Module.finrank ℝ E * D ^ 2
  have hA : 1 ≤ A := le_max_left _ _
  have ha₀ := zero_le_one.trans hA
  filter_upwards [eventually_ge_atTop (T * A), eventually_ge_atTop (B * T)]
    with R hR hR' j z hz v
  obtain ⟨hg, pg, _⟩ := native_disc_class_bounds (g j) isCompact_univ (kg j)
  let y := c.symm z
  have bot (w : TangentSpace I y) : ω h y ![w,J y w] ≤ A * ω (g j) y ![w,J y w] := by
    rw [canonicalFundamentalForm_apply h kh.1, kh.1,
      canonicalFundamentalForm_apply (g j) (kg j).1, (kg j).1]
    exact ((le_inv_mul_iff₀ ha).mpr (low j y ⟨z,hz,rfl⟩ w)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (metric_inner_self_nonneg (g j) y w))
  have top (w : TangentSpace I y) : ω (g j) y ![w,J y w] ≤ B * ω h y ![w,J y w] := by
    apply (native_inverse_bound (ω (g j)) (ω h) y A hg hh (pg y) (ph y) hA bot w).trans
    apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left _ (pow_nonneg ha₀ _))
    · rw [canonicalFundamentalForm_apply h kh.1, kh.1]
      exact metric_inner_self_nonneg h y w
    exact pow_le_pow_left₀ (volumeRatio_pos hg (pg y) hh (ph y)).le (cap j z hz) _
  have hz' := sub (subset_closure hz)
  let w := mfderiv I I c.symm z v
  have L := bot w
  have H := top w
  have pos : 0 ≤ ω (g j) y ![w,J y w] := by
    rw [canonicalFundamentalForm_apply (g j) (kg j).1, (kg j).1]
    exact metric_inner_self_nonneg (g j) y w
  rw [dir_eval x z hz' v (ω h), dir_eval x z hz' v (ω (g j))] at L H
  rw [dir_eval x z hz' v (ω (g j))] at pos
  obtain ⟨lo, hi⟩ := cmp (ω h) (fun _ _ => by simp) z (subset_closure hz) v
  constructor
  · apply lo.trans
    apply (mul_le_mul_of_nonneg_left L ht₀).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hR pos
  · apply H.trans
    apply (mul_le_mul_of_nonneg_left hi (mul_nonneg (pow_nonneg ha₀ _) (sq_nonneg D))).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hR' (sq_nonneg _)


end MMPCheck.Projective
end

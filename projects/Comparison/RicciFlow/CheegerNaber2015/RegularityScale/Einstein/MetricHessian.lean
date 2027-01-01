/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularityScale.Einstein.SourceModulus

/-! # Interior second derivatives of the covariant Einstein metric in original harmonic charts -/

noncomputable section
open Set Metric Manifold
open scoped Topology ContDiff Manifold NNReal
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Operator Geometry.Connection Geometry.Curvature
  Tensor.Coordinates Tensor0SBundle

variable {n : ℕ} [NeZero (Module.finrank ℝ (Coordinates n))] {r m L : ℝ} {M : ℕ → Type*}
    [∀ s, TopologicalSpace (M s)] [∀ s, ChartedSpace (Coordinates n) (M s)]
    [∀ s, IsManifold (𝓡 n) ∞ (M s)] [∀ s, T2Space (M s)] [∀ s, SigmaCompactSpace (M s)]
    {g : ∀ s, SmoothRiemannianMetric (𝓡 n) (M s)} {o : ∀ s, M s}
    {φ : ∀ s, OpenPartialHomeomorph (Coordinates n) (M s)} {c : ℕ → ℝ}
local notation "E" => Coordinates n
local notation "Idx" => ModelIndex n
local notation "U" => ball (0 : E) r

theorem exists_einstein_covariant_hessian_bounds (hr : r ≤ 1)
    (h : ∀ s, IsEllipticChart (g s) m L (o s) r (φ s))
    (hE : ∀ s, HasEinsteinConstantOn (g s) (φ s '' U) (c s)) {N : ℝ} (hc : ∀ s, |c s| ≤ N)
    {α : ℝ≥0} (hα : 0 < α) (ha : α < 1) (i j : Idx) :
    ∃ t : ℝ, 0 < t ∧ t < r ∧ ∃ C : ℝ≥0, ∀ s,
      (∀ x ∈ closedBall 0 t, ‖fderiv ℝ (fderiv ℝ ((h s).chart.covariant i j)) x‖ ≤ C) ∧
        HolderOnWith C α (fderiv ℝ (fderiv ℝ ((h s).chart.covariant i j))) (closedBall 0 t) := by
  have hrp := (h 0).chart.radius_pos
  let R := r / 2
  have hR : 0 < R := half_pos hrp
  have hRr : R < r := half_lt_self hrp
  let K := closedBall (0 : E) R
  have hK : IsCompact K := isCompact_closedBall ..
  have hKU : K ⊆ U := closedBall_subset_ball hRr
  have hRic s (z : coordinateBall n r) : Real.sqrt (normSq0S (g s) (φ s z) 2
      (metricRicciAt (g s) (φ s z))) ≤ N * Real.sqrt (Module.finrank ℝ E) := by
    rw [(hE s).sqrt_normSq_ricci ⟨(z : E), z.property, rfl⟩]
    exact mul_le_mul_of_nonneg_right (hc s) (Real.sqrt_nonneg _)
  have hD := (uniformHolderBound_covariant_firstJet hr h hRic hα ha hK hKU i j).2
  have hF := uniformHolderBound_einsteinMetricSource hr h hE hc hα ha hK hKU i j
  have hsub : ball (0 : E) R ⊆ K := ball_subset_closedBall
  obtain ⟨t, ht, htR, C, hC⟩ := exists_local_hessian_holderBound_in_charts h hR hRr.le
    (fun s => (contDiffOn_parameterScalar ((h s).chart.contMDiff_metricEntry i j)).mono
      (hsub.trans hKU))
    (fun s x hx => (h s).abs_covariant_le i j (hKU (hsub hx))) hα ha
    (hD.restrictDomain hsub) (hF.restrictDomain hsub)
    (fun s x hx => (h s).chart.elliptic_covariant_of_einstein (hE s) (hKU (hsub hx)) i j)
  exact ⟨t, ht, htR.trans hRr, C, hC⟩

end DifferentialGeometry.HarmonicRadius

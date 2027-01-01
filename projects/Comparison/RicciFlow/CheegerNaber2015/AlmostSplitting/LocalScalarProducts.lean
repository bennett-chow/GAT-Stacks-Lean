/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.LocalMidpoint
import Mathlib.Topology.Path

/-! # Local metric identities of a scalar product coordinate -/

noncomputable section

open Set Metric Filter
open scoped Topology

namespace Metric

variable {X : Type*} [PseudoMetricSpace X]

/-- The three metric identities of a Euclidean product coordinate on an open
neighborhood. The last identity compares a triangle with one calibrated edge. -/
structure IsScalarProductCoordinateOn (v : X → ℝ) (U : Set X) : Prop where
  lipschitz : LipschitzOnWith 1 v U
  midpoint : ∀ x ∈ U, ∀ c ∈ U, ∀ y ∈ U,
    dist x c = dist c y → dist x y = 2 * dist x c → v x + v y = 2 * v c
  calibrated : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, dist y z = |v z - v y| →
    dist x z ^ 2 - (v z - v x) ^ 2 = dist x y ^ 2 - (v y - v x) ^ 2

/-- Each point in the domain has a neighborhood on which the scalar
coordinate satisfies the metric identities of a Euclidean factor. -/
def IsLocallyScalarProductCoordinateOn (v : X → ℝ) (U : Set X) : Prop :=
  ∀ p ∈ U, ∃ r > 0, IsScalarProductCoordinateOn v (ball p r)

namespace IsLocallyScalarProductCoordinateOn

variable {v : X → ℝ} {U : Set X} (h : IsLocallyScalarProductCoordinateOn v U)
include h

theorem continuousAt_of_mem {x : X} (hx : x ∈ U) : ContinuousAt v x := by
  obtain ⟨r, hr, hlocal⟩ := h x hx
  exact (hlocal.lipschitz.continuousOn x (mem_ball_self hr)).continuousAt (ball_mem_nhds x hr)

/-- A segment contained in the open domain transports its scalar coordinate
affinely, even if its endpoints do not belong to any one product neighborhood. -/
theorem affine_on_geodesic {a b : X} (γ : Path a b)
    (hγ : ∀ s t, dist (γ s) (γ t) = dist s t * dist a b)
    (hU : ∀ t, γ t ∈ U) (s : unitInterval) :
    v (γ s) = (1 - (s : ℝ)) * v a + (s : ℝ) * v b := by
  let f (t : unitInterval) := v (γ t)
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun t =>
    (h.continuousAt_of_mem (hU t)).comp γ.continuous.continuousAt
  have hmid : IsLocallyMidpointAffine f := by
    intro t
    obtain ⟨r, hr, hlocal⟩ := h (γ t) (hU t)
    obtain ⟨d, hd, hsmall⟩ := Metric.eventually_nhds_iff.mp
      (γ.continuous.continuousAt.tendsto.eventually (Metric.ball_mem_nhds (γ t) hr))
    refine ⟨d, hd, ?_⟩
    intro x y hx hy hxy
    have h1 : dist x t = dist t y := by
      change |(x : ℝ) - t| = |(t : ℝ) - y|
      rw [show (x : ℝ) - t = (t : ℝ) - y by linarith]
    have h2 : dist x y = 2 * dist x t := by
      change |(x : ℝ) - y| = 2 * |(x : ℝ) - t|
      rw [show (x : ℝ) - y = 2 * ((x : ℝ) - t) by linarith,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact hlocal.midpoint (γ x) (hsmall hx) (γ t) (mem_ball_self hr) (γ y) (hsmall hy)
      (by rw [hγ, hγ, h1]) (by rw [hγ, hγ, h2, mul_assoc])
  simpa [f] using hmid.eq_linear_interpolation hf s

end IsLocallyScalarProductCoordinateOn
end Metric

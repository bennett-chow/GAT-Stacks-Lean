/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialTrackingInputs

/-! # Finite tracking with the final jet error retained -/

noncomputable section

open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.PDE.RicciFlow
open ComplexManifold ComplexManifold.PotentialCurrent FCapacityCanonicalApproximation
open scoped Manifold ContDiff Topology

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]

local notation "I" => 𝓘(ℝ, E)
local notation "Form₂" => DifferentialForm I G 2
local notation "Sc" => C^∞⟮I, G; ℝ⟯
local notation "J" => canonicalRealTangentJ (E := E) (M := G)

variable [T2Space G] [CompactSpace G]

/-- Adapt the finite Poisson subdivision to an additive error in
the log coordinate. The terminal error still belongs to R. -/
theorem spatial_finite_tracking : SpatialFiniteTracking := by
  intro X U P F z R r C d hr hC hd hzero hadd hstart hstep τ hτ
  have hm : 0 < min r τ := lt_min hr hτ
  obtain ⟨N, hN⟩ := exists_nat_gt (max (1 / d) (C / min r τ))
  have hd' := (le_max_left _ _).trans_lt hN
  have hN₀ : 0 < (N : ℝ) := lt_trans (by positivity) hd'
  let s : ℝ := 1 / N
  have hs : s ∈ Ioc (0 : ℝ) d :=
    ⟨by unfold s; positivity, (div_le_iff₀ hN₀).mpr
      (by rw [mul_comm]; exact ((div_lt_iff₀ hd).mp hd').le)⟩
  have hs' : 0 < s := hs.1
  have he : (N : ℝ) * s = 1 := mul_one_div_cancel hN₀.ne'
  have hc : C * s ≤ min r τ := by
    rw [show C * s = C / N by unfold s; ring, div_le_iff₀ hN₀, mul_comm]
    exact ((div_lt_iff₀ hm).mp ((le_max_right _ _).trans_lt hN)).le
  have ht (j : ℕ) (hj : j ≤ N) : (j : ℝ) * s ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hs'.le).trans he.le⟩
  have herr (j : ℕ) (hj : j ≤ N) : (j : ℝ) * (C * s ^ 2) ≤ min r τ := by
    rw [show (j : ℝ) * (C * s ^ 2) = (j * s) * (C * s) by ring]
    exact (mul_le_of_le_one_left (by positivity) (ht j hj).2).trans hc
  have run (j : ℕ) (hj : j ≤ N) :
      ∃ u, P u ∧ R (fun x => F u x - j * s * z x) (j * (C * s ^ 2)) := by
    induction j with
    | zero =>
      obtain ⟨u, hu, hG⟩ := hstart
      refine ⟨u, hu, ?_⟩
      simpa [hG, Pi.zero_def] using hzero
    | succ j ih =>
      have hj' := Nat.le_of_succ_le hj
      obtain ⟨u, hu, hu'⟩ := ih hj'
      obtain ⟨v, hv, hv'⟩ := hstep _ (ht j hj') u hu _
        ⟨by positivity, (herr j hj').trans (min_le_left _ _)⟩ hu' s hs
      refine ⟨v, hv, ?_⟩
      convert hadd _ _ _ _ hu' hv' using 1
      · funext x
        simp only [Pi.add_apply, Nat.cast_succ]
        ring
      · rw [Nat.cast_succ, add_mul, one_mul]
  obtain ⟨u, hu, hu'⟩ := run N le_rfl
  refine ⟨u, N * (C * s ^ 2), hu,
    ⟨by positivity, (herr N le_rfl).trans (min_le_right _ _)⟩, ?_⟩
  simpa [he] using hu'


end MMPCheck.Projective
end

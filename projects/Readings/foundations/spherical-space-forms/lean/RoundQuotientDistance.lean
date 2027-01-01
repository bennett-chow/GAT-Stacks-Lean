/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import AngularDistance
import DifferentialGeometry.Geometry.Metric.DistancePullback
import DifferentialGeometry.Geometry.Metric.Quotient
import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.DeckCovering
import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.RoundMetricDescent
import DifferentialGeometry.Topology.Manifold.InverseFunction.ContDiffOn

/-! # Ambient Riemannian distance on a round quotient

The projection has the descended metric. We project paths for the upper bound
and use the smooth Riemannian path lifting inequality for the lower bound.
-/

noncomputable section
set_option autoImplicit false

namespace DifferentialGeometry.Geometry.RoundSphereQuotient

open Function Set InnerProductGeometry
open _root_.Metric
open scoped _root_.Manifold ContDiff ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)] [NeZero n]

/-- The projection with its actual descended round metric is a smooth local
diffeomorphism at every lift, including points outside the chosen section. -/
theorem proj_isLocalDiffeomorph (D : RoundSphereQuotient E n) :
    IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ D.proj := by
  intro x
  let L := mfderiv (𝓡 n) (𝓡 n) D.proj x
  have hinj : Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro v hv
    by_contra hne
    have hpos := (roundMetric (E := E) (n := n)).pos x v hne
    have heq := D.gQuot_inner_proj x v v
    change L v = 0 at hv
    change D.gQuot.inner (D.proj x) (L v) (L v) = _ at heq
    rw [hv] at heq
    exact hpos.ne' (heq.symm.trans (by simp))
  let A := (L.toLinearMap.linearEquivOfInjective hinj rfl).toContinuousLinearEquiv
  exact Topology.Manifold.isLocalDiffeomorphAt_of_contMDiffOn_of_hasMFDerivAt_equiv
    D.proj D.proj_smooth.contMDiffOn isOpen_univ x (mem_univ _) A
    (D.proj_smooth.mdifferentiableAt (by simp)).hasMFDerivAt
-- End of proj_isLocalDiffeomorph

/-- The ambient Riemannian distance between two projected points is the
infimum of the intrinsic spherical distances from one lift to every lift of
the other point. -/
theorem edist_proj_eq_iInf_deck (D : RoundSphereQuotient E n)
    (x y : sphere (0 : E) 1) :
    riemannianEDistOf D.gQuot (D.proj x) (D.proj y) =
      ⨅ γ : D.Γ, riemannianEDistOf (roundMetric (E := E) (n := n)) x (γ • y) := by
  let g := roundMetric (E := E) (n := n)
  have hloc := D.proj_isLocalDiffeomorph
  have hpull : localPullMetric D.gQuot D.proj hloc = g := by
    apply SmoothRiemannianMetric.ext_inner
    intro z v w
    rw [localPullMetric_inner]
    exact D.gQuot_inner_proj z v w
  apply le_antisymm
  · apply le_iInf
    intro γ
    have h := Metric.edistOf_le_of_quad_of_localDiffeomorph g D.gQuot D.proj hloc
      (c := 1) zero_lt_one (fun z v => by rw [D.gQuot_inner_proj, one_mul]) x (γ • y)
    rw [show D.proj (γ • y) = D.proj y from D.proj_smul γ y] at h
    simpa using h
  · apply le_edistOf_of_coveringMap_localPullMetric g D.gQuot hloc D.isCoveringMap_proj hpull
    intro z hz
    obtain ⟨γ, rfl⟩ := D.proj_eq_iff_mem_orbit.mp hz
    exact iInf_le _ γ
-- End of edist_proj_eq_iInf_deck

/-- A deck transformation attains the distance since the orbit is finite. -/
theorem exists_deck_realizing_edist (D : RoundSphereQuotient E n)
    (x y : sphere (0 : E) 1) :
    ∃ γ : D.Γ, riemannianEDistOf D.gQuot (D.proj x) (D.proj y) =
      riemannianEDistOf (roundMetric (E := E) (n := n)) x (γ • y) ∧
      ∀ δ : D.Γ, riemannianEDistOf (roundMetric (E := E) (n := n)) x (γ • y) ≤
        riemannianEDistOf (roundMetric (E := E) (n := n)) x (δ • y) := by
  let f (γ : D.Γ) := riemannianEDistOf (roundMetric (E := E) (n := n)) x (γ • y)
  obtain ⟨γ, hγ⟩ := Finite.exists_min f
  exact ⟨γ, (D.edist_proj_eq_iInf_deck x y).trans
    (le_antisymm (iInf_le f γ) (le_iInf hγ)), hγ⟩
-- End of exists_deck_realizing_edist

local notation "Eucl" k => EuclideanSpace ℝ (Fin k)
local notation "Sphere" k => sphere (0 : Eucl (k + 1)) 1

private local instance sphereDimension (k : ℕ) : Fact (Module.finrank ℝ (Eucl (k + 1)) = k + 1) :=
  ⟨by simp⟩

/-- For the unit round sphere in Euclidean coordinates the orbit distances
are precisely the central angles, interpreted as extended nonnegative reals. -/
theorem edist_proj_eq_iInf_angle {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    (D : RoundSphereQuotient (EuclideanSpace ℝ (Fin (k + 1))) k) (x y : Sphere k) :
    riemannianEDistOf D.gQuot (D.proj x) (D.proj y) =
      ⨅ γ : D.Γ, ENNReal.ofReal (angle x.val (γ • y : Sphere k).val) := by
  rw [D.edist_proj_eq_iInf_deck]
  exact iInf_congr (fun γ => riemannianEDistOf_roundMetric_eq_angle hk x (γ • y))
-- End of edist_proj_eq_iInf_angle

/-- A specific pair retains its upstairs distance exactly when its chosen
second lift is closest among all translates. The distance is ambient in
both the source and target. -/
theorem edist_proj_eq_iff_closest_lift (D : RoundSphereQuotient E n)
    (u v : sphere (0 : E) 1) :
    riemannianEDistOf D.gQuot (D.proj u) (D.proj v) =
      riemannianEDistOf (roundMetric (E := E) (n := n)) u v ↔
      ∀ γ : D.Γ, riemannianEDistOf (roundMetric (E := E) (n := n)) u v ≤
        riemannianEDistOf (roundMetric (E := E) (n := n)) u (γ • v) := by
  let f (γ : D.Γ) := riemannianEDistOf (roundMetric (E := E) (n := n)) u (γ • v)
  rw [D.edist_proj_eq_iInf_deck]
  constructor
  · exact fun heq γ => heq.symm.trans_le (iInf_le f γ)
  · intro hmin
    refine le_antisymm ?_ (le_iInf hmin)
    simpa only [f, one_smul] using iInf_le f 1
-- End of edist_proj_eq_iff_closest_lift

end DifferentialGeometry.Geometry.RoundSphereQuotient

/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Geometry.Metric.Distance.Ball
import RicciFlow.CheegerNaber2015.Slicing.Coverage.FlowHit
import RicciFlow.CheegerNaber2015.Slicing.ImageVolume
import RicciFlow.Geometry.Metric.CompleteFlowDisplacement

/-! Confinement and exact translation along a trajectory of the lifted field. -/

noncomputable section

open Bundle Manifold Set Filter MeasureTheory
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry

open Analysis.ODE Geometry.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- A bound on the speed and the initial radius confines the trajectory for the whole unit time. -/
theorem mapsTo_curveAt_unitInterval_ball (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hc : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ X)
    {p z : M} {τ C : ℝ} (hτ : 0 ≤ τ) (hC : 0 ≤ C) (hR : τ + C < 1)
    (hz : z ∈ riemannianBallOf g p τ)
    (hspeed : ∀ y, Real.sqrt (g.inner y (X y) (X y)) ≤ C) :
    MapsTo (curveAt X hc z) (Icc (0 : ℝ) 1) (riemannianBallOf g p 1) := by
  intro t ht
  have hd := riemannianEDistOf_curveAt_le g X hc hC hspeed z 0 t
  rw [curveAt_zero, sub_zero, abs_of_nonneg ht.1] at hd
  have hmove := hd.trans (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hC ht.2))
  apply (riemannianEDistOf_triangle g p z _).trans_lt
  apply (add_le_add (show riemannianEDistOf g p z ≤ ENNReal.ofReal τ from hz.le) hmove).trans_lt
  rw [← ENNReal.ofReal_add hτ hC]
  exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hR

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- A missed translate forces the inner weight to vanish somewhere on the actual trajectory. -/
theorem exists_weight_zero_of_translate_notMem_image
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hc : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ X)
    {D : Set M} {z : M} (hflow : MapsTo (curveAt X hc z) (Icc 0 1) D)
    {k : ℕ} (u : Fin k → M → ℝ) (v : EuclideanSpace ℝ (Fin k)) (q : M → ℝ)
    (hu : ∀ a y, y ∈ D → MDifferentiableAt I 𝓘(ℝ) (u a) y)
    (hproj : ∀ y ∈ D, q y ≠ 0 → ∀ a, mvfderiv I (u a) y (X y) = v a)
    (hmiss : euclideanTuple u z + v ∉ euclideanTuple u '' D) :
    ∃ s ∈ Icc (0 : ℝ) 1, q (curveAt X hc z s) = 0 := by
  by_contra! hpos
  let F := curveAt X hc z
  apply hmiss
  refine ⟨F 1, hflow (by simp), ?_⟩
  apply PiLp.ext
  intro a
  have hd (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) : HasDerivAt (u a ∘ F) (v a) t := by
    rw [uIcc_of_le zero_le_one] at ht
    have he := hasDerivAt_comp_integralCurve_of_mdifferentiableAt
      (curveAt_integralCurve X hc z) (hu a _ (hflow ht))
    exact (hproj _ (hflow ht) (hpos t ht) a) ▸ he
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (intervalIntegrable_const)
  have hh : v a = u a (F 1) - u a z := by simpa [Function.comp_def, F, curveAt_zero] using he
  change u a (F 1) = u a z + v a
  linarith

end DifferentialGeometry

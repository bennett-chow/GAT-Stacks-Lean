/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.Smoothification
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.Comparison
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.Energy
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Mass.Flat

/-! # Exact phase and Hamilton normalization in the mass coordinates -/

set_option autoImplicit false
noncomputable section

open Set Filter Manifold BryantBlueprint
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff Topology

namespace BryantOrbifold

variable {X : Type*} [TopologicalSpace X] {A : Atlas X}
  {g h : RiemannianMetric A} {f : SmoothFunction A}

local notation "δ" => euclideanMetric (E := V)

/-- A Euclidean metric is flat on every uniformizing chart of the original space. -/
theorem EuclideanIsometry.scalar_zero (e : EuclideanIsometry h) (p : X) : h.scalar p = 0 := by
  let F := e.map ∘ (A.chart p).project
  have hF : IsLocalDiffeomorph model model ∞ F := e.smooth_lift p
  have hm : h.lift p = localPullMetric δ F hF := by
    apply SmoothRiemannianMetric.ext_inner
    intro z v w
    rw [localPullMetric_inner]
    exact e.isometric_lift p z v w
  change metricScalarAt (h.lift p) (A.chart p).origin = 0
  rw [hm, metricScalarAt_localPull, euclideanMetric_scalarCurvature]

/-- Strictness of the translated conformal scalar factor identifies the scalar
everywhere. Evaluating at a normalized minimum identifies the translation itself. -/
theorem SolitonEquations.phase_zero_of_flattening (hs : SolitonEquations g f)
    (hmin : ∃ p, f p = 0) {φ B : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hB₀ : B 0 = 1) (hB' : HasDerivAt B (-(1 / 2 : ℝ)) 0) (hB : ∀ z > 0, B z < 1)
    (hflat : ∀ z, 0 ≤ z → 6 * (1 - B z) * (deriv (deriv φ) z + deriv φ z ^ 2) =
      B z * (1 - 6 * deriv φ z)) {c : ℝ} (hc : 0 ≤ c)
    (e : EuclideanIsometry (g.conformal (f.profile (fun z => φ (z + c))
      (hφ.comp (contDiff_id.add contDiff_const))))) : c = 0 ∧ ∀ p, g.scalar p = B (f p) := by
  have hR (p : X) : g.scalar p = B (f p + c) := by
    let x := (A.chart p).origin
    have hf : f.lift p x = f p := congrArg f (A.center p)
    have hscalar := (hs p).scalar_conformal_shift_eq hφ hflat hc x
    have hzero := hscalar.symm.trans (e.scalar_zero p)
    rw [hf] at hzero
    have hd : ContDiff ℝ ∞ (deriv φ) := hφ.deriv'
    have hdd : ContDiff ℝ ∞ (deriv (deriv φ)) := hd.deriv'
    have hA := conformal_coefficient_pos hB₀ hB' hB (hd.differentiable (by simp))
      (hdd.differentiable (by simp) 0) hflat (add_nonneg (hs.potential_nonneg p) hc)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (mul_pos (Real.exp_pos _) hA).ne')
  have hphase : c = 0 := by
    by_contra hne
    obtain ⟨p, hp⟩ := hmin
    have htip : f.lift p (A.chart p).origin = 0 := (congrArg f (A.center p)).trans hp
    have hcrit := BryantComparison.Local.gradient_zero_at_tip (hs p) _ htip
    have hRtip := BryantComparison.Local.scalar_eq_one_of_critical (hs p) _ hcrit
    have hmatch := hR p
    rw [hp, zero_add] at hmatch
    exact (hB c (lt_of_le_of_ne hc (Ne.symm hne))).ne (hmatch.symm.trans hRtip)
  exact ⟨hphase, fun p => by simpa only [hphase, add_zero] using hR p⟩

/-- Transport the original potential energy into the Euclidean coordinates furnished
by rigidity for the conformally modified metric. -/
theorem EuclideanIsometry.originalMetric_energy (exponent : SmoothFunction A)
    (e : EuclideanIsometry (g.conformal exponent)) (u : SmoothFunction A) (p : X) :
    normGradSqFun (e.originalMetric exponent) (e.euclideanFunction u) (e.map p) =
      g.energy u p := by
  let Ψ := e.map ∘ (A.chart p).project
  let z := (A.chart p).origin
  have hloc : IsLocalDiffeomorphAt model model ∞ Ψ z := e.smooth_lift p z
  have h := normGradSqFun_eq_of_pullback_inner (g.lift p) (e.originalMetric exponent) Ψ z
    (hloc.mdifferentiableAt (by simp)) (e.originalMetric_pullback exponent p z)
    (hloc.mfderivToContinuousLinearEquiv (by simp)).surjective (e.euclideanFunction u)
    ((e.euclideanFunction u).contMDiff.mdifferentiable (by simp) _)
  have he : e.euclideanFunction u ∘ Ψ = u.lift p := funext fun y => e.euclideanFunction_apply u _
  have hz : Ψ z = e.map p := congrArg e.map (A.center p)
  rw [he, hz] at h
  exact h.symm

/-- Undoing the same conformal profile in the mass coordinates exactly recovers the
constant Euclidean metric upon reconformalization. -/
theorem EuclideanIsometry.conformal_originalMetric (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (e : EuclideanIsometry (g.conformal (f.profile φ hφ))) :
    δ = conformalMetricOfContDiff (e.originalMetric (f.profile φ hφ))
      (fun y => φ (e.euclideanFunction f y))
        (hφ.contMDiff.comp (e.euclideanFunction f).contMDiff) := by
  apply SmoothRiemannianMetric.ext_inner
  intro y v w
  change (δ).inner y v w = Real.exp (2 * φ (f (e.map.symm y))) *
    (Real.exp (2 * -φ (f (e.map.symm y))) * (δ).inner y v w)
  rw [← mul_assoc, ← Real.exp_add]
  simp

end BryantOrbifold

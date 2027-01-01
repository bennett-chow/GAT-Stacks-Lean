/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Soliton.Canonical

/-! # Translating a transverse level by the complete steady soliton action -/
noncomputable section
open Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow.Soliton DifferentialGeometry.Analysis.ODE
open scoped Manifold ContDiff Topology
namespace BryantBlueprint.SteadyTranslation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
  (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
  (hc : RiemannianMetricComplete (I := I) g) (hs : gradientRicciSoliton g f 0)
local notation "Φ" => canonicalFlowDiffeomorph g f 0 hc hs
local notation "G" => canonicalMetricFamily g f 0 hc hs

/-- Composition in the unscaled physical canonical flow. -/
theorem action (a b : ℝ) (x : M) : Φ b (Φ a x) = Φ (a + b) x := by
  simp only [canonicalFlowDiffeomorph_apply, canonicalFlowMap]
  exact (curveAt_add _ ((gradFun_contMDiff_total_section g f.contMDiff).of_le (by simp))
    _ x a b).symm

/-- Each canonical time curve is an integral curve of the physical gradient. -/
theorem orbit_hasMFDerivAt (a : ℝ) (x : M) :
    HasMFDerivAt 𝓘(ℝ) I (fun r : ℝ => Φ r x) a
      ((1 : ℝ →L[ℝ] ℝ).smulRight (gradFun g f (Φ a x))) := by
  have he : (fun r : ℝ => Φ r x) = (fun r => canonicalFlowMap g f 0 hc hs r x) :=
    funext fun _ => canonicalFlowDiffeomorph_apply _ _ _ _ _ _ _
  rw [he, canonicalFlowDiffeomorph_apply]
  exact curveAt_integralCurve _ _ x a

/-- The physical action carries the gradient at the original point to the
gradient at its translate, even for canonical times diverging along a blowdown. -/
theorem map_gradient (a : ℝ) (x : M) :
    mfderiv I I (Φ a) x (gradFun g f x) = gradFun g f (Φ a x) := by
  let z := Φ 0 x
  have hz : z = x := by simp [z, canonicalFlowDiffeomorph_zero]
  have h₁ := ((Φ a).contMDiff.mdifferentiable (by simp) z).hasMFDerivAt.comp 0
    (orbit_hasMFDerivAt g f hc hs 0 x)
  have h₂ := (orbit_hasMFDerivAt g f hc hs (0 + a) x).comp 0
    ((hasDerivAt_id (0 : ℝ)).add_const a).hasFDerivAt.hasMFDerivAt
  have he : (fun r : ℝ => Φ a (Φ r x)) = (fun r : ℝ => Φ (r + a) x) :=
    funext fun r => action g f hc hs r a x
  change HasMFDerivAt _ _ (fun r : ℝ => Φ a (Φ r x)) _ _ at h₁
  rw [he] at h₁
  have hh := congrArg (fun L : ℝ →L[ℝ] TangentSpace I (Φ a z) => L 1)
    (h₁.mfderiv.symm.trans h₂.mfderiv)
  change mfderiv I I (Φ a) (Φ 0 x) ((1 : ℝ) • gradFun g f (Φ 0 x)) =
    ((1 : ℝ) * 1) • gradFun g f (Φ (0 + a) x) at hh
  rw [one_mul, one_smul, one_smul, zero_add] at hh
  exact (congrArg (fun u : M => (mfderiv I I (Φ a) u (gradFun g f u) : E)) hz.symm).trans hh

/-- Exact comparison between translating tangential and axial vectors at physical
time `s/d` and evaluating the canonical metric at rescaled parabolic time `d*s`.
The normalization of the vector field is inverse length. -/
theorem translated_inner {d : ℝ} (hd : 0 < d) (s : ℝ) (x : M)
    (v w : TangentSpace I x) (a b : ℝ) :
    d ^ 2 * g.inner (Φ (s / d) x)
      (mfderiv I I (Φ (s / d)) x v + (a / d) • gradFun g f (Φ (s / d) x))
      (mfderiv I I (Φ (s / d)) x w + (b / d) • gradFun g f (Φ (s / d) x)) =
    d ^ 2 * (G ((d * s) / d ^ 2)).inner x
      (v + (a / d) • gradFun g f x) (w + (b / d) • gradFun g f x) := by
  rw [show (d * s) / d ^ 2 = s / d by field_simp]
  have hinner (u z : TangentSpace I x) :
      (G (s / d)).inner x u z = g.inner (Φ (s / d) x)
        (mfderiv I I (Φ (s / d)) x u) (mfderiv I I (Φ (s / d)) x z) := by
    rw [canonicalMetricFamily_eq _ _ _ _ _ (by simp [canonicalTimeDomain]), canonicalMetric_inner]
    have hp : canonicalFlowParameter 0 = id := funext fun _ => canonicalFlowParameter_of_zero
    rw [hp, id_eq, zero_mul, sub_zero, one_mul]
    exact congrArg (fun y => g.inner y
      (mfderiv I I (Φ (s / d)) x u) (mfderiv I I (Φ (s / d)) x z))
      (canonicalFlowDiffeomorph_apply g f 0 hc hs (s / d) x).symm
  have hvec (u : TangentSpace I x) (r : ℝ) :
      mfderiv I I (Φ (s / d)) x (u + r • gradFun g f x) =
        mfderiv I I (Φ (s / d)) x u + r • gradFun g f (Φ (s / d) x) := by
    rw [map_add, map_smul, map_gradient]
  rw [hinner, hvec, hvec]

end BryantBlueprint.SteadyTranslation

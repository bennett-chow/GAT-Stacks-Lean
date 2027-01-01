/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.GroundState
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.RadialTruncation
import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion

/-! # Smooth norm truncation of a tangent field

The fiber map commutes with parallel orthogonal identifications. Its radial
and tangential differential eigenvalues give a pointwise contraction of the
Levi-Civita energy for a general Riemannian metric.
-/

noncomputable section
open Bundle Set Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.DivergenceTheorem

namespace BryantBlueprint

private theorem radial_energy_algebra {a d s p z : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hp : 0 ≤ p) (hz : z ^ 2 ≤ s * p)
    (hb : 0 ≤ a + 2 * s * d) (hb' : a + 2 * s * d ≤ 1) :
    a ^ 2 * p + 4 * d * (a + d * s) * z ^ 2 ≤ p := by
  by_cases hc : 0 ≤ 4 * d * (a + d * s)
  · have h := mul_le_mul_of_nonneg_left hz hc
    have h' := mul_le_mul_of_nonneg_right ((sq_le_sq₀ hb zero_le_one).mpr hb') hp
    nlinarith only [h, h']
  · have h := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hc) (sq_nonneg z)
    have h' := mul_le_mul_of_nonneg_right ((sq_le_sq₀ ha zero_le_one).mpr ha') hp
    nlinarith only [h, h']

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [NeZero (Module.finrank ℝ E)]
local notation "Vec" => Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯

omit [NeZero (Module.finrank ℝ E)] in
/-- Smoothly clip a tangent field without increasing the covariant energy density.
The truncated field equals the original where its norm is at most `K`. -/
theorem exists_clipped_vector_field (g : SmoothRiemannianMetric I M) (W : Vec)
    {K : ℝ} (hK : 0 < K) :
    ∃ c : C^∞⟮I, M; ℝ⟯, ∀ x, let n := Real.sqrt (g.inner x (W x) (W x))
      0 ≤ c x ∧ c x ≤ 1 ∧ c x * n ≤ K + 1 ∧ (n ≤ K → c x = 1) ∧
        (K ≤ n → K ≤ c x * n) ∧
        vectorDerivativePairing g (smoothSmul c c.contMDiff W) (smoothSmul c c.contMDiff W) x ≤
          vectorDerivativePairing g W W x := by
  obtain ⟨a, ha, ha'⟩ := exists_smooth_radial_truncation hK
  let q := vectorPairing g W W
  let c : C^∞⟮I, M; ℝ⟯ := ⟨a ∘ q, ha.contMDiff.comp q.contMDiff⟩
  refine ⟨c, fun x => ?_⟩
  have hs : 0 ≤ q x := metric_inner_self_nonneg g x _
  obtain ⟨ha0, ha1, hb0, hb1, hmax, hfix, hmin⟩ := ha' (q x) hs
  refine ⟨ha0, ha1, hmax, hfix, hmin, ?_⟩
  let A := (LeviCivita g) W x
  have hq (v : TangentSpace I x) : mvfderiv I q x v = 2 * g.inner x (W x) (A v) := by
    have hh := (LeviCivita_isMetricCompatible g).mvfderiv_inner v
      W.mdifferentiableAt W.mdifferentiableAt
    change mvfderiv I (fun y => g.inner y (W y) (W y)) x v = _
    rw [hh, g.symm x ((LeviCivita g) W x v)]
    change g.inner x (W x) (A v) + g.inner x (W x) (A v) = _
    ring
  have hc (v : TangentSpace I x) : mvfderiv I c x v =
      2 * deriv a (q x) * g.inner x (W x) (A v) := by
    have hd := (ha.differentiable (by simp) (q x)).hasDerivAt.hasFDerivAt.hasMFDerivAt.comp x
      ((q.contMDiff x).mdifferentiableAt (by simp)).hasMFDerivAt
    change mfderiv I 𝓘(ℝ, ℝ) (a ∘ (q : M → ℝ)) x v = _
    rw [hd.mfderiv]
    change mvfderiv I q x v * deriv a (q x) = _
    rw [hq]
    ring
  apply Finset.sum_le_sum
  intro i _
  let v := smoothOrthoFrame g x i x
  have he : (LeviCivita g) (smoothSmul c c.contMDiff W) x v =
      c x • A v + mvfderiv I c x v • W x :=
    congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x => L v)
      ((LeviCivita g).isCovariantDerivativeOnUniv.leibniz W.mdifferentiableAt
        ((c.contMDiff x).mdifferentiableAt (by simp)))
  have hpos := metric_inner_self_nonneg g x (A v)
  have hsz := Riemannian.abs_inner_le_sqrt_mul_sqrt g x (W x) (A v)
  have hn := mul_nonneg (Real.sqrt_nonneg (g.inner x (W x) (W x)))
    (Real.sqrt_nonneg (g.inner x (A v) (A v)))
  have hz := (sq_le_sq₀ (abs_nonneg _) hn).mpr hsz
  rw [sq_abs, mul_pow, Real.sq_sqrt (metric_inner_self_nonneg g x (W x)), Real.sq_sqrt hpos] at hz
  have h := radial_energy_algebra ha0 ha1 hpos hz hb0 hb1
  change g.inner x ((LeviCivita g) (smoothSmul c c.contMDiff W) x v)
    ((LeviCivita g) (smoothSmul c c.contMDiff W) x v) ≤ _
  rw [he, hc]
  simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul, g.symm x (A v) (W x)]
  change _ ≤ g.inner x (A v) (A v)
  change (a (q x)) ^ 2 * _ + 4 * deriv a (q x) * (a (q x) + deriv a (q x) * q x) * _ ≤ _ at h
  dsimp only [c, Function.comp_apply, ContMDiffMap.coeFn_mk]
  change (a (q x)) ^ 2 * _ + 4 * deriv a (q x) *
    (a (q x) + deriv a (q x) * g.inner x (W x) (W x)) * _ ≤ _ at h
  nlinarith only [h]

end BryantBlueprint

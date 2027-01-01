/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SolitonTranslatedAnchorDistortion

/-! # Axial calibration for an unnormalized steady soliton -/
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace BryantBlueprint.SteadyTranslation
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
  (hc : RiemannianMetricComplete (I := I) g) (hsol : gradientRicciSoliton g f 0)
local notation "Φ" => canonicalFlowDiffeomorph g f 0 hc hsol
local notation "G" => canonicalMetricFamily g f 0 hc hsol

/-- Measure the axis in units of the limiting physical gradient norm α.
The true metric, physical dilation, canonical action and original clock stay fixed. -/
theorem calibrated_anchor_distortion (i : N → M) (hi : ContMDiff J I ∞ i)
    {c : ℝ} (hlevel : ∀ z, f (i z) = c) {α d : ℝ} (hα : 0 < α) (hd : 0 < d) {T K : ℝ}
    (z : N) (s a : ℝ) (v : TangentSpace J z) (hsmall : d * |s| ≤ α * T)
    (hRic : ∀ q ∈ Icc (-(T / d ^ 2)) (T / d ^ 2), ∀ V : TangentSpace I (i z),
      |ricciTensor (G q) (i z) V V| ≤ (K * d ^ 2) * (G q).inner (i z) V V) :
    let ψ := fun q : ℝ × N => Φ (q.1 / (α*d)) (i q.2)
    let W := mfderiv J I i z v
    let X := gradFun g f (i z)
    let A := d ^ 2 * g.inner (i z) W W + a ^ 2 * (g.inner (i z) X X / α ^ 2)
    let Z := mfderiv (𝓘(ℝ).prod J) I ψ (s,z) (a,v)
    let B := d ^ 2 * g.inner (ψ (s,z)) Z Z
    B ≤ Real.exp (2 * (K/α) * d * |s|) * A ∧ A ≤ Real.exp (2 * (K/α) * d * |s|) * B := by
  let ψ := fun q : ℝ × N => Φ (q.1 / (α*d)) (i q.2)
  let W := mfderiv J I i z v
  let X := gradFun g f (i z)
  let Z := mfderiv (𝓘(ℝ).prod J) I ψ (s,z) (a,v)
  have hT : α^2*T / (α*d)^2 = T/d^2 := by field_simp
  have hK : K/α^2 * (α*d)^2 = K*d^2 := by field_simp
  have he : 2*(K/α^2)*(α*d)*|s| = 2*(K/α)*d*|s| := by field_simp
  have hs : α*d*|s| ≤ α^2*T := by nlinarith only [mul_le_mul_of_nonneg_left hsmall hα.le]
  have h := translated_anchor_distortion g f hc hsol i hi hlevel (mul_pos hα hd)
    (T := α^2*T) (K := K/α^2) z s a v hs (by simpa only [hT,hK] using hRic)
  let A := d ^ 2 * g.inner (i z) W W + a ^ 2 * (g.inner (i z) X X / α ^ 2)
  let B := d ^ 2 * g.inner (ψ (s,z)) Z Z
  have hA : (α*d)^2 * g.inner (i z) W W + a^2 * g.inner (i z) X X = α^2*A := by
    dsimp only [A]
    field_simp
  have hB : (α*d)^2 * g.inner (ψ (s,z)) Z Z = α^2*B := by dsimp only [B]; ring
  change (α*d)^2 * g.inner (ψ (s,z)) Z Z ≤ Real.exp _ *
      ((α*d)^2 * g.inner (i z) W W + a^2 * g.inner (i z) X X) ∧
    (α*d)^2 * g.inner (i z) W W + a^2 * g.inner (i z) X X ≤
      Real.exp _ * ((α*d)^2 * g.inner (ψ (s,z)) Z Z) at h
  rw [he,hA,hB] at h
  change B ≤ Real.exp _ * A ∧ A ≤ Real.exp _ * B
  constructor
  · apply (le_of_mul_le_mul_left _ (sq_pos_of_pos hα) : B ≤ _)
    simpa only [mul_left_comm] using h.1
  · apply (le_of_mul_le_mul_left _ (sq_pos_of_pos hα) : A ≤ _)
    simpa only [mul_left_comm] using h.2

end BryantBlueprint.SteadyTranslation

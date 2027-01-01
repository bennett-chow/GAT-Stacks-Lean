/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SolitonTranslatedLevel

/-! # A single translated marking for the entire buffered parabolic interval -/
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Soliton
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

private theorem inner_physical (t : ℝ) (x : M) (v w : TangentSpace I x) :
    (G t).inner x v w = g.inner (Φ t x) (mfderiv I I (Φ t) x v) (mfderiv I I (Φ t) x w) := by
  rw [canonicalMetricFamily_eq _ _ _ _ _ (by simp [canonicalTimeDomain]), canonicalMetric_inner]
  have hp : canonicalFlowParameter 0 = id := funext fun _ => canonicalFlowParameter_of_zero
  rw [hp, id_eq, zero_mul, sub_zero, one_mul]
  exact congrArg (fun y => g.inner y (mfderiv I I (Φ t) x v) (mfderiv I I (Φ t) x w))
    (canonicalFlowDiffeomorph_apply g f 0 hc hs t x).symm

/-- Pulling back a canonical time slice by the steady action adds the physical
translation time. The spatial marking itself is independent of canonical time. -/
theorem pullback_canonical (t r : ℝ) (x : M) (v w : TangentSpace I x) :
    (G t).inner (Φ r x) (mfderiv I I (Φ r) x v) (mfderiv I I (Φ r) x w) =
      (G (r + t)).inner x v w := by
  have hcompose : (Φ t : M → M) ∘ Φ r = Φ (r + t) := funext fun _ => action g f hc hs r t _
  have hd (a : TangentSpace I x) :
      mfderiv I I (Φ t) (Φ r x) (mfderiv I I (Φ r) x a) = mfderiv I I (Φ (r+t)) x a := by
    have hh := mfderiv_comp x ((Φ t).contMDiff.mdifferentiable (by simp) (Φ r x))
      ((Φ r).contMDiff.mdifferentiable (by simp) x)
    rw [hcompose] at hh
    exact congrArg (fun L : E →L[ℝ] E => L a) hh.symm
  rw [inner_physical, inner_physical, hd, hd]
  exact congrArg (fun y => g.inner y (mfderiv I I (Φ (r+t)) x v) (mfderiv I I (Φ (r+t)) x w))
    (action g f hc hs r t x)

variable {E' H' L : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace L] [ChartedSpace H' L]

/-- The actual metric at every parabolic time of one marked translated tube.
All terms on the right are evaluated at the original marked leaf, with time
shift `d*s` in the parabolically rescaled clock. -/
theorem translated_level_parabolic_metric (i : L → M) (hi : ContMDiff J I ∞ i)
    {d : ℝ} (hd : 0 < d) (t s : ℝ) (z : L) (a b : ℝ) (v w : TangentSpace J z) :
    let ψ := fun q : ℝ × L => Φ (q.1 / d) (i q.2)
    d ^ 2 * (G (t / d ^ 2)).inner (ψ (s,z))
      (mfderiv (𝓘(ℝ).prod J) I ψ (s,z) (a,v))
      (mfderiv (𝓘(ℝ).prod J) I ψ (s,z) (b,w)) =
    d ^ 2 * (G ((t + d * s) / d ^ 2)).inner (i z)
      (mfderiv J I i z v + (a / d) • gradFun g f (i z))
      (mfderiv J I i z w + (b / d) • gradFun g f (i z)) := by
  dsimp only
  rw [mfderiv_translated_level g f hc hs i hi, mfderiv_translated_level g f hc hs i hi]
  have hvec (u : TangentSpace I (i z)) (r : ℝ) :
      mfderiv I I (Φ (s / d)) (i z) u + r • gradFun g f (Φ (s / d) (i z)) =
        mfderiv I I (Φ (s / d)) (i z) (u + r • gradFun g f (i z)) := by
    rw [map_add, map_smul, map_gradient]
  rw [hvec, hvec, pullback_canonical]
  have ht : s / d + t / d ^ 2 = (t + d * s) / d ^ 2 := by
    apply (eq_div_iff (pow_ne_zero 2 hd.ne')).mpr
    field_simp
    ring
  rw [ht]

end BryantBlueprint.SteadyTranslation

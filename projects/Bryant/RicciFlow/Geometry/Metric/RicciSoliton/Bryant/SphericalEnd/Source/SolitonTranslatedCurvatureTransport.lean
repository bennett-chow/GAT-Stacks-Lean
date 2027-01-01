/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SolitonTranslatedParabolic
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.LocalPullback

/-! # Exact physical curvature transport along the axial soliton action -/
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
namespace BryantBlueprint.SteadyTranslation
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
  (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
  (hc : RiemannianMetricComplete (I := I) g) (hsol : gradientRicciSoliton g f 0)
local notation "Φ" => canonicalFlowDiffeomorph g f 0 hc hsol
local notation "G" => canonicalMetricFamily g f 0 hc hsol

/-- Every genuine covariant curvature norm at a translated label equals its
value on the central worldline at the parabolically displaced time. -/
theorem translated_curvature_norm {d : ℝ} (hd : 0 < d) (t s : ℝ) (x : M) (k : ℕ) :
    curvDerivNorm k (scaleMetric (d ^ 2) (sq_pos_of_pos hd) (G (t / d ^ 2))) (Φ (s/d) x) =
      curvDerivNorm k (scaleMetric (d ^ 2) (sq_pos_of_pos hd) (G ((t+d*s) / d ^ 2))) x := by
  let A := scaleMetric (d ^ 2) (sq_pos_of_pos hd) (G (t / d ^ 2))
  let Ψ := Φ (s/d)
  have ht : s/d + t/d ^ 2 = (t+d*s)/d ^ 2 := by field_simp; ring
  have hg : localPullMetric A Ψ Ψ.isLocalDiffeomorph =
      scaleMetric (d ^ 2) (sq_pos_of_pos hd) (G ((t+d*s) / d ^ 2)) := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [localPullMetric_inner,scaleMetric_inner]
    change d ^ 2 * (G (t/d ^ 2)).inner (Φ (s/d) x) (mfderiv I I (Φ (s/d)) x v)
      (mfderiv I I (Φ (s/d)) x w) = _
    rw [pullback_canonical,ht,scaleMetric_inner]
  rw [← hg]
  exact (curvDerivNorm_localPullMetric A Ψ Ψ.isLocalDiffeomorph k x).symm

/-- Bounds on a finite buffered family of central worldlines propagate
unchanged to every finite translated slab. The threshold stage depends on
the requested axial width, and the bound and time buffer do not. -/
theorem eventually_translated_curvature_bound {N : Type*} (i : ℕ → N → M) (k : ℕ)
    (d : ℕ → ℝ) (hd : ∀ n, 0 < d n) (hzero : Tendsto d atTop (𝓝 0))
    {a b δ C : ℝ} (hδ : 0 < δ)
    (hRm : ∀ᶠ n in atTop, ∀ t ∈ Icc (a - δ) (b + δ), ∀ z,
      curvDerivNorm k (scaleMetric ((d n) ^ 2) (sq_pos_of_pos (hd n)) (G (t / (d n) ^ 2)))
        (i n z) ≤ C) (A : ℝ) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc a b, ∀ s : ℝ, |s| ≤ A → ∀ z,
      curvDerivNorm k (scaleMetric ((d n) ^ 2) (sq_pos_of_pos (hd n)) (G (t / (d n) ^ 2)))
        (Φ (s / d n) (i n z)) ≤ C := by
  have ht : Tendsto (fun n => d n * A) atTop (𝓝 0) := by simpa using hzero.mul_const A
  filter_upwards [ht.eventually_lt_const hδ,hRm] with n hn hR
  intro t ht s hs z
  rw [translated_curvature_norm g f hc hsol (hd n)]
  have hab : |d n*s| ≤ δ := by
    rw [abs_mul,abs_of_pos (hd n)]
    exact (mul_le_mul_of_nonneg_left hs (hd n).le).trans hn.le
  apply hR
  exact ⟨by linarith [ht.1, (abs_le.mp hab).1], by linarith [ht.2, (abs_le.mp hab).2]⟩

end BryantBlueprint.SteadyTranslation

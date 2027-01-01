/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RoundLimitVolume
import RoundSphericalQuotientVolume

/-! # The round curvature selected by preserving the total volume -/

noncomputable section
set_option autoImplicit false

namespace RicciFlow.RoundCurvatureScale

open Filter MeasureTheory Set Module
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The volume of a closed connected three-manifold and its fundamental group
give the numerical value of the positive constant curvature of its metric. -/
theorem curvature_of_round_volume (hdim : finrank ℝ E = 3) (g : SmoothRiemannianMetric I M)
    (p : M) {K : ℝ} (hK : 0 < K)
    (hsec : ∀ (x : M) (v w : TangentSpace I x), LinearIndependent ℝ ![v, w] →
      Riemannian.sectionalCurvature g x v w = K) :
    K = (2 * Real.pi ^ 2 /
      (Nat.card (FundamentalGroup M p) * (riemannianVolumeMeasure I M g).real univ)) ^
      (2 / 3 : ℝ) := by
  let μ := riemannianVolumeMeasure I M g
  let d : ℝ := Nat.card (FundamentalGroup M p)
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  have hvol : 0 < μ.real univ := measureReal_univ_pos
  have h := real_volume_of_constant_positive_sectional_curvature hdim g p hK hsec
  change μ.real univ = 2 * Real.pi ^ 2 / (Real.sqrt K ^ 3 * d) at h
  have hd : d ≠ 0 := by
    intro hz
    rw [hz, mul_zero, div_zero] at h
    exact hvol.ne' h
  have he : 2 * Real.pi ^ 2 / (d * μ.real univ) = Real.sqrt K ^ 3 := by
    apply (div_eq_iff (mul_ne_zero hd hvol.ne')).mpr
    have h' := (eq_div_iff (mul_ne_zero (by positivity) hd)).mp h
    linarith only [h']
  change K = (2 * Real.pi ^ 2 / (d * μ.real univ)) ^ (2 / 3 : ℝ)
  rw [he, ← Real.rpow_natCast_mul (Real.sqrt_nonneg K) 3 (2 / 3)]
  norm_num [Real.sq_sqrt hK.le]
-- End of curvature_of_round_volume

/-- If a volume-preserving family converges uniformly in two-sided metric
bounds to a positive constant-curvature metric, its preserved volume fixes
the curvature of the limit on every plane. -/
theorem curvature_of_volume_preserving_limit {J : Type*} {l : Filter J} [l.NeBot]
    (hdim : finrank ℝ E = 3) (g : SmoothRiemannianMetric I M)
    (h : J → SmoothRiemannianMetric I M) (q : J → ℝ) {V : ℝ}
    (hvol : ∀ᶠ i in l, (riemannianVolumeMeasure I M (h i)).real univ = V)
    (hq : Tendsto q l (𝓝 1)) (hqpos : ∀ᶠ i in l, 0 < q i)
    (hbounds : ∀ᶠ i in l, ∀ (x : M) (v : TangentSpace I x),
      (h i).inner x v v ≤ q i * g.inner x v v ∧ g.inner x v v ≤ q i * (h i).inner x v v)
    {K : ℝ} (hK : 0 < K)
    (hsec : ∀ (x : M) (v w : TangentSpace I x), LinearIndependent ℝ ![v, w] →
      Riemannian.sectionalCurvature g x v w = K) (p : M) :
    ∀ (x : M) (v w : TangentSpace I x), LinearIndependent ℝ ![v, w] →
      Riemannian.sectionalCurvature g x v w =
        (2 * Real.pi ^ 2 / (Nat.card (FundamentalGroup M p) * V)) ^ (2 / 3 : ℝ) := by
  have hlim := RoundLimitVolume.volume_tendsto_of_metric_bounds g h q hq hqpos hbounds univ
  have hV : (riemannianVolumeMeasure I M g).real univ = V :=
    tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hvol.mono fun _ h => h.symm))
  intro x v w hvw
  rw [hsec x v w hvw, ← hV]
  exact curvature_of_round_volume hdim g p hK hsec
-- End of curvature_of_volume_preserving_limit

end RicciFlow.RoundCurvatureScale

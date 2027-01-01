/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.MovingCurvatureQuadratic

/-! # Limits of the full curvature form at scalar-normalized centers -/
noncomputable section
open Set Filter Bundle Manifold MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Convex DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
universe u v
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

/-- A nonnegative curvature operator at the smooth limit center detects the sign
of any converging curvature evaluation on bounded finite sums of simple bivectors
at the original centers. The vectors themselves may rotate with the sequence. -/
theorem CenteredSmoothFlowChart.quadratic_limit_nonneg
    {G : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {x : ℕ → M}
    {a b r R s : ℝ} {hab : a ≤ b} (c : CenteredSmoothFlowChart G x a b hab r R)
    (hs : s ∈ Icc a b)
    (hcone : metricAlgebraicCurvatureTensorAt (c.flow.base.metric s) c.domain.basepoint ∈
      algebraicCurvatureOperatorNonnegativeCone)
    {d : ℕ} (A : Fin d → ℝ) (V W : (n : ℕ) → Fin d → TangentSpace 𝓘(ℝ, E) (x n))
    {B D : ℝ} (hB : ∀ᶠ n in atTop, ∀ i, (G n s).inner (x n) (V n i) (V n i) ≤ B ∧
      (G n s).inner (x n) (W n i) (W n i) ≤ B)
    (hD : Tendsto (fun n => algebraicCurvatureOperatorQuadraticEval
      (metricAlgebraicCurvatureTensorAt (G n s) (x n)) A (V n) (W n)) atTop (𝓝 D)) : 0 ≤ D := by
  classical
  let y := c.domain.basepoint
  let g₀ := c.flow.base.metric s
  let gₙ := fun n => localPullMetric (G (c.seq n) s) (c.chartMap n) (c.localDiffeo n)
  let e := fun n => (c.localDiffeo n).mfderivToContinuousLinearEquiv (by simp) y
  let U : (n : ℕ) → Fin d → TangentSpace 𝓘(ℝ, E) (c.chartMap n y) :=
    fun n => V (c.seq n)
  let Z : (n : ℕ) → Fin d → TangentSpace 𝓘(ℝ, E) (c.chartMap n y) :=
    fun n => W (c.seq n)
  let v := fun n i => (e n).symm (U n i)
  let w := fun n i => (e n).symm (Z n i)
  have hdv (n : ℕ) (u : TangentSpace 𝓘(ℝ, E) (c.chartMap n y)) :
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (c.chartMap n) y ((e n).symm u) = u := by
    rw [← (c.localDiffeo n).mfderivToContinuousLinearEquiv_coe (by simp)]
    exact (e n).apply_symm_apply u
  have hu := c.metricConvergence hs
  let K : Set (Fin d → TangentSpace 𝓘(ℝ, E) y) :=
    Set.pi univ (fun _ => {u | g₀.inner y u u ≤ 2*B})
  have hK : IsCompact K := isCompact_univ_pi
    (fun _ => (sectionalPointMetricData g₀ y).isCompact_inner_self_le (2*B))
  have hbounded : ∀ᶠ n in atTop, (v n,w n) ∈ K ×ˢ K := by
    filter_upwards [c.seq_strict.tendsto_atTop.eventually hB,
      (hu {y} isCompact_singleton 0).eventually_quadratic_bounds isCompact_singleton
        (by norm_num : (0 : ℝ) < 1/2)] with n hb hq
    have ht (i : Fin d) :
        (G (c.seq n) s).inner (c.chartMap n y) (U n i) (U n i) ≤ B ∧
        (G (c.seq n) s).inner (c.chartMap n y) (Z n i) (Z n i) ≤ B := by
      dsimp only [U,Z,y]
      rw [c.center_eq]
      exact hb i
    have hb' (i : Fin d) : (gₙ n).inner y (v n i) (v n i) ≤ B ∧
        (gₙ n).inner y (w n i) (w n i) ≤ B := by
      simpa only [gₙ,v,w,localPullMetric_inner,hdv] using ht i
    constructor
    · intro i _
      have h := (hq y (mem_singleton _) (v n i)).1
      change (1-1/2)*(g₀.inner y (v n i) (v n i)) ≤ (gₙ n).inner y (v n i) (v n i) at h
      change g₀.inner y (v n i) (v n i) ≤ 2*B
      linarith [(hb' i).1]
    · intro i _
      have h := (hq y (mem_singleton _) (w n i)).1
      change (1-1/2)*(g₀.inner y (w n i) (w n i)) ≤ (gₙ n).inner y (w n i) (w n i) at h
      change g₀.inner y (w n i) (w n i) ≤ 2*B
      linarith [(hb' i).2]
  obtain ⟨p,_,k,hk,hl⟩ := (hK.prod hK).isSeqCompact.subseq_of_frequently_in hbounded.frequently
  have hvk : Tendsto (v ∘ k) atTop (𝓝 p.1) := continuous_fst.continuousAt.tendsto.comp hl
  have hwk : Tendsto (w ∘ k) atTop (𝓝 p.2) := continuous_snd.continuousAt.tendsto.comp hl
  have hlim := moving_curvature_quadratic_tendsto (hu {y} isCompact_singleton 2)
    hk.tendsto_atTop A (v ∘ k) (w ∘ k) p.1 p.2 hvk hwk
  have hnat (n : ℕ) : algebraicCurvatureOperatorQuadraticEval
      (metricAlgebraicCurvatureTensorAt (gₙ n) y) A (v n) (w n) =
      algebraicCurvatureOperatorQuadraticEval
        (metricAlgebraicCurvatureTensorAt (G (c.seq n) s) (x (c.seq n)))
        A (V (c.seq n)) (W (c.seq n)) := by
    change (∑ i, ∑ j, A i * A j * metricRm04StandardAt _ y (v n i) (w n i) (w n j) (v n j)) =
      ∑ i, ∑ j, A i * A j * metricRm04StandardAt _ _ _ _ _ _
    simp only [gₙ,v,w,metricRm04StandardAt_localPullMetric,hdv]
    simp only [U,Z,y]
    rw [c.center_eq n]
  have hlim' := hD.comp (c.seq_strict.comp hk).tendsto_atTop
  have heq := tendsto_nhds_unique hlim (hlim'.congr (fun n => (hnat (k n)).symm))
  rw [← heq]
  exact (mem_algebraicCurvatureOperatorNonnegativeCone.mp hcone) d A p.1 p.2

end RicciFlow.VolumeDichotomy


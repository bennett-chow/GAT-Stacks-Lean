/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.CompactCurvatureBounds
import DifferentialGeometry.Geometry.Curvature.RiemannPerturbation
import DifferentialGeometry.Geometry.Metric.Convergence.Curvature.Scalar

/-! Uniform actual curvature transfer from fixed-reference metric jets. -/
noncomputable section
open Set Filter Function DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- Uniform scalar and full Riemann evaluation convergence on a compact slab.
The vectors are arbitrary model-unit vectors, with no chosen finite frame. -/
theorem eventually_uniform_scalar_Rm_lt
    (R : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (G : ℕ → ℝ → SmoothRiemannianMetric I M) {a b : ℝ} (hab : a ≤ b)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2,(g z.1).inner z.2⟩ : Bundle.TotalSpace
        (E →L[ℝ] E →L[ℝ] ℝ) (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Icc a b ×ˢ univ))
    {C : Set M} (hC : IsCompact C)
    (hconv : ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop, ∀ t ∈ Icc a b,
      metricDerivNormSupOn C 2 (G j t) (g t) R < η)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ t ∈ Icc a b, ∀ x ∈ C,
      |metricScalarAt (G j t) x - metricScalarAt (g t) x| < ε ∧
      ∀ u v w z : TangentSpace I x,
        (g t).inner x u u = 1 → (g t).inner x v v = 1 →
        (g t).inner x w w = 1 → (g t).inner x z z = 1 →
        |metricRm04StandardAt (G j t) x u v w z -
          metricRm04StandardAt (g t) x u v w z| < ε := by
  obtain ⟨B,hB,hbound⟩ := exists_compact_curvature_bound g isCompact_Icc hg hC 0
  let n : ℝ := Module.finrank ℝ E
  let K : ℝ := n^2 * B
  let A : ℝ := n^2 * (864+2*K) + (360+B)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hK : 0 ≤ K := mul_nonneg (sq_nonneg _) hB
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hcoeff : 0 ≤ n^2 * (864+2*K) := by positivity
  let δ := min (1 / (2*(n+1))) (ε/(A+1))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδhalf : δ ≤ 1/2 := (min_le_left _ _).trans (by
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).2
    nlinarith)
  have hnδ : n*δ ≤ 1/2 := by
    have hd := min_le_left (1/(2*(n+1))) (ε/(A+1))
    have hh : δ*(2*(n+1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp hd
    nlinarith
  have hbudget : A*δ < ε := by
    have hd : δ*(A+1) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith
  filter_upwards [eventually_relative_metric_jets_lt R g G hab hg hC 2 hconv hδ] with j hj
  intro t ht x hx
  have hjet (k : ℕ) (hk : k ≤ 2) := (hj t ht x hx k hk).le
  have hRm : Real.sqrt (normSq0S (g t) x 4 (metricRm04At (g t) x)) ≤ B :=
    hbound t ht x hx
  have hRic (v : TangentSpace I x) : |ricciTensor (g t) x v v| ≤ K*(g t).inner x v v := by
    have hv0 : 0 ≤ (g t).inner x v v := by
      by_cases hv : v = 0
      · simp [hv]
      · exact ((g t).pos x v hv).le
    exact (ricciTensor_abs_le_curvature_norm (g t) x v).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRm (sq_nonneg _)) hv0)
  constructor
  · have hs := metricScalar_difference_le_relative_two_jets (g t) (G j t) x
      hδ.le (hδhalf.trans (by norm_num)) hnδ hjet hRic
    exact hs.trans_lt ((mul_le_mul_of_nonneg_right (by dsimp [A]; linarith :
      n^2*(864+2*K) ≤ A) hδ.le).trans_lt hbudget)
  · intro u v w z hu hv hw hz
    have hr := abs_metricRm04_sub_le_of_small_metric_derivatives
      (G j t) (g t) x hδhalf hjet u v w z
    have hop := sqrt_inner_riemannOp_le (g t) x u v w
    simp only [hu,hv,hw,hz,Real.sqrt_one,mul_one] at hr hop
    have hopB := hop.trans hRm
    have hb : δ*(360+B) < ε :=
      (mul_le_mul_of_nonneg_left (by dsimp [A]; linarith : 360+B ≤ A) hδ.le).trans_lt
        (by simpa only [mul_comm] using hbudget)
    exact hr.trans_lt ((mul_le_mul_of_nonneg_left (by linarith :
      360 + Real.sqrt ((g t).inner x (riemannOp (LeviCivita (g t)) x u v w)
        (riemannOp (LeviCivita (g t)) x u v w)) ≤ 360+B) hδ.le).trans_lt hb)
end RicciFlow.VolumeDichotomy

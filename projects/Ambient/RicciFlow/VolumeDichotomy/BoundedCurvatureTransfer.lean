/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.UniformCurvatureTransfer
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

/-- The full curvature tensor norm tends uniformly to zero in the moving model metric. -/
theorem eventually_uniform_Rm_tensor_norm_lt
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
      Real.sqrt (normSq0S (g t) x 4 (metricRm04At (G j t) x - metricRm04At (g t) x)) < ε := by
  obtain ⟨B,hB,hbound⟩ := exists_compact_curvature_bound g isCompact_Icc hg hC 0
  let A : ℝ := (Module.finrank ℝ E : ℝ)^2 * (B+360)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let δ := min (1/2) (ε/(A+1))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hbudget : A*δ < ε := by
    have h := (le_div_iff₀ (by positivity : 0 < A+1)).mp (min_le_right (1/2) (ε/(A+1)))
    change δ*(A+1) ≤ ε at h
    nlinarith
  filter_upwards [eventually_relative_metric_jets_lt R g G hab hg hC 2 hconv hδ] with j hj
  intro t ht x hx
  have hh := metricRm04_difference_norm_le_of_metricDerivNorm_le (g t) (G j t) x
    (min_le_left (1/2) (ε/(A+1))) (fun k hk => (hj t ht x hx k hk).le)
  have hRm : Real.sqrt (normSq0S (g t) x 4 (metricRm04At (g t) x)) ≤ B := hbound t ht x hx
  calc
    _ ≤ (Module.finrank ℝ E : ℝ)^2 * δ * (B+360) := hh.trans
      (mul_le_mul_of_nonneg_left (by linarith :
        Real.sqrt (normSq0S (g t) x 4 (metricRm04At (g t) x))+360 ≤ B+360) (by positivity))
    _ = A*δ := by dsimp [A]; ring
    _ < ε := hbudget

omit [I.Boundaryless] [T2Space M] [BoundarylessManifold I M] in
/-- Tensor evaluation on arbitrary bounded vectors, including zero vectors. -/
theorem tensor04_abs_apply_le_of_sq_lengths_le
    (g : SmoothRiemannianMetric I M) (x : M) (T : Tensor0SSpace 4 I x)
    {B : ℝ} (hB : 1 ≤ B) (v : Fin 4 → TangentSpace I x)
    (hv : ∀ k, g.inner x (v k) (v k) ≤ B) :
    |T v| ≤ Real.sqrt (normSq0S g x 4 T) * B^4 := by
  obtain ⟨b,hb⟩ := exists_orthonormal_basis g x
  have h := abs_apply_le_sqrt_normSq0S g x 4 b hb T v
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hroot (k : Fin 4) : Real.sqrt (g.inner x (v k) (v k)) ≤ B :=
    (Real.sqrt_le_iff).2 ⟨hB0,(hv k).trans (by nlinarith)⟩
  have hp : (∏ k : Fin 4, Real.sqrt (g.inner x (v k) (v k))) ≤ B^4 := by
    calc
      _ ≤ ∏ _k : Fin 4, B := Finset.prod_le_prod₀
        (fun _ _ => Real.sqrt_nonneg _) (fun k _ => hroot k)
      _ = _ := by simp
  exact h.trans (mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg _))

/-- Compact uniform curvature comparison for four-tuples with a fixed squared-length bound. -/
theorem eventually_uniform_scalar_Rm_bounded_lt
    (R : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (G : ℕ → ℝ → SmoothRiemannianMetric I M) {a b : ℝ} (hab : a ≤ b)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2,(g z.1).inner z.2⟩ : Bundle.TotalSpace
        (E →L[ℝ] E →L[ℝ] ℝ) (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Icc a b ×ˢ univ))
    {C : Set M} (hC : IsCompact C)
    (hconv : ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop, ∀ t ∈ Icc a b,
      metricDerivNormSupOn C 2 (G j t) (g t) R < η)
    {B ε : ℝ} (hB : 1 ≤ B) (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ t ∈ Icc a b, ∀ x ∈ C,
      |metricScalarAt (G j t) x - metricScalarAt (g t) x| < ε ∧
      ∀ v : Fin 4 → TangentSpace I x, (∀ k, (g t).inner x (v k) (v k) ≤ B) →
        |metricRm04StandardAt (G j t) x (v 0) (v 1) (v 2) (v 3) -
          metricRm04StandardAt (g t) x (v 0) (v 1) (v 2) (v 3)| < ε := by
  let η := ε/(B^4+1)
  have hη : 0 < η := by dsimp [η]; positivity
  have hbudget : η*B^4 < ε := by
    have h : η*(B^4+1) = ε := div_mul_cancel₀ _ (by positivity)
    nlinarith
  filter_upwards [eventually_uniform_scalar_Rm_lt R g G hab hg hC hconv hε,
    eventually_uniform_Rm_tensor_norm_lt R g G hab hg hC hconv hη] with j hj hnorm
  intro t ht x hx
  refine ⟨(hj t ht x hx).1,?_⟩
  intro v hv
  have hb := tensor04_abs_apply_le_of_sq_lengths_le (g t) x
    (metricRm04At (G j t) x - metricRm04At (g t) x) hB v hv
  have heq : v = vec4 (v 0) (v 1) (v 2) (v 3) := by
    funext k; fin_cases k <;> rfl
  have hb' : |metricRm04StandardAt (G j t) x (v 0) (v 1) (v 2) (v 3) -
      metricRm04StandardAt (g t) x (v 0) (v 1) (v 2) (v 3)| ≤
      Real.sqrt (normSq0S (g t) x 4 (metricRm04At (G j t) x - metricRm04At (g t) x)) * B^4 := by
    rw [congrArg (fun V => (metricRm04At (G j t) x - metricRm04At (g t) x) V) heq,
      sub_apply] at hb
    simpa only [← metricRm04StandardAt_apply] using hb
  exact hb'.trans_lt
    ((mul_le_mul_of_nonneg_right (hnorm t ht x hx).le (by positivity)).trans_lt hbudget)

end RicciFlow.VolumeDichotomy

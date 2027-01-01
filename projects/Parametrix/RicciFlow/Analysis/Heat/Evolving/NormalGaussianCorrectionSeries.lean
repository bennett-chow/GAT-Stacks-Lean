/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalOrderedGaussian
import RicciFlow.Analysis.Heat.GaussianCorrectionMajorant

/-!
# Uniform summation of the actual alternating geometric correction terms

The original finite parametrix is reordered into later-endpoint-first form
and zero-truncated only outside the closed carrier and positive-gap domain.
The diagonal singularity does not require a pointwise bound on the seed.
-/
set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry.Metric.Family
open HeatKernel
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g

variable [PreconnectedSpace M] [NeZero (Module.finrank ℝ E)]

/-- The alternating term of the original seeded residual series, with both
time and spatial endpoint pairs as its parameter. -/
def NormalParametrixAtlas.seededCorrectionTerm
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (d : NormalParametrixAtlas b g (fun _ _ => 0) J₀ J)
    (N : ℕ) (a z : ℝ) (k : ℕ) (p : (ℝ × ℝ) × (M × M)) : ℝ :=
  (-1 : ℝ) ^ (k + 1) * d.seededResidualTerm b q g N a z k (p.1.2, p.2.1) (p.1.1, p.2.2)

/-- The actual alternating geometric correction series is absolutely and
uniformly convergent on the entire positive-gap closed slab, and its sum
retains one fixed Gaussian and the first residual time power. This theorem
does not yet identify that sum with the previously constructed heat potential. -/
theorem NormalParametrixAtlas.seededCorrectionSeries_gaussian
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b g (fun _ _ => 0) J₀ J) {N : ℕ}
    (hN : (0 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)
    {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀) (haz : a < z) :
    ∃ B ≥ 1, ∃ c > 0, ∃ A ≥ 1,
      (∀ p : (ℝ × ℝ) × (M × M), a ≤ p.1.1 → p.1.1 < p.1.2 → p.1.2 ≤ z →
        Summable (fun k => d.seededCorrectionTerm b q g N a z k p) ∧
        Summable (fun k => ‖d.seededCorrectionTerm b q g N a z k p‖) ∧
        ‖∑' k, d.seededCorrectionTerm b q g N a z k p‖ ≤
          B * (A * B * 2 ^ ((Module.finrank ℝ E : ℝ) / 2)) *
            Real.exp ((A * B * 2 ^ ((Module.finrank ℝ E : ℝ) / 2)) * (z - a) ^ (N + 1)) *
              (p.1.2 - p.1.1) ^ (N + 1) *
                riemannianGaussian q (2 * c) (p.1.2 - p.1.1) p.2.1 p.2.2) ∧
      TendstoUniformlyOn
        (fun l p => ∑ k ∈ Finset.range l, d.seededCorrectionTerm b q g N a z k p)
        (fun p => ∑' k, d.seededCorrectionTerm b q g N a z k p) atTop
        {p : (ℝ × ℝ) × (M × M) | a ≤ p.1.1 ∧ p.1.1 < p.1.2 ∧ p.1.2 ≤ z} := by
  obtain ⟨B, hB, c, hc, A, hA, hb⟩ :=
    d.seededResidualTerm_gaussian_bound b q g hJ₀ hJ hg hN hKJ hJJ₀ haz
  let S : Set ((ℝ × ℝ) × (M × M)) :=
    {p | a ≤ p.1.1 ∧ p.1.1 < p.1.2 ∧ p.1.2 ≤ z}
  let h (p : (ℝ × ℝ) × (M × M)) := p.1.2 - p.1.1
  let G (p : (ℝ × ℝ) × (M × M)) := riemannianGaussian q (2 * c) (h p) p.2.1 p.2.2
  let v := d.seededCorrectionTerm b q g N a z
  have hv (k : ℕ) (p : (ℝ × ℝ) × (M × M)) (hp : p ∈ S) :
      ‖v k p‖ ≤ gaussianCorrectionCoefficient A B ((Module.finrank ℝ E : ℝ) / 2)
        (N + 1) (h p) k * G p := by
    simpa only [v, seededCorrectionTerm, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul, gaussianCorrectionCoefficient, h, G] using
      hb k p.1.1 p.1.2 hp.1 hp.2.1 hp.2.2 p.2.1 p.2.2
  have hh (p : (ℝ × ℝ) × (M × M)) (hp : p ∈ S) : 0 < h p := sub_pos.mpr hp.2.1
  have hT (p : (ℝ × ℝ) × (M × M)) (hp : p ∈ S) : h p ≤ z - a := sub_le_sub hp.2.2 hp.1
  have hG (p : (ℝ × ℝ) × (M × M)) (hp : p ∈ S) : 0 ≤ G p := by
    exact mul_nonneg (Real.rpow_nonneg (hh p hp).le _) (Real.exp_pos _).le
  refine ⟨B, hB, c, hc, A, hA, ?_, ?_⟩
  · intro p has hst htz
    have hp : p ∈ S := ⟨has, hst, htz⟩
    exact norm_tsum_le_gaussianCorrection (zero_le_one.trans hA) (zero_le_one.trans hB)
      (by positivity) (hh p hp).le (hT p hp) (hG p hp) (N + 1) (fun k => v k p)
      (fun k => hv k p hp)
  · let : PseudoMetricSpace M := q.toPseudoMetricSpace
    have hm : (Module.finrank ℝ E : ℝ) / 2 ≤ (N + 1 : ℕ) := by
      push_cast
      linarith
    have hD (p : (ℝ × ℝ) × (M × M)) (hp : p ∈ S) :
        h p ^ (N + 1) * G p ≤ (z - a) ^ (((N + 1 : ℕ) : ℝ) -
          (Module.finrank ℝ E : ℝ) / 2) := by
      exact pow_mul_metricGaussian_le (show 0 < 2 * c by positivity)
        (hh p hp) (hT p hp) hm p.2.1 p.2.2
    exact tendstoUniformlyOn_gaussianCorrection (zero_le_one.trans hA) (zero_le_one.trans hB)
      (by positivity) (N + 1) h G S (fun p hp => (hh p hp).le) hT hG hD v hv

end HeatParametrix

/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.OriginalVectorOperatorTolerance

/-! Vanishing original Gram errors give sharp differential bounds on varying manifolds. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Operator Geometry.Connection Geometry.Curvature
  Integral.Measure Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Vanishing original squared Gram errors and Ricci lower errors give an
actual uniform 1+eta differential bound on every original unit ball, for an
arbitrary sequence of complete manifolds with a fixed dimensional model. -/
theorem eventually_original_vector_operator_le_one_add
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E) (k : ℕ)
    (δ : ℕ → ℝ) (hδ : ∀ i, 0 ≤ δ i) (hδzero : Tendsto δ atTop (𝓝 0))
    (hRic : ∀ i, ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) 2)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-δ i)))
    (v : ∀ i, M i → EuclideanSpace ℝ (Fin k))
    (hv : ∀ i, ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞ (v i)
      (riemannianBallOf (g i) (o i) 2))
    (hharm : ∀ i a x, x ∈ riemannianBallOf (g i) (o i) 2 →
      laplacian (LeviCivita (g i)) (g i) (fun y => v i y a) x = 0) :
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    (∀ i a b, IntegrableOn (fun x =>
      ((g i).inner x (gradFun (g i) (fun y => v i y a) x)
        (gradFun (g i) (fun y => v i y b) x) - if a = b then 1 else 0) ^ 2)
      (riemannianBallOf (g i) (o i) 2) (riemannianVolumeMeasure I (M i) (g i))) →
    (∀ i a b, (∫ x in riemannianBallOf (g i) (o i) 2,
      ((g i).inner x (gradFun (g i) (fun y => v i y a) x)
        (gradFun (g i) (fun y => v i y b) x) - if a = b then 1 else 0) ^ 2
          ∂riemannianVolumeMeasure I (M i) (g i)) ≤
      (δ i) ^ 2 * (riemannianVolumeMeasure I (M i) (g i)).real
        (riemannianBallOf (g i) (o i) 2)) →
    letI : ∀ i, RiemannianBundle (TangentSpace I : M i → Type _) :=
      fun i => ⟨(g i).toRiemannianMetric⟩
    ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop, ∀ x ∈ riemannianBallOf (g i) (o i) 1,
      ‖(show TangentSpace I x →L[ℝ] EuclideanSpace ℝ (Fin k) from
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (v i) x)‖ ≤ 1 + η := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  intro hGi hG
  let : ∀ i, RiemannianBundle (TangentSpace I : M i → Type _) :=
    fun i => ⟨(g i).toRiemannianMetric⟩
  intro η hη
  obtain ⟨ε, hε, _, hgood⟩ := exists_pos_original_vector_operator_tolerance (I := I) hn k hη
  filter_upwards [hδzero.eventually (gt_mem_nhds hε)] with i hi
  have hRicε : ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) 2)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-ε)) := by
    intro x hx w
    have hcoef := mul_le_mul_of_nonneg_left (neg_le_neg hi.le)
      (Nat.cast_nonneg (Module.finrank ℝ E - 1) : 0 ≤ ((Module.finrank ℝ E - 1 : ℕ) : ℝ))
    exact (mul_le_mul_of_nonneg_right hcoef (metric_inner_self_nonneg (g i) x w)).trans
      (hRic i x hx w)
  have hGε (a b : Fin k) : (∫ x in riemannianBallOf (g i) (o i) 2,
      ((g i).inner x (gradFun (g i) (fun y => v i y a) x)
        (gradFun (g i) (fun y => v i y b) x) - if a = b then 1 else 0) ^ 2
          ∂riemannianVolumeMeasure I (M i) (g i)) ≤
      ε ^ 2 * (riemannianVolumeMeasure I (M i) (g i)).real
        (riemannianBallOf (g i) (o i) 2) :=
    (hG i a b).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (hδ i) hi.le 2) measureReal_nonneg)
  exact hgood (M i) (g i) (hg i) (o i) hRicε (v i) (hv i) (hharm i) (hGi i) hGε
end DifferentialGeometry

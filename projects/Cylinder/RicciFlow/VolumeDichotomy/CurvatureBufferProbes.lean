/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.CurvatureScaleProbes
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Open

/-! # Testing arbitrary finite bivectors through a partial comparison map -/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]

/-- The error on four vectors of bounded squared lengths controls every
quadratic evaluation on any fixed finite sum of bivectors. The allowed
length bound can tend to infinity arbitrarily slowly. -/
theorem exists_buffered_curvature_probes
    (g : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (Φ : ℕ → PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M N ∞) (y : ℕ → M) (z : ℕ → N)
    (hy : ∀ᶠ i in atTop, y i ∈ (Φ i).source ∧ Φ i (y i) = z i)
    (L δ : ℕ → ℝ) (hL : Tendsto L atTop atTop) (hδ : Tendsto δ atTop (𝓝 0))
    (hcomp : ∀ᶠ i in atTop,
      let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ i) (y i)
      (∀ u, (g i).inner (y i) u u ≤ 4 * (G i).inner (Φ i (y i)) (d u) (d u)) ∧
      ∀ v : Fin 4 → TangentSpace 𝓘(ℝ, E) (y i),
        (∀ k, (g i).inner (y i) (v k) (v k) ≤ L i) →
        |metricRm04StandardAt (G i) (Φ i (y i)) (d (v 0)) (d (v 1)) (d (v 2)) (d (v 3)) -
          metricRm04StandardAt (g i) (y i) (v 0) (v 1) (v 2) (v 3)| ≤ δ i)
    {n : ℕ} (A : Fin n → ℝ) (V W : (i : ℕ) → Fin n → TangentSpace 𝓘(ℝ, E) (z i))
    {B D : ℝ} (hb : ∀ᶠ i in atTop, ∀ k, (G i).inner (z i) (V i k) (V i k) ≤ B ∧
      (G i).inner (z i) (W i k) (W i k) ≤ B)
    (ht : Tendsto (fun i => algebraicCurvatureOperatorQuadraticEval
      (metricAlgebraicCurvatureTensorAt (G i) (z i)) A (V i) (W i)) atTop (𝓝 D)) :
    ∃ v w : (i : ℕ) → Fin n → TangentSpace 𝓘(ℝ, E) (y i),
      (∀ᶠ i in atTop, ∀ k, (g i).inner (y i) (v i k) (v i k) ≤ 4*B ∧
        (g i).inner (y i) (w i k) (w i k) ≤ 4*B) ∧
      Tendsto (fun i => algebraicCurvatureOperatorQuadraticEval
        (metricAlgebraicCurvatureTensorAt (g i) (y i)) A (v i) (w i)) atTop (𝓝 D) := by
  let d := fun i => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ i) (y i)
  let v := fun i k => (d i).inverse (V i k)
  let w := fun i k => (d i).inverse (W i k)
  have hi : ∀ᶠ i in atTop, ∀ k, d i (v i k) = V i k ∧ d i (w i k) = W i k := by
    filter_upwards [hy] with i hi
    have hinv := ((Φ i).isLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ hi.1).isInvertible_mfderiv
      infty_ne_zero
    exact fun k => ⟨hinv.self_apply_inverse _,hinv.self_apply_inverse _⟩
  have hlen : ∀ᶠ i in atTop, ∀ k, (g i).inner (y i) (v i k) (v i k) ≤ 4*B ∧
      (g i).inner (y i) (w i k) (w i k) ≤ 4*B := by
    filter_upwards [hy,hcomp,hb,hi] with i h hp hb' hii
    intro k
    have hv := hp.1 (v i k)
    have hw := hp.1 (w i k)
    change _ ≤ 4 * (G i).inner (Φ i (y i)) (d i (v i k)) (d i (v i k)) at hv
    change _ ≤ 4 * (G i).inner (Φ i (y i)) (d i (w i k)) (d i (w i k)) at hw
    rw [(hii k).1,h.2] at hv
    rw [(hii k).2,h.2] at hw
    exact ⟨hv.trans (mul_le_mul_of_nonneg_left (hb' k).1 (by norm_num)),
      hw.trans (mul_le_mul_of_nonneg_left (hb' k).2 (by norm_num))⟩
  refine ⟨v,w,hlen,?_⟩
  let c := fun i (a b : Fin n) => metricRm04StandardAt (G i) (z i) (V i a) (W i a) (W i b) (V i b)
  let m := fun i (a b : Fin n) => metricRm04StandardAt (g i) (y i) (v i a) (w i a) (w i b) (v i b)
  have hsub (a b : Fin n) : Tendsto (fun i => c i a b - m i a b) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hδ
    filter_upwards [hy,hi,hlen,hL.eventually_ge_atTop (4*B),hcomp] with i h hii hl hB hp
    let tuple := ![v i a,w i a,w i b,v i b]
    have htuple (k : Fin 4) : (g i).inner (y i) (tuple k) (tuple k) ≤ L i := by
      fin_cases k
      · exact (hl a).1.trans hB
      · exact (hl a).2.trans hB
      · exact (hl b).2.trans hB
      · exact (hl b).1.trans hB
    have htup := hp.2 tuple htuple
    change |metricRm04StandardAt (G i) (Φ i (y i)) (d i (v i a)) (d i (w i a))
      (d i (w i b)) (d i (v i b)) - m i a b| ≤ δ i at htup
    rw [(hii a).1,(hii a).2,(hii b).2,(hii b).1,h.2] at htup
    exact htup
  have hdiff : Tendsto (fun i => ∑ a, ∑ b, A a*A b*(c i a b - m i a b)) atTop (𝓝 0) := by
    simpa only [mul_zero,Finset.sum_const_zero] using
      (tendsto_finsetSum Finset.univ fun a _ =>
        tendsto_finsetSum Finset.univ fun b _ => (hsub a b).const_mul (A a*A b))
  change Tendsto (fun i => ∑ a, ∑ b, A a*A b*c i a b) atTop (𝓝 D) at ht
  change Tendsto (fun i => ∑ a, ∑ b, A a*A b*m i a b) atTop (𝓝 D)
  simpa only [mul_sub,Finset.sum_sub_distrib,sub_sub_cancel,sub_zero] using ht.sub hdiff

end RicciFlow.VolumeDichotomy


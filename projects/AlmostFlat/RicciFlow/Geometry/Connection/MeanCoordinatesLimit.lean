/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Connection.BilinearCoordinatesGauge
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Convergence of the actual mean tensors from summable geometric residuals

Full gauge transport preserves mean coefficient coordinates. The sharp genuine
projection estimate therefore turns summable geometric residuals into a Cauchy
sequence of actual mean tensors, with an explicit series-tail error.
-/

noncomputable section
open Bundle ContinuousLinearMap Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open DifferentialForm Geometry.Hodge.Frame
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Summable actual residuals against the transported preceding mean construct
the limiting negative mean tensor. Both the mean and its limiting coefficients
are the original geometric constructions; convergence is an output. -/
theorem exists_meanCoordinates_limit_of_summable_residual
    (g : ℕ → SmoothRiemannianMetric I M)
    (X : ℕ → ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : ∀ n, IsLocalFrameOn I E ∞ (fun i x => X n i x) Set.univ)
    (horth : ∀ n x i j, (g n).inner x (X n i x) (X n j x) = if i = j then 1 else 0)
    (φ : ℕ → ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I x)
    (hφ : ∀ n, ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x => (⟨x, (φ n x).toContinuousLinearMap⟩ : TotalSpace (E →L[ℝ] E)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x))))
    (hg : ∀ n, g (n + 1) = (g n).gaugeMetric (φ n) (hφ n))
    (hX : ∀ n i x, X (n + 1) i x = (φ n x).symm (X n i x))
    (α : ℕ → ι → DifferentialForm I M 2)
    (t : ℕ → ℝ) (ht : Summable t)
    (hres : ∀ n x, orderedBilinearNorm ((g (n + 1)).inner x) (fun i => X (n + 1) i x)
      (frameTensor (X (n + 1)) (α (n + 1)) x -
        (frameTensorMeanProjection (g n) (X n) (hframe n) (horth n) (α n)
          ).gaugeBilinear (φ n) (hφ n) x) ≤ t n)
    (b : M) :
    let Bn := fun n => -metricFrameBilinearCoordinates (g n) (X n) (hframe n) (horth n) b
      (frameTensorMeanProjection (g n) (X n) (hframe n) (horth n) (α n) b)
    ∃ B : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι,
      Tendsto Bn atTop (𝓝 B) ∧ ∀ n, ‖Bn n - B‖ ≤ ∑' k, t (n + k) := by
  intro Bn
  have : CompleteSpace (EuclideanSpace ℝ ι →L[ℝ]
      EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) := FiniteDimensional.complete ℝ _
  have hs (n : ℕ) : dist (Bn n) (Bn n.succ) ≤ t n := by
    have hYo : ∀ x i j, ((g n).gaugeMetric (φ n) (hφ n)).inner x
        (X (n + 1) i x) (X (n + 1) j x) = if i = j then 1 else 0 := by
      simpa only [← hg n] using horth (n + 1)
    have hh := norm_meanCoordinates_sub_le_gauge_residual
      (g n) (X n) (X (n + 1)) (hframe n) (horth n) (φ n) (hφ n) (hX n)
      (hframe (n + 1)) hYo (α n) (α (n + 1))
      (by simpa only [← hg n] using hres n) b
    simpa only [Nat.succ_eq_add_one, dist_eq_norm, Bn, neg_sub_neg, ← hg n] using hh
  have hc : CauchySeq Bn := cauchySeq_of_dist_le_of_summable (f := Bn) t hs ht
  obtain ⟨B, hB⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨B, hB, ?_⟩
  intro n
  simpa only [dist_eq_norm] using dist_le_tsum_of_dist_le_of_tendsto (f := Bn) t hs ht hB n

end DifferentialGeometry

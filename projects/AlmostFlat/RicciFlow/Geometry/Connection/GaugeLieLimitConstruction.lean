/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Connection.MeanCoordinatesLimit
import RicciFlow.Geometry.Connection.GaugeLimitLieIdentities

/-! # Construction of the actual limiting Lie bracket from geometric residuals

The mean tensor and its limit are constructed from the geometric iteration.
Summable residuals give convergence with a series-tail bound, and vanishing
fluctuation gives skewness and Jacobi through the actual coframe equation.
-/

noncomputable section
open Bundle Filter Manifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open DifferentialForm Geometry.Hodge.Frame
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The geometric iteration constructs its actual limiting Lie bracket and
an explicit mean-convergence error. All mean convergence, chart nondegeneracy,
structure equations, skewness and Jacobi are outputs of checked producers. -/
theorem exists_torsion_mean_lie_limit_of_summable_residual
    (g : ℕ → SmoothRiemannianMetric I M)
    (D : ℕ → CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ℕ → ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : ∀ n, IsLocalFrameOn I E ∞ (fun i x => X n i x) Set.univ)
    (horth : ∀ n x i j, (g n).inner x (X n i x) (X n j x) = if i = j then 1 else 0)
    (hD : ∀ n i x, D n (X n i) x = 0)
    (φ : ℕ → ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I x)
    (hφ : ∀ n, ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x => (⟨x, (φ n x).toContinuousLinearMap⟩ : TotalSpace (E →L[ℝ] E)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x))))
    (hg : ∀ n, g (n + 1) = (g n).gaugeMetric (φ n) (hφ n))
    (hX : ∀ n i x, X (n + 1) i x = (φ n x).symm (X n i x))
    (δ : ℕ → ℝ) (hδ0 : ∀ n, 0 ≤ δ n) (hδ : ∀ n, δ n ≤ 1 / 2)
    (hsmall : ∀ n x v,
      Real.sqrt ((g n).inner x (φ n x v - v) (φ n x v - v)) ≤
        δ n * Real.sqrt ((g n).inner x v v)) (hsum : Summable δ)
    (t : ℕ → ℝ) (ht : Summable t)
    (hres : ∀ n x, ContinuousLinearMap.orderedBilinearNorm
      ((g (n + 1)).inner x) (fun i => X (n + 1) i x)
      ((D (n + 1)).torsion x -
        (frameTensorMeanProjection (g n) (X n) (hframe n) (horth n)
          (frameTorsionForm (g n) (X n))).gaugeBilinear (φ n) (hφ n) x) ≤ t n)
    (b : M)
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hfluct : ∀ n x, ContinuousLinearMap.orderedBilinearNorm
      ((g n).inner x) (fun i => X n i x)
      ((D n).torsion x - frameTensorMeanProjection (g n) (X n) (hframe n) (horth n)
        (frameTorsionForm (g n) (X n)) x) ≤ ε n) :
    let Bn := fun n => -metricFrameBilinearCoordinates (g n) (X n) (hframe n) (horth n) b
      (frameTensorMeanProjection (g n) (X n) (hframe n) (horth n)
        (frameTorsionForm (g n) (X n)) b)
    ∃ B : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι,
      Tendsto Bn atTop (𝓝 B) ∧ (∀ n, ‖Bn n - B‖ ≤ ∑' k, t (n + k)) ∧
      (∀ a c, B a c = -B c a) ∧
      ∀ a c d, B (B a c) d + B (B c d) a + B (B d a) c = 0 := by
  intro Bn
  obtain ⟨B, hB, htail⟩ := exists_meanCoordinates_limit_of_summable_residual
    g X hframe horth φ hφ hg hX (fun n => frameTorsionForm (g n) (X n)) t ht
    (fun n x => by
      rw [frameTensor_torsionForm (g (n + 1)) (D (n + 1)) (X (n + 1))
        (hframe (n + 1)) (horth (n + 1)) (hD (n + 1))]
      exact hres n x) b
  exact ⟨B, hB, htail, torsion_mean_limit_skew_and_cyclic_jacobi
    g D X hframe horth hD φ hφ hg hX δ hδ0 hδ hsmall hsum b B hB ε hε hfluct⟩

end DifferentialGeometry

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCompactSeedDirectionalTransfer
import RicciFlow.VolumeDichotomy.ClosedCompactSeedLaplacianTransfer

/-! # Uniform transfer of the calibrated compact drift-Laplacian seed -/
noncomputable section
open Set Filter Function Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
  [IsManifold (𝓡 d) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] [SigmaCompactSpace N]

/-- The age times the drift Laplacian of a transplanted smooth seed converges
uniformly on the entire physical slice to the transplant of its limit bracket. -/
theorem closedTangent_compact_seed_weighted_laplacian_comparison
    (G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (g : SmoothRiemannianMetric (𝓡 d) M) (e : ℕ → M → N)
    (he : ∀ i, IsLocalDiffeomorph (𝓡 d) 𝓘(ℝ, E) ∞ (e i)) (hin : ∀ i, Injective (e i))
    (hg : MetricCInfConvergenceOnCompacts (fun i => localPullMetric (G i) (e i) (he i)) g g)
    (Y : ℕ → N → ℝ) (u a : M → ℝ) (hY : ∀ᶠ i in atTop, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (Y i))
    (hu : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ u) (ha : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ a) (hC : HasCompactSupport a)
    (hj : ∀ x : M, MapCInfConvergenceOnCompacts (extChartAt (𝓡 d) x).target
      (fun i => scalarOnE (I := 𝓡 d) x (Y i ∘ e i)) (scalarOnE (I := 𝓡 d) x u))
    {τ ε : ℝ} (hτ : 0 < τ) (pos : 0 < ε) :
    let f i := (e i).extend a 0
    let D i (z : N) := (G i).inner z (gradientFun (G i) (Y i) z) (gradientFun (G i) (f i) z)
    let v (x : M) := g.inner x (gradientFun g u x) (gradientFun g a x)
    let L i := laplacian (LeviCivita (G i)) (G i) (f i)
    let l := laplacian (LeviCivita g) g a
    ∀ᶠ i in atTop, ∀ z, |τ * (L i z - D i z) -
      (e i).extend (fun x => τ * (l x - v x)) 0 z| < ε := by
  intro f D v L l
  let η := (ε / τ) / 2
  have small : 0 < η := half_pos (div_pos pos hτ)
  have scale : τ * (η + η) = ε := by
    dsimp only [η]
    rw [add_halves,mul_comm,div_mul_cancel₀ _ hτ.ne']
  filter_upwards [closedTangent_compact_seed_laplacian_comparison G g e he hin hg a ha hC small,
    closedTangent_compact_seed_directional_comparison G g e he hin hg Y u a hY hu ha hC hj small]
    with i left right z
  have ext (z : N) : (e i).extend (fun x => τ * (l x - v x)) 0 z =
      τ * ((e i).extend l 0 z - (e i).extend v 0 z) := by
    by_cases inside : z ∈ range (e i)
    · obtain ⟨x,rfl⟩ := inside
      simp only [(hin i).extend_apply]
    · simp only [Function.extend_apply' _ _ _ inside,Pi.zero_apply,sub_self,mul_zero]
  rw [ext]
  have iden : τ * (L i z - D i z) - τ * ((e i).extend l 0 z - (e i).extend v 0 z) =
      τ * ((L i z - (e i).extend l 0 z) - (D i z - (e i).extend v 0 z)) := by ring
  rw [iden,abs_mul,abs_of_pos hτ,← scale]
  apply mul_lt_mul_of_pos_left _ hτ
  exact (abs_sub _ _).trans_lt (add_lt_add (left z) (right z))

end RicciFlow.VolumeDichotomy

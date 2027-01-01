import RicciFlow.CheegerNaber2015.CodimensionTwo.AnnularFilling.FiniteFilling
import RicciFlow.CheegerNaber2015.CodimensionTwo.SecondaryBubble.Unrestricted

/-! Projective-link exclusion in the original complete Riemannian manifolds. -/
noncomputable section
open Set Manifold Metric
open scoped Manifold ContDiff
namespace DifferentialGeometry
variable {n k : ℕ} {M Z : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [ConnectedSpace M] [SigmaCompactSpace M]
  [MetricSpace Z] [CompactSpace Z]
local notation:max "Axes" k:arg => EuclideanSpace ℝ (Fin k)
local notation:max "Param" k:arg => (Axes k × ℝ)
local notation:max "center" k:arg => ((0, 1) : Param k)

/-- In the complete Riemannian case the metric balls used to recover all original
fibers are automatically connected. -/
theorem not_projectivePlane_of_riemannian_annular_embedding
    (g : SmoothRiemannianMetric (𝓡 n) M) (hg : RiemannianMetricComplete g) (hn : n = k + 3)
    (p : M) (A : M → SplitCone k Z) (ψ : Param k × Z → M) (Q : M → Param k) :
    letI := Manifold.metrizableSpace (𝓡 n) M
    letI := g.toPseudoMetricSpace
    letI : MetricSpace M := .ofT0PseudoMetricSpace M
    A p = SplitCone.vertex →
    (∀ x ∈ closedBall p 2, ∀ y ∈ closedBall p 2, |dist (A x) (A y) - dist x y| ≤ 1 / 10000) →
    (∀ a ∈ closedBall (center k) (1 / 4) ×ˢ (univ : Set Z), ψ a ∈ closedBall p 2) →
    (∀ a ∈ closedBall (center k) (1 / 4) ×ˢ (univ : Set Z),
      dist (A (ψ a)) (SplitCone.annularCoordinates a) ≤ 1 / 10000) →
    ContinuousOn ψ (closedBall (center k) (1 / 4) ×ˢ (univ : Set Z)) →
    InjOn ψ (closedBall (center k) (1 / 4) ×ˢ (univ : Set Z)) →
    (∀ r ∈ Ioc (0 : ℝ) (1 / 4), IsOpen (ψ '' (ball (center k) r ×ˢ (univ : Set Z)))) →
    ContMDiffOn (𝓡 n) 𝓘(ℝ, Param k) ∞ Q (ψ '' (ball (center k) (1 / 4) ×ˢ (univ : Set Z))) →
    (∀ a ∈ closedBall (center k) (1 / 4) ×ˢ (univ : Set Z), Q (ψ a) = a.1) →
    ¬ Nonempty (Z ≃ₜ Projectivization ℝ (EuclideanSpace ℝ (Fin 3))) := by
  let := Manifold.metrizableSpace (𝓡 n) M
  let := g.toPseudoMetricSpace
  let : MetricSpace M := .ofT0PseudoMetricSpace M
  let : NeZero (Module.finrank ℝ (Axes n)) := ⟨by simp [hn]⟩
  let : ProperSpace M := hg.properSpace_toPseudoMetricSpace
  intro h₀ hd hB hA hψ hi ho hQ hp
  apply not_projectivePlane_of_splitCone_annular_embedding (I := 𝓡 n) (by simpa using hn)
    A h₀ hd ψ Q hB hA hψ hi ho hQ hp
  intro x
  rw [← riemannianBallOf_eq_toPseudoMetricSpace_ball g x]
  exact (isPathConnected_riemannianBallOf g x (by norm_num)).isConnected.isPreconnected

end DifferentialGeometry

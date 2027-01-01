import IndexTheory.Topology.FiniteChosenChartBalls
import IndexTheory.Topology.ScaledPartialBallChartOrientation

/-! # Disjoint positive buffered balls retaining prescribed local charts -/
noncomputable section
open Set Metric Manifold Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry
namespace DifferentialGeometry.Topology
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {n : ℕ}
local notation "En" => EuclideanSpace ℝ (Fin n)

/-- Finitely many prescribed positive charts admit disjoint buffered ball
charts inside prescribed neighborhoods and below prescribed radius bounds.
Every new chart is explicitly a positive dilation of the original chart. -/
theorem exists_pairwise_disjoint_positive_ballCharts
    {A : Set M} (hA : A.Finite)
    (c : A → PartialDiffeomorph (𝓡 n) I En M ∞)
    (hsource : ∀ p, (0 : En) ∈ (c p).source) (hcenter : ∀ p, c p 0 = p.val)
    (oE : Orientation ℝ En (Fin n)) (o : ManifoldOrientation I M n)
    (hc : ∀ p x (hx : x ∈ (c p).source), Orientation.map (Fin n)
      (((c p).isLocalDiffeomorphAt (𝓡 n) I ∞ hx).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
        oE = o.orientation (c p x))
    (R : A → ℝ) (hR : ∀ p, 0 < R p)
    (W : A → Set M) (hW : ∀ p, W p ∈ 𝓝 p.val) :
    ∃ r : A → ℝ, (∀ p, 0 < r p ∧ r p < R p) ∧
    ∃ b : A → BallChart n I M,
      (∀ p x, (b p).chart x = c p (r p • x)) ∧
      (∀ p, (b p).chart 0 = p.val) ∧
      (∀ p, (b p).chart '' closedBall (0 : En) 2 ⊆ W p) ∧
      Pairwise (fun p q : A => Disjoint
        ((b p).chart '' closedBall (0 : En) 2)
        ((b q).chart '' closedBall (0 : En) 2)) ∧
      ∀ p x (hx : x ∈ (b p).chart.source), Orientation.map (Fin n)
        (((b p).chart.isLocalDiffeomorphAt (𝓡 n) I ∞ hx).mfderivToContinuousLinearEquiv
          (by simp)).toLinearEquiv oE = o.orientation ((b p).chart x) := by
  obtain ⟨r,hr,hsrc,hsub,hdis⟩ := exists_pairwise_disjoint_chosen_chart_closedBalls
    hA c hsource hcenter R hR W hW
  let b := fun p => BallChart.ofScaledPartialDiffeomorph (c p) (hr p).1 (hsrc p)
  have himg (p : A) : (b p).chart '' closedBall (0 : En) 2 =
      (c p) '' closedBall (0 : En) (2*r p) := by
    rw [BallChart.ofScaledPartialDiffeomorph_image_closedBall,mul_comm]
  refine ⟨r,hr,b,fun _ _ => rfl,?_,?_,?_,?_⟩
  · intro p
    change c p (r p • (0 : En)) = p.val
    rw [smul_zero,hcenter]
  · intro p
    rw [himg]
    exact hsub p
  · intro p q hpq
    rw [himg,himg]
    exact hdis hpq
  · intro p x hx
    exact BallChart.ofScaledPartialDiffeomorph_preservesOrientation (c p) oE o (hc p)
      (hr p).1 (hsrc p) x hx

/-- Finite indexed families can be shrunk without changing their index type.
Injectivity is the only separation requirement on their actual centers. -/
theorem exists_pairwise_disjoint_positive_ballCharts_of_injective
    {A : Type*} [Finite A] (p : A → M) (hp : Function.Injective p)
    (c : A → PartialDiffeomorph (𝓡 n) I En M ∞)
    (hsource : ∀ a, (0 : En) ∈ (c a).source) (hcenter : ∀ a, c a 0 = p a)
    (oE : Orientation ℝ En (Fin n)) (o : ManifoldOrientation I M n)
    (hc : ∀ a x (hx : x ∈ (c a).source), Orientation.map (Fin n)
      (((c a).isLocalDiffeomorphAt (𝓡 n) I ∞ hx).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
        oE = o.orientation (c a x))
    (R : A → ℝ) (hR : ∀ a, 0 < R a)
    (W : A → Set M) (hW : ∀ a, W a ∈ 𝓝 (p a)) :
    ∃ r : A → ℝ, (∀ a, 0 < r a ∧ r a < R a) ∧
    ∃ b : A → BallChart n I M,
      (∀ a x, (b a).chart x = c a (r a • x)) ∧
      (∀ a, (b a).chart 0 = p a) ∧
      (∀ a, (b a).chart '' closedBall (0 : En) 2 ⊆ W a) ∧
      Pairwise (fun a d : A => Disjoint
        ((b a).chart '' closedBall (0 : En) 2)
        ((b d).chart '' closedBall (0 : En) 2)) ∧
      ∀ a x (hx : x ∈ (b a).chart.source), Orientation.map (Fin n)
        (((b a).chart.isLocalDiffeomorphAt (𝓡 n) I ∞ hx).mfderivToContinuousLinearEquiv
          (by simp)).toLinearEquiv oE = o.orientation ((b a).chart x) := by
  let e := Equiv.ofInjective p hp
  have he (q : range p) : p (e.symm q) = q.val := congrArg Subtype.val (e.apply_symm_apply q)
  obtain ⟨r,hr,b,hb,hbzero,hsub,hdis,hpos⟩ :=
    exists_pairwise_disjoint_positive_ballCharts (Set.finite_range p)
      (fun q => c (e.symm q)) (fun q => hsource (e.symm q))
      (fun q => (hcenter (e.symm q)).trans (he q)) oE o
      (fun q => hc (e.symm q)) (fun q => R (e.symm q)) (fun q => hR (e.symm q))
      (fun q => W (e.symm q)) (fun q => by rw [← he q]; exact hW (e.symm q))
  refine ⟨fun a => r (e a),?_,fun a => b (e a),?_,?_,?_,?_,?_⟩
  · intro a
    simpa only [e.symm_apply_apply] using hr (e a)
  · intro a x
    simpa only [e.symm_apply_apply] using hb (e a) x
  · intro a
    exact hbzero (e a)
  · intro a
    simpa only [e.symm_apply_apply] using hsub (e a)
  · intro a d had
    exact hdis (fun h => had (e.injective h))
  · intro a x hx
    exact hpos (e a) x hx

end DifferentialGeometry.Topology

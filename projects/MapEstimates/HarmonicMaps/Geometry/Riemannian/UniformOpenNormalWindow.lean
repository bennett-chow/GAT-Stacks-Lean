/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.SquaredDistanceRestriction
import HarmonicMaps.Geometry.Riemannian.UniformNormalWindow

/-!
# The uniform ambient normal window on an original open source

The radius is chosen using ambient curvature and injectivity before the map.
The open source is not assumed connected, complete, or endowed with a separate
injectivity bound. Exact local distance equality transfers the ambient data.
-/
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]

/-- Every original open source containing B2(p) inherits the same uniform
compact normal window at all interior centers. -/
theorem squaredDistance_potential_restrictOpen_on_uniform_ball
    (g : SmoothRiemannianMetric I M) (p : M) (U : TopologicalSpace.Opens M)
    (hU : riemannianBallOf g p 2 ⊆ U) {K ι : ℝ}
    (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ y ∈ riemannianBallOf g p (3 / 2), ENNReal.ofReal ι ≤ framedInjRadius g y)
    (hsec : ∀ z ∈ riemannianBallOf g p 2, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2) :
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    0 < ρ ∧ ρ ≤ 1 / 16 ∧ ∀ y : U, (y : M) ∈ riemannianBallOf g p (3 / 2) →
      IsCompact (riemannianClosedBallOf (g.restrictOpen U) y (2 * ρ)) ∧
      let f := fun q : U =>
        (1 / 2 : ℝ) * (riemannianEDistOf (g.restrictOpen U) y q).toReal ^ 2
      ContMDiffOn I 𝓘(ℝ) ∞ f (riemannianBallOf (g.restrictOpen U) y (2 * ρ)) ∧
      ∀ q ∈ riemannianBallOf (g.restrictOpen U) y (2 * ρ),
        (g.restrictOpen U).inner q (gradFun (g.restrictOpen U) f q)
          (gradFun (g.restrictOpen U) f q) = 2 * f q ∧
        ∀ v : TangentSpace I q,
          |hessFun (g.restrictOpen U) f q v v - (g.restrictOpen U).inner q v v| ≤
            K ^ 2 * (riemannianEDistOf (g.restrictOpen U) y q).toReal ^ 2 *
              (g.restrictOpen U).inner q v v := by
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  have hgeo := squaredDistance_potential_on_uniform_ball g p hK hι hinj hsec
  change 0 < ρ ∧ ρ ≤ 1 / 16 ∧ _ at hgeo ⊢
  refine ⟨hgeo.1, hgeo.2.1, ?_⟩
  intro y hy
  have hp := hgeo.2.2 y hy
  have heik := fun q hq => (hp.2.2.2 q hq).1
  simp only [gradient_eq_gradFun] at heik
  exact squaredDistance_potential_restrictOpen g U y (by linarith [hgeo.1])
    (by linarith [hgeo.1]) (hp.1.trans hU) hp.2.1 hp.2.2.1 heik
    (fun q hq => (hp.2.2.2 q hq).2)

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.OrbifoldDistance.SmoothMinimizer
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.OrbifoldDistance.MetricGerm
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Neck.SteadyDistanceSupport

/-!
# Upper supports of orbifold distance at regular endpoints

The complete auxiliary metric agrees with the original metric on an open
neighborhood of the compact regular minimizing lens and dominates it everywhere.
Its minimizing lens therefore remains inside that neighborhood, and its
distance bounds the ambient distance from above with equality at the endpoint.
Only there and on the minimizing lens is the steady equation used.
-/

open Set Filter Bundle Manifold Metric
open scoped Topology ContDiff Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Riemannian.Exponential
open BryantBlueprint BryantBlueprint.SphericalEnd
noncomputable section
namespace BryantOrbifold.RiemannianMetric
variable {X : Type*} [MetricSpace X] [SecondCountableTopology X] {A : Atlas X}
  (g : RiemannianMetric A)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem complete_support {M : Type*} [TopologicalSpace M] [ChartedSpace V M]
    [IsManifold model ∞ M] [T3Space M] [SigmaCompactSpace M] [ConnectedSpace M]
    (G : SmoothRiemannianMetric model M) (hcomp : RiemannianMetricComplete G)
    (f : C^∞⟮model, M; ℝ⟯) {B : ℝ} (hB : 0 ≤ B) {O x : M} (hOx : O ≠ x)
    (hhess : ∀ y, riemannianEDistOf G O y + riemannianEDistOf G y x ≤ riemannianEDistOf G O x →
      ∀ v : TangentSpace model y, hessFun G f y v v = ricciTensor G y v v)
    (hgrad : ∀ y, riemannianEDistOf G O y + riemannianEDistOf G y x ≤ riemannianEDistOf G O x →
      normGradSqFun G f y ≤ B ^ 2) :
    let r := (riemannianEDistOf G O x).toReal
    ∃ ρ : M → ℝ, ContMDiff model 𝓘(ℝ, ℝ) ∞ ρ ∧ ρ x = r ∧
      (∀ᶠ y in 𝓝 x, (riemannianEDistOf G O y).toReal ≤ ρ y) ∧
      G.inner x (gradientFun G ρ x) (gradientFun G ρ x) = 1 ∧
      hessFun G ρ x (gradientFun G ρ x) (gradientFun G ρ x) = 0 ∧
      laplacian (LeviCivita G) G ρ x + G.inner x (gradFun G f x) (gradientFun G ρ x) ≤
        6 / r + B := by
  let : RiemannianBundle (fun y : M => TangentSpace model y) := ⟨G.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle V (fun y : M => TangentSpace model y) :=
    ⟨G.inner,G.contMDiff.continuous,fun _ _ _ => rfl⟩
  let : EMetricSpace M := .ofRiemannianMetric model _
  let : PseudoEMetricSpace M := inferInstance
  let : CompleteSpace M := hcomp.complete
  let hn : IsMetricNorm G := fun y v => tensor0SBundle_enorm_eq_riemannianBundle_enorm G y v
  have heq := riemannianEDistOf_eq_riemannianEDist G hn
  simp_rw [heq] at hhess hgrad ⊢
  exact exists_steady_distance_upper_support_on_lens G hn f hB hOx
    ((heq O x) ▸ riemannianEDistOf_ne_top G O x) hhess hgrad

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A drift-Laplacian upper distance support on the smooth regular locus for the
true ambient orbifold distance, including at its cut locus. -/
theorem exists_weighted_distance_upper_support_on_ball [ProperSpace X]
    (hd : ∀ u v, edist u v = g.lengthEDist u v) (hseg : HasArclengthSegments X)
    (f : C^∞⟮model, A.regularOpen; ℝ⟯) (hs : gradientRicciSoliton g.regularMetric (-f) 0)
    {B : ℝ} (hB : 0 ≤ B)
    (O x : A.regularOpen) (hOx : O ≠ x)
    (hgrad : ∀ y : A.regularOpen, dist O.val y.val ≤ dist O.val x.val →
      normGradSqFun g.regularMetric f y ≤ B ^ 2) :
    ∃ ρ : C^∞⟮model, A.regularOpen; ℝ⟯, ρ x = dist O.val x.val ∧
      (∀ᶠ y in 𝓝 x, dist O.val y.val ≤ ρ y) ∧
      g.regularMetric.inner x (gradFun g.regularMetric ρ x) (gradFun g.regularMetric ρ x) = 1 ∧
      hessFun g.regularMetric ρ x (gradFun g.regularMetric ρ x) (gradFun g.regularMetric ρ x) = 0 ∧
      laplacian (LeviCivita g.regularMetric) g.regularMetric ρ x +
        g.regularMetric.inner x (gradFun g.regularMetric f x) (gradFun g.regularMetric ρ x) ≤
          6 / dist O.val x.val + B := by
  let M := A.regularOpen
  let : Nonempty M := ⟨x⟩
  let : ConnectedSpace M := g.connectedSpace_regularOpen_of_segments hd hseg
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace V _
  obtain ⟨G,W,hcomp,hW,hKW,he,hdom⟩ := exists_riemannianMetricComplete_eqOn_of_isCompact
    g.regularMetric (g.isCompact_regular_minimizingLens hd (arms_of_segments hseg) O x)
  have hlow (u v : M) : edist u.val v.val ≤ riemannianEDistOf G u v :=
    (g.edist_val_le_regularEDist hd u v).trans (edistOf_mono _ _ hdom u v)
  have hsame : riemannianEDistOf G O x = edist O.val x.val :=
    le_antisymm (g.auxEDist_le_of_eqOn_minimizingLens hd hseg O x G hW hKW he) (hlow O x)
  have hL (y : M) (hy : riemannianEDistOf G O y + riemannianEDistOf G y x ≤
      riemannianEDistOf G O x) : y ∈ W := by
    have h := (add_le_add (hlow O y) (hlow y x)).trans (hy.trans_eq hsame)
    rw [edist_dist,edist_dist,edist_dist,← ENNReal.ofReal_add dist_nonneg dist_nonneg,
      ENNReal.ofReal_le_ofReal_iff dist_nonneg] at h
    exact hKW (le_antisymm h (dist_triangle O.val y.val x.val))
  have hxW : x ∈ W := hKW (by simp [minimizingLens])
  have hhe (y : M) (hy : y ∈ W) :=
    operators_eq_on_open_metric_agreement g.regularMetric G hW he f hy
  obtain ⟨u,hsmooth,hx,hupper,hunit,hrad,hlap⟩ :=
    complete_support G hcomp f hB hOx
      (fun y hy v => ((hhe y (hL y hy)).2.1 v v).trans
        ((outward_hessian_diagonal hs y v).trans ((hhe y (hL y hy)).2.2.2 v v).symm))
      (fun y hy => by
        change G.inner y (gradFun G f y) (gradFun G f y) ≤ _
        rw [he y (hL y hy),(hhe y (hL y hy)).1]
        apply hgrad
        have h := (hlow O y).trans ((le_self_add.trans hy).trans_eq hsame)
        simpa only [edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg] using h)
  let ρ : C^∞⟮model, M; ℝ⟯ := ⟨u,hsmooth⟩
  have ho := operators_eq_on_open_metric_agreement g.regularMetric G hW he ρ hxW
  have hdx : (riemannianEDistOf G O x).toReal = dist O.val x.val := by
    rw [hsame,edist_dist,ENNReal.toReal_ofReal dist_nonneg]
  change G.inner x (gradFun G ρ x) (gradFun G ρ x) = 1 at hunit
  change hessFun G ρ x (gradFun G ρ x) (gradFun G ρ x) = 0 at hrad
  change laplacian (LeviCivita G) G ρ x + G.inner x (gradFun G f x) (gradFun G ρ x) ≤ _ at hlap
  rw [he x hxW,ho.1] at hunit
  rw [ho.2.1,ho.1] at hrad
  rw [ho.2.2.1,he x hxW,(hhe x hxW).1,ho.1,hdx] at hlap
  refine ⟨ρ,hx.trans hdx,?_,hunit,hrad,hlap⟩
  filter_upwards [hupper] with y hy
  have h := ENNReal.toReal_mono (riemannianEDistOf_ne_top G O y) (hlow O y)
  rw [edist_dist,ENNReal.toReal_ofReal dist_nonneg] at h
  exact h.trans hy

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A drift-Laplacian upper distance support on the smooth regular locus for the
true ambient orbifold distance, including at its cut locus. -/
theorem exists_weighted_distance_upper_support [ProperSpace X]
    (hd : ∀ u v, edist u v = g.lengthEDist u v) (hseg : HasArclengthSegments X)
    (f : C^∞⟮model, A.regularOpen; ℝ⟯) (hs : gradientRicciSoliton g.regularMetric (-f) 0)
    {B : ℝ} (hB : 0 ≤ B) (hgrad : ∀ y, normGradSqFun g.regularMetric f y ≤ B ^ 2)
    (O x : A.regularOpen) (hOx : O ≠ x) :
    ∃ ρ : C^∞⟮model, A.regularOpen; ℝ⟯, ρ x = dist O.val x.val ∧
      (∀ᶠ y in 𝓝 x, dist O.val y.val ≤ ρ y) ∧
      g.regularMetric.inner x (gradFun g.regularMetric ρ x) (gradFun g.regularMetric ρ x) = 1 ∧
      hessFun g.regularMetric ρ x (gradFun g.regularMetric ρ x) (gradFun g.regularMetric ρ x) = 0 ∧
      laplacian (LeviCivita g.regularMetric) g.regularMetric ρ x +
        g.regularMetric.inner x (gradFun g.regularMetric f x) (gradFun g.regularMetric ρ x) ≤
          6 / dist O.val x.val + B := by
  exact g.exists_weighted_distance_upper_support_on_ball hd hseg f hs hB O x hOx
    (fun y _ => hgrad y)

end BryantOrbifold.RiemannianMetric

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.OrbifoldDistance.FrozenChart
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OrbifoldChartTest
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OrbifoldHeatTaylor

/-! # A compact test with the frozen squared-distance germ at an orbifold point -/
noncomputable section
open Set Filter Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open scoped Topology Manifold ContDiff BigOperators
namespace BryantOrbifold.RiemannianMetric
variable {X : Type*} [MetricSpace X] {A : Atlas X} (g : RiemannianMetric A)

/-- The quadratic form frozen at the center, regarded as an actual smooth function
on the whole uniformizing ball. -/
def centerQuadratic (p : X) : C^∞⟮model, (A.chart p).Domain; ℝ⟯ :=
  ⟨fun z => (g.lift p).inner (A.chart p).origin z.val z.val, by
    let B : V →L[ℝ] V →L[ℝ] ℝ := (g.lift p).inner (A.chart p).origin
    have hs : ContDiff ℝ ∞ B := B.contDiff
    exact ((hs.clm_apply contDiff_id).contMDiff.comp contMDiff_subtype_val)⟩

theorem centerQuadratic_nonneg (p : X) (z : (A.chart p).Domain) : 0 ≤ g.centerQuadratic p z :=
  metric_inner_self_nonneg _ _ _

theorem centerQuadratic_fiber (p : X) (z w : (A.chart p).Domain)
    (h : (A.chart p).project z = (A.chart p).project w) :
    g.centerQuadratic p z = g.centerQuadratic p w := by
  let c := A.chart p
  obtain ⟨a, ha, haz⟩ := (c.fibers z w).mp h
  have hI := g.invariant p ⟨a,ha⟩ c.origin z.val z.val
  have hfix : c.move a c.origin = c.origin := Subtype.ext (map_zero a)
  change (g.lift p).inner (c.move a c.origin) (a z.val) (a z.val) = _ at hI
  exact hI.symm.trans ((congrArg (fun z' : c.Domain => (g.lift p).inner z' (a z.val) (a z.val))
    hfix).trans (congrArg (fun v : V => (g.lift p).inner c.origin v v) haz))

private theorem weighted_sum {M : Type*} [TopologicalSpace M] [ChartedSpace V M]
    [IsManifold model ∞ M] [T2Space M] [SigmaCompactSpace M] (G : SmoothRiemannianMetric model M)
    (F : C^∞⟮model, M; ℝ⟯) (x : M) {ι : Type*} (s : Finset ι) (u : ι → C^∞⟮model, M; ℝ⟯) :
    weightedLaplacian G F (∑ i ∈ s, u i) x = ∑ i ∈ s, weightedLaplacian G F (u i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [show (0 : C^∞⟮model, M; ℝ⟯) = ContMDiffMap.const 0 by ext; rfl]
    exact weightedLaplacian_const G F 0 x
  | insert a s h ih => simp only [Finset.sum_insert h, weightedLaplacian_add, ih]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- In four dimensions the frozen quadratic has drifted Laplacian eight at the origin,
in every smooth lifted metric and for every drift. -/
theorem weightedLaplacian_centerQuadratic (f : SmoothFunction A) (p : X) :
    weightedLaplacian (g.lift p) (-(f.lift p)) (g.centerQuadratic p) (A.chart p).origin = 8 := by
  let c := A.chart p
  let G := g.lift p
  let o := c.origin
  let F := -(f.lift p)
  let ι := Fin (Module.finrank ℝ V)
  let Z := EuclideanSpace ℝ ι
  let L : V ≃L[ℝ] Z := (euclideanNormalFrame G o).symm
  let l (i : ι) : V →L[ℝ] ℝ := (EuclideanSpace.proj i).comp L.toContinuousLinearMap
  let u (i : ι) : C^∞⟮model, c.Domain; ℝ⟯ :=
    ⟨fun z => l i z.val, (l i).contDiff.contMDiff.comp contMDiff_subtype_val⟩
  let b (i : ι) := L.symm (EuclideanSpace.single i 1)
  have hframe (v w : Z) : G.inner o (L.symm v) (L.symm w) = inner ℝ v w :=
    euclideanNormalFrame_inner G o v w
  have hgrad (i : ι) : gradFun G (u i) o = b i := by
    apply DifferentialGeometry.Geometry.Curvature.SmoothRiemannianMetric.eq_of_inner_eq_gen G
    intro v
    rw [inner_gradFun]
    have hd' : mfderiv model 𝓘(ℝ, ℝ) (l i) (o.val : V) = l i :=
      mfderiv_eq_fderiv.trans (l i).fderiv
    have hD : mfderiv model 𝓘(ℝ,ℝ) (u i) o v = l i v := by
      change mfderiv model 𝓘(ℝ,ℝ) ((l i) ∘ (Subtype.val : c.Domain → V)) o v = _
      have hli : ContDiff ℝ ∞ (l i) := (l i).contDiff
      rw [mfderiv_comp o (hli.contMDiff.mdifferentiableAt (by simp))
        ((isLocalDiffeomorph_subtype_val (I := model) (ballOpen c.radius) o).mdifferentiableAt
          (by simp)), hd']
      exact congrArg (l i) (mfderiv_subtype_val_apply (I := model) (ballOpen c.radius) o v)
    rw [hD]
    have hr := hframe (EuclideanSpace.single i 1) (L v)
    have hfix := congrArg (fun w : V => G.inner o (b i) w) (L.symm_apply_apply (v : V))
    have hi : inner ℝ (EuclideanSpace.single i (1 : ℝ)) (L v) = l i v := by
      rw [EuclideanSpace.inner_single_left]
      simp only [map_one, one_mul]
      rfl
    exact hi.symm.trans (hr.symm.trans hfix)
  have hq : g.centerQuadratic p = ∑ i : ι, u i * u i := by
    ext z
    have hr := hframe (L z.val) (L z.val)
    rw [L.symm_apply_apply, real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq] at hr
    change G.inner o z.val z.val = _
    rw [hr]
    change _ = ContMDiffMap.evalRingHom z (∑ i : ι, u i * u i)
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul, pow_two]
    rfl
  have hterm (i : ι) : weightedLaplacian G F (u i * u i) o = 2 := by
    have hu : u i o = 0 := (l i).map_zero
    rw [weightedLaplacian_mul, hu, hgrad]
    have hr := hframe (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)
    change _ + _ + 2 * G.inner o (L.symm _) (L.symm _) = _
    rw [hr]
    have hi : inner ℝ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i 1) = 1 := by
      rw [EuclideanSpace.inner_single_left]
      simp
    simp only [zero_mul, zero_add, hi, mul_one]
  rw [hq, weighted_sum]
  change (∑ i : ι, weightedLaplacian G F (u i * u i) o) = 8
  rw [Finset.sum_congr rfl (fun i _ => hterm i)]
  norm_num [ι]

end BryantOrbifold.RiemannianMetric

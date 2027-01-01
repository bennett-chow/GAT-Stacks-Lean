/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.Distance
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.TensorNaturality
import DifferentialGeometry.Geometry.Metric.RestrictionDistance
import RicciFlow.Geometry.Metric.LocalNonexpanding
import DifferentialGeometry.Geometry.Metric.DistancePullback

/-!
# Distance contraction for tests on orbifold charts

A local contraction for the intrinsic distances in uniformizing charts bounds
the variation along each smooth chart path. Taking the infimum over chains gives
a global contraction for the orbifold length distance. Metric compatibility on
overlaps allows checking the local contraction in just one chart about each point.
-/

noncomputable section
open Bundle Set Filter Manifold
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Riemannian
namespace BryantOrbifold.RiemannianMetric
variable {X : Type*} [TopologicalSpace X] {A : Atlas X} (g : RiemannianMetric A)
  {Y : Type*} [PseudoEMetricSpace Y]

/-- A locally nonexpanding lift on every chart gives a globally nonexpanding
function for the chain definition of the orbifold distance. -/
theorem edist_le_lengthEDist_of_chart_local (F : X → Y)
    (hloc : ∀ (p : X) (x : (A.chart p).Domain), ∃ W ∈ 𝓝 x, ∀ u ∈ W, ∀ v ∈ W,
      edist (F ((A.chart p).project u)) (F ((A.chart p).project v)) ≤ g.chartEDist p u v)
    (x y : X) : edist (F x) (F y) ≤ g.lengthEDist x y := by
  apply le_sInf
  intro L hL
  change g.ChainCost x y L at hL
  induction hL with
  | refl => simp
  | prepend p u v _ ih =>
    have h := RicciFlow.Metric.edist_le_riemannianEDistOf_of_local (g.lift p) _ (hloc p) u v
    exact (edist_triangle _ _ _).trans (add_le_add h ih)

/-- Orbifold chart changes are locally nonexpanding for the *unrestricted*
intrinsic chart distances on both sides. -/
theorem change_chartEDist_le {p q : X} {x : (A.chart p).Domain} {y : (A.chart q).Domain}
    (T : Change (A.chart p) (A.chart q) x y) :
    ∃ W ∈ 𝓝 x, W ⊆ T.lift.source ∧ ∀ u ∈ W, ∀ v ∈ W,
      g.chartEDist q (T.lift u) (T.lift v) ≤ g.chartEDist p u v := by
  let U : TopologicalSpace.Opens (A.chart p).Domain := ⟨T.lift.source,T.lift.open_source⟩
  let F : U → (A.chart q).Domain := T.lift ∘ Subtype.val
  have hF : IsLocalDiffeomorph model model ∞ F :=
    isLocalDiffeomorph_restrict_open U (fun z => T.lift.isLocalDiffeomorphAt model model ∞ z.2)
  have hd (z : U) (v : TangentSpace model z) :
      mfderiv model model F z v = mfderiv model model T.lift z.val v := by
    change mfderiv model model (T.lift ∘ Subtype.val) z v = _
    rw [mfderiv_comp z ((T.lift.isLocalDiffeomorphAt model model ∞ z.2).mdifferentiableAt
      (by simp)) ((isLocalDiffeomorph_subtype_val (I := model) U z).mdifferentiableAt (by simp)),
      ContinuousLinearMap.comp_apply,mfderiv_subtype_val_apply]
  have hquad (z : U) (v : TangentSpace model z) : (g.lift q).inner (F z)
      (mfderiv model model F z v) (mfderiv model model F z v) ≤
      1 * ((g.lift p).restrictOpen U).inner z v v := by
    rw [hd,one_mul]
    exact (g.change_inner p q x y T z z.2 v v).symm.le
  obtain ⟨W,hW,hres⟩ := exists_mem_nhds_riemannianEDistOf_restrictOpen_eq
    (g.lift p) U (⟨x,T.source⟩ : U)
  refine ⟨W ∩ U,inter_mem hW (U.isOpen.mem_nhds T.source),inter_subset_right,?_⟩
  intro u hu v hv
  let u' : U := ⟨u,hu.2⟩
  let v' : U := ⟨v,hv.2⟩
  have h := edistOf_le_of_quad_of_localDiffeomorph ((g.lift p).restrictOpen U) (g.lift q)
    F hF zero_lt_one hquad u' v'
  simp only [Real.sqrt_one,ENNReal.ofReal_one,one_mul,hres u' v' hu.1 hv.1] at h
  exact h

/-- Local distance tests descend when verified in any one chosen lift about each
underlying point. The verifying chart may depend on that point. -/
theorem edist_le_lengthEDist_of_local_test (F : X → Y)
    (hloc : ∀ z : X, ∃ (q : X) (x : (A.chart q).Domain), (A.chart q).project x = z ∧
      ∃ U ∈ 𝓝 x, ∀ u ∈ U, ∀ v ∈ U,
        edist (F ((A.chart q).project u)) (F ((A.chart q).project v)) ≤ g.chartEDist q u v)
    (x y : X) : edist (F x) (F y) ≤ g.lengthEDist x y := by
  apply g.edist_le_lengthEDist_of_chart_local F _ x y
  intro p u
  obtain ⟨q,v,heq,U,hU,h⟩ := hloc ((A.chart p).project u)
  obtain ⟨T⟩ := A.compatible p q u v heq.symm
  obtain ⟨W,hW,hWs,hWc⟩ := g.change_chartEDist_le T
  have hm : T.lift ⁻¹' U ∈ 𝓝 u := by
    apply T.lift.toOpenPartialHomeomorph.continuousAt T.source
    change U ∈ 𝓝 (T.lift u)
    rwa [T.at_base]
  refine ⟨W ∩ T.lift ⁻¹' U,inter_mem hW hm,?_⟩
  intro a ha b hb
  rw [← T.over_base a (hWs ha.1),← T.over_base b (hWs hb.1)]
  exact (h _ ha.2 _ hb.2).trans (hWc _ ha.1 _ hb.1)

end BryantOrbifold.RiemannianMetric

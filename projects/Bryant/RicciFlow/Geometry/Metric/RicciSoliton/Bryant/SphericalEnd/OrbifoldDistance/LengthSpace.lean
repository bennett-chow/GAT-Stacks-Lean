/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.Distance
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.TensorNaturality
import DifferentialGeometry.Geometry.Metric.CurveVariation.Basic
import RicciFlow.Topology.MetricSpace.LengthSpace

/-! # The orbifold chain metric is a length metric

Each lifted Riemannian segment can be approximated by a smooth path in the
chart. Projection decreases variation. A finite chain then gives a continuous
path of arbitrarily close length even if its lifts change at each junction.
-/
noncomputable section
open Set Filter Bundle Manifold
open scoped ENNReal NNReal ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
namespace Path
variable {X : Type*} [PseudoEMetricSpace X] {x y z : X}

/-- Concatenation adds at most the sum of the two variations. -/
theorem eLength_trans_le (p : Path x y) (q : Path y z) :
    (p.trans q).eLength ≤ p.eLength + q.eLength := by
  let h : ℝ := 1 / 2
  have hs := eVariationOn.Icc_add_Icc (p.trans q).extend (s := univ)
    (show (0 : ℝ) ≤ h by norm_num [h]) (show h ≤ 1 by norm_num [h]) (mem_univ h)
  simp only [univ_inter] at hs
  change eVariationOn (p.trans q).extend (Icc 0 1) ≤ _
  rw [← hs]
  apply add_le_add
  · rw [eVariationOn.eq_of_eqOn (show EqOn (p.trans q).extend
        (p.extend ∘ (fun t => 2 * t)) (Icc 0 h) from fun t ht => p.extend_trans_of_le_half q ht.2)]
    exact eVariationOn.comp_le_of_monotoneOn p.extend _ (fun u _ v _ huv => by linarith)
      (fun t ht => ⟨by linarith [ht.1], by dsimp [h] at ht; linarith [ht.2]⟩)
  · rw [eVariationOn.eq_of_eqOn (show EqOn (p.trans q).extend
        (q.extend ∘ (fun t => 2 * t - 1)) (Icc h 1) from
          fun t ht => p.extend_trans_of_half_le q ht.1)]
    exact eVariationOn.comp_le_of_monotoneOn q.extend _ (fun u _ v _ huv => by linarith)
      (fun t ht => ⟨by dsimp [h] at ht; linarith [ht.1], by linarith [ht.2]⟩)

end Path
namespace BryantOrbifold.RiemannianMetric
variable {X : Type*} [MetricSpace X] {A : Atlas X} (g : RiemannianMetric A)
variable (hd : ∀ x y, edist x y = g.lengthEDist x y)
include hd
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A single chart hop is approximated from above by lengths in the underlying space. -/
theorem exists_projected_path_eLength_lt (p : X) (u v : (A.chart p).Domain) {r : ℝ≥0∞}
    (hr : g.chartEDist p u v < r) :
    ∃ η : Path ((A.chart p).project u) ((A.chart p).project v), η.eLength < r := by
  let c := A.chart p
  let G := g.lift p
  let : RiemannianBundle (TangentSpace model : c.Domain → Type _) := ⟨G.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle V (TangentSpace model : c.Domain → Type _) :=
    ⟨G.inner, G.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : PseudoEMetricSpace c.Domain := .ofRiemannianMetric model _
  obtain ⟨γ, hx, hy, hγ, hL⟩ := Manifold.exists_lt_of_riemannianEDist_lt hr
  let η : Path (c.project u) (c.project v) := {
    toFun := fun t => c.project (γ t)
    continuous_toFun := c.continuous_project.comp
      (hγ.continuousOn.comp_continuous continuous_subtype_val (fun t => t.2))
    source' := congrArg c.project hx
    target' := congrArg c.project hy }
  have he : EqOn η.extend (c.project ∘ γ) (Icc 0 1) := by
    intro t ht
    rw [show t = ((⟨t, ht⟩ : Icc (0 : ℝ) 1) : ℝ) from rfl, η.extend_extends']
    rfl
  have hproj : LipschitzOnWith 1 c.project univ := by
    intro a _ b _
    rw [hd, ENNReal.coe_one, one_mul]
    exact g.lengthEDist_le_chartEDist p a b
  refine ⟨η, ?_⟩
  rw [Path.eLength, eVariationOn.eq_of_eqOn he]
  have hvar := hproj.comp_eVariationOn_le (show MapsTo γ (Icc 0 1) univ from mapsTo_univ _ _)
  rw [ENNReal.coe_one, one_mul] at hvar
  exact hvar.trans_lt ((riemannianCurveVariation_le_pathELength G hγ).trans_lt hL)

/-- The original orbifold metric is the infimum of lengths of continuous paths. -/
theorem isLengthSpace_of_chain_metric : IsLengthSpace X := by
  apply isLengthSpace_iff.mpr
  intro x y r hr
  rw [hd] at hr
  obtain ⟨L, hL, hlt⟩ := sInf_lt_iff.mp hr
  change g.ChainCost x y L at hL
  clear hr
  induction hL generalizing r with
  | refl p =>
    refine ⟨Path.refl p, ?_⟩
    have he : (Path.refl p).eLength = 0 := by
      apply eVariationOn.constant_on
      rintro _ ⟨s, _, rfl⟩ _ ⟨t, _, rfl⟩
      simp
    exact he ▸ hlt
  | prepend p u v tail ih =>
    obtain ⟨r₁, h₁, r₂, h₂, hsum⟩ := ENNReal.exists_add_lt_of_add_lt hlt
    obtain ⟨α, hα⟩ := g.exists_projected_path_eLength_lt hd p u v h₁
    obtain ⟨β, hβ⟩ := ih r₂ h₂
    exact ⟨α.trans β, (α.eLength_trans_le β).trans_lt ((add_le_add hα.le hβ.le).trans_lt hsum)⟩

end BryantOrbifold.RiemannianMetric

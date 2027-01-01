/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticOrbifoldRow
import DifferentialGeometry.Geometry.Comparison.Distance.Continuity

/-! # Spacetime smoothness for the static orbifold heat semigroup on its full lifts -/
open Set Filter Bundle Manifold Bamler MetricFlow
open scoped ContDiff Manifold NNReal ENNReal Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature BryantBlueprint BryantBlueprint.SphericalEnd
noncomputable section
namespace BryantOrbifold
universe u v
variable {X : Type u} [MetricSpace X] {A : Atlas X} {g : RiemannianMetric A} {f : SmoothFunction A}
  {F : MetricFlow.{v} (Iio (0 : ℝ))} {e : SliceCoordinates X F}
  (H : CylindricalModel g f)
  (he : IsGeometricPresentation e (fun _ => g.lengthEDist) (SmoothOnLifts A)
    (fun _ => driftedHeatOperator g f))

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
include H he in
private theorem locallyLipschitzOn_uniformizer_row (φ : SmoothFunction A)
    (hK : HasCompactSupport (φ : X → ℝ)) (hn : ∀ x, 0 ≤ φ x) (s : Iio (0 : ℝ))
    (p : X) (α : (A.chart p).Domain) :
    LocallyLipschitzOn (Ioo (s : ℝ) 0 ×ˢ (extChartAt model α).target)
      (fun z : ℝ × V => kernelEvolutionIn e s φ z.1
        ((A.chart p).project ((extChartAt model α).symm z.2))) := by
  obtain ⟨D,hD⟩ := H.exists_lipschitz_row_time he φ hK hn
  obtain ⟨L,_,hL⟩ := g.exists_lipschitzWith_of_smooth_compact H.length φ hK
  let M := (A.chart p).Domain
  let G := g.lift p
  let _ : RiemannianBundle (fun y : M => TangentSpace model y) := ⟨G.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle V (fun y : M => TangentSpace model y) :=
    ⟨G.inner,G.contMDiff.continuous,fun _ _ _ => rfl⟩
  intro q hq
  obtain ⟨C,U,hU,hC⟩ := chart_inv_edist_le (I := model) α hq.2
  refine ⟨D+L*C,Ioo (s : ℝ) 0 ×ˢ U,?_,?_⟩
  · rw [nhdsWithin_prod_eq]
    exact prod_mem_prod self_mem_nhdsWithin hU
  intro z hz w hw
  let proj := (A.chart p).project
  let x := (extChartAt model α).symm z.2
  let y := (extChartAt model α).symm w.2
  let P := kernelEvolutionIn e s φ
  have ht := hD s (proj x) hz.1 hw.1
  have hs := lipschitzWith_orbifold_row he H.length φ hK hL s ⟨w.1,hw.1.2⟩ hw.1.1.le
    (proj x) (proj y)
  have hd : edist (proj x) (proj y) ≤ (C : ℝ≥0∞)*edist z.2 w.2 := by
    rw [H.length]
    apply (g.lengthEDist_le_chartEDist p x y).trans
    exact hC z.2 hz.2 w.2 hw.2
  change edist (P z.1 (proj x)) (P w.1 (proj y)) ≤ _
  apply (edist_triangle _ (P w.1 (proj x)) _).trans
  rw [ENNReal.coe_add,ENNReal.coe_mul,add_mul,Prod.edist_eq]
  refine add_le_add (ht.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le)) ?_
  have hh := hs.trans (mul_le_mul_of_nonneg_left hd (zero_le : 0 ≤ (L : ℝ≥0∞)))
  rw [← mul_assoc] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le)

include H he in
/-- On every entire uniformizing chart, the jointly continuous heat evolution of a compact
smooth test is jointly smooth on the open elapsed-time interval. -/
theorem CylindricalModel.jointSmooth_row_on_uniformizer
    (hRic : ∀ p (z : (A.chart p).Domain), metricRicciAt (g.lift p) z = 0)
    (hzero : ∀ p, gradFun (g.lift p) (f.lift p) (A.chart p).origin = 0)
    (φ : SmoothFunction A) (hK : HasCompactSupport (φ : X → ℝ)) (hn : ∀ x, 0 ≤ φ x)
    (s : Iio (0 : ℝ)) (p : X) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod model) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × (A.chart p).Domain => kernelEvolutionIn e s φ z.1 ((A.chart p).project z.2))
      (Ioo (s : ℝ) 0 ×ˢ univ) := by
  let P := fun t z => kernelEvolutionIn e s φ t ((A.chart p).project z)
  have hR (z : (A.chart p).Domain) (v w : TangentSpace model z) :
      ricciTensor (g.lift p) z v w = 0 := by rw [← metricRicciAt_apply_eq_ricciTensor,hRic]; rfl
  rintro y ⟨hr,-⟩
  let b := y.1/2
  have hb : b < 0 := div_neg_of_neg_of_pos hr.2 two_pos
  have hrb : y.1 < b := by dsimp only [b]; linarith [hr.2]
  let C := extChartAt model y.2
  have hrow (t : ℝ) (ht : t ∈ Ioc (s : ℝ) b) :=
    heat_on_uniformizer_of_zero_drift he hzero φ hK hn s ⟨ht.1,ht.2.trans_lt hb⟩ p
  have hL := locallyLipschitzOn_uniformizer_row H he φ hK hn s p y.2
  have hC := contDiffOn_chart_of_separate_heat (g.lift p) hR y.2 P (fun t ht => (hrow t ht).1)
    (fun t ht => (hrow t ht).2) (hL.mono (prod_mono (Ioo_subset_Ioo le_rfl hb.le) Subset.rfl))
  have ha : C y.2 ∈ interior C.target := by
    rw [(isOpen_extChartAt_target (I := model) y.2).interior_eq]
    exact mem_extChartAt_target y.2
  have hc := hC.contDiffAt ((isOpen_Ioo.prod isOpen_interior).mem_nhds
    (show (y.1,C y.2) ∈ Ioo (s : ℝ) b ×ˢ interior C.target from ⟨⟨hr.1,hrb⟩,ha⟩))
  rw [← contMDiffAt_iff_contDiffAt,modelWithCornersSelf_prod,← chartedSpaceSelf_prod] at hc
  have hm : ContMDiffAt (𝓘(ℝ, ℝ).prod model) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) ∞
      (fun z : ℝ × (A.chart p).Domain => (z.1,C z.2)) y :=
    contMDiffAt_fst.prodMk (contMDiffAt_extChartAt.comp y contMDiffAt_snd)
  apply ContMDiffAt.contMDiffWithinAt
  apply (hc.comp y hm).congr_of_eventuallyEq
  have hN : ∀ᶠ z : ℝ × (A.chart p).Domain in 𝓝 y, z.2 ∈ C.source :=
    continuous_snd.continuousAt.eventually (extChartAt_source_mem_nhds (I := model) y.2)
  filter_upwards [hN] with z hz
  exact congrArg (P z.1) (C.left_inv hz).symm

end BryantOrbifold

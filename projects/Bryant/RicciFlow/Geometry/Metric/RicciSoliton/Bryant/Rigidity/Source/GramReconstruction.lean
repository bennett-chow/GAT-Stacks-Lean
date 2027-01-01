/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.AngularJets
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.ScalarOscillation

/-! # Recovering each finite Cartesian metric jet from the polar estimates -/

noncomputable section
open Set Filter Topology Manifold
open scoped ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
namespace BryantBlueprint

local notation "L∞" => comap (norm : Cart → ℝ) atTop

theorem JetBoundAlong.mul {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {p : Cart → D} {n : ℕ} {u v : D → ℝ} (hu : JetBoundAlong p n u)
    (hv : JetBoundAlong p n v)
    (hs : ∀ᶠ x in L∞, ContDiffAt ℝ ∞ u (p x) ∧ ContDiffAt ℝ ∞ v (p x)) :
    JetBoundAlong p n (fun y => u y * v y) := hu.bilinear hv (ContinuousLinearMap.mul ℝ ℝ) hs

theorem JetBoundAlong.bilinearForm_of_components {G : Cart → CartesianBilinear} {n : ℕ}
    (hs : ∀ᶠ x in L∞, ContDiffAt ℝ ∞ G x)
    (h : ∀ v w : Cart, JetBoundAlong id n (fun x => G x v w)) : JetBoundAlong id n G := by
  let e := EuclideanSpace.basisFun (Fin 4) ℝ
  let A (ij : Fin 4 × Fin 4) : CartesianBilinear →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (e ij.2)).comp
      (ContinuousLinearMap.apply ℝ CartesianCovector (e ij.1))
  apply JetBoundAlong.of_components A _ hs (fun ij => h (e ij.1) (e ij.2))
  intro Q hQ
  have hq (i j : Fin 4) : Q (e i) (e j) = 0 := hQ (i, j)
  ext v w
  change Q v w = 0
  conv_lhs => rw [← e.sum_repr' v, ← e.sum_repr' w]
  simp [map_sum, map_smul, hq]

namespace NormalEndChart
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

theorem inverseSpeedJet {n : ℕ} (h : JetBoundAlong id n (fun x => metricScalarAt g (C.chart x)))
    (hl : Tendsto (fun x => metricScalarAt g (C.chart x)) L∞ (𝓝 0)) :
    JetBoundAlong id n (fun x => (1 - metricScalarAt g (C.chart x))⁻¹) := by
  apply h.comp_limit (v := fun t : ℝ => (1 - t)⁻¹) (V := Iio (1 : ℝ)) _ hl isOpen_Iio
    (show (0 : ℝ) ∈ Iio 1 by norm_num)
  · exact (contDiffOn_const.sub contDiffOn_id).inv fun _ hx => sub_ne_zero.mpr (ne_of_gt hx)
  · exact (tendsto_comap.eventually_gt_atTop C.start).mono fun x hx => C.chartScalar_smoothAt hx

theorem polarGram_eventually_smooth (v w : Cart) :
    ∀ᶠ x in L∞, ContDiffAt ℝ ∞ (C.polarGram v w) (radialParameter x) := by
  filter_upwards [tendsto_comap.eventually_gt_atTop C.start] with x hx
  have hn := norm_radialDirection (C.start_pos.trans hx)
  exact C.polarGram_smoothAt v w (p := (‖x‖, radialDirection x)) hx
    (norm_ne_zero_iff.mp (by rw [hn]; norm_num))

theorem gramJet_of_polar {n : ℕ}
    (hp : ∀ v w : Cart, JetBoundAlong radialParameter n (C.polarGram v w))
    (hR : JetBoundAlong id n (fun x => metricScalarAt g (C.chart x)))
    (hl : Tendsto (fun x => metricScalarAt g (C.chart x)) L∞ (𝓝 0)) :
    JetBoundAlong id n C.gram := by
  let u := fun x => (1 - metricScalarAt g (C.chart x))⁻¹
  let b := fun (v x : Cart) => inner ℝ (radialDirection x) v
  have hu := C.inverseSpeedJet hR hl
  have hns : ∀ᶠ x in L∞, ContDiffAt ℝ ∞ radialDirection x := by
    filter_upwards [tendsto_comap.eventually_gt_atTop (0 : ℝ)] with x hx
    exact ((contDiffAt_norm (n := ∞) ℝ (norm_pos_iff.mp hx)).inv hx.ne').smul contDiffAt_id
  have hb (v : Cart) : JetBoundAlong id n (b v) :=
    (show JetBoundAlong id n radialDirection from polynomialJetGrowth_radialDirection n).clm
      ((innerSL ℝ).flip v) hns
  have hbs (v : Cart) : ∀ᶠ x in L∞, ContDiffAt ℝ ∞ (b v) x := hns.mono fun x hx =>
    ((innerSL ℝ).flip v).contDiff.contDiffAt.comp _ hx
  have hus : ∀ᶠ x in L∞, ContDiffAt ℝ ∞ u x := by
    filter_upwards [hl (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
      tendsto_comap.eventually_gt_atTop C.start] with x hx hr
    exact (contDiffAt_const.sub (C.chartScalar_smoothAt hr)).inv (sub_ne_zero.mpr (ne_of_gt hx))
  have hrs : ∀ᶠ x in L∞, ContDiffAt ℝ ∞ radialParameter x :=
    (tendsto_comap.eventually_gt_atTop (0 : ℝ)).mono fun _ hx => radialParameter_smoothAt hx
  have hsrc : ∀ᶠ x in L∞, x ∈ C.chart.source := by
    rw [C.source_eq]; exact tendsto_comap.eventually_gt_atTop _
  apply JetBoundAlong.bilinearForm_of_components
    (hsrc.mono fun x hx => C.gram_smooth.contDiffAt (C.chart.open_source.mem_nhds hx))
  intro v w
  have hps := C.polarGram_eventually_smooth v w
  have hc := (show JetBoundAlong id n radialParameter from polynomialJetGrowth_radialParameter n)
    |>.comp_local (hp v w) (hrs.and hps)
  have hm := hu.mul (hb v) (hus.and (hbs v))
  have hms := (hus.and (hbs v)).mono fun x hx => hx.1.mul hx.2
  have hmm := hm.mul (hb w) (hms.and (hbs w))
  have hms' := (hms.and (hbs w)).mono fun x hx => hx.1.mul hx.2
  apply (hc.add hmm (((hrs.and hps).mono fun x hx => hx.2.comp x hx.1).and hms')).congr
  filter_upwards [hsrc] with x hx
  filter_upwards [C.chart.open_source.mem_nhds hx] with y hy
  exact (C.gram_eq_polarGram hy v w).symm

theorem gramJet_zero_of_angular (h : C.BoundedAngularMetricJets)
    (hl : Tendsto (fun x => metricScalarAt g (C.chart x)) L∞ (𝓝 0)) :
    JetBoundAlong id 0 C.gram := by
  apply C.gramJet_of_polar _ _ hl
  · intro v w
    apply JetBoundAlong.zero_iff.mpr
    apply (h.angularSize C v w 0).of_le
    filter_upwards [C.polarGram_eventually_smooth v w] with x hx
    change ‖C.polarGram v w (‖x‖, radialDirection x)‖ ≤ ‖angularJet _ 0 (‖x‖, radialDirection x)‖
    rw [angularJet_eq_slice hx]; simp
  · apply JetBoundAlong.zero_iff.mpr
    apply (PolynomialSize.const (1 : ℝ)).of_le
    filter_upwards [hl.norm.eventually (gt_mem_nhds (show ‖(0 : ℝ)‖ < 1 by norm_num))]
      with x hx
    simpa using hx.le

end NormalEndChart
end BryantBlueprint

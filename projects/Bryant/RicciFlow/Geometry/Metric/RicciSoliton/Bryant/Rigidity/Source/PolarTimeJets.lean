/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.PolarTensorJets
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.ScalarOscillation
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.CurvatureJets

/-! # Polar velocity estimates from intrinsic curvature

The projected metric equation involves only the current metric, the tangential
Ricci tensor, the reciprocal of the squared potential speed, and the inverse
potential radius. Each component therefore has derivatives through the same order
as these inputs. The nonzero potential speed is used only near infinity.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold
open scoped Topology ContDiff Manifold RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
namespace BryantBlueprint.NormalEndChart
local notation "I₄" => 𝓘(ℝ, Cart)
local notation "L∞" => comap (norm : Cart → ℝ) atTop
local notation "D" => ℝ × Cart
local notation "e₄" => EuclideanSpace.basisFun (Fin 4) ℝ
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Cart M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

/-- The uniform scalar limit protects the speed reciprocal without adding a curvature sign. -/
theorem scalarReciprocal_bounds (C : NormalEndChart g f) {n : ℕ}
    (h : JetBoundAlong id n C.chartScalar) (hr : Tendsto C.chartScalar L∞ (𝓝 0)) :
    JetBoundAlong id n (fun x => (1 - C.chartScalar x)⁻¹) := by
  have hs : ∀ᶠ x in L∞, ContDiffAt ℝ ∞ C.chartScalar x :=
    (tendsto_comap.eventually_gt_atTop C.start).mono fun x hx => C.chartScalar_smoothAt hx
  exact h.comp_limit (v := fun r => (1 - r)⁻¹) hs hr isOpen_Iio (show (0 : ℝ) < 1 by norm_num)
    (fun r hr => ((contDiffAt_const.sub contDiffAt_id).inv (sub_pos.mpr hr).ne').contDiffWithinAt)

/-- Jet control of the actual polar time derivative from fixed Cartesian metric, Ricci, and scalar
coefficients. Differentiating once in time has incurred no loss in the input curvature order. -/
theorem timePartial_polarGram_bounds (C : NormalEndChart g f) (hsol : PositiveSolitonChart g f)
    {n : ℕ} (hG : JetBoundAlong id n C.gram) (hRic : ∀ u v : Cart,
      JetBoundAlong id n (C.chartRicci u v)) (hScalar : JetBoundAlong id n C.chartScalar)
    (hR : Tendsto C.chartScalar L∞ (𝓝 0)) (v w : Cart) :
    JetBoundAlong radialParameter n (timePartial (C.polarGram v w)) := by
  let R : D → ℝ := C.chartScalar ∘ polarPoint
  let B (x : Cart) : CartesianBilinear :=
    (ricciTensor g (C.chart x)).bilinearComp (mfderiv I₄ I₄ C.chart x) (mfderiv I₄ I₄ C.chart x)
  let T (p : D) := B (polarPoint p) (polarTangent p.2 v) (polarTangent p.2 w)
  let V (p : D) := 1 / p.1
  let J (p : D) := (1 - R p)⁻¹
  let H := C.polarGram v w
  have hBs (i j : Fin 4) : ContDiffOn ℝ ∞ (fun x => B x (e₄ i) (e₄ j)) C.chart.source :=
    C.chartRicci_smoothOn (e₄ i) (e₄ j)
  have hT : JetBoundAlong radialParameter n T :=
    C.polarPair_bounds B (fun i j => hRic (e₄ i) (e₄ j)) hBs v w
  have hRs (p : D) (hs : C.start < p.1) (hy : p.2 ≠ 0) : ContDiffAt ℝ ∞ R p :=
    (C.chartScalar_smoothAt ((C.source_iff _).mp (C.polarPoint_mem hs hy))).comp p
      (polarPoint_smoothAt hy)
  have hRlim : Tendsto (R ∘ radialParameter) L∞ (𝓝 0) := by
    apply hR.congr'
    filter_upwards [tendsto_comap.eventually_gt_atTop (0 : ℝ)] with x hx
    exact congrArg C.chartScalar (polarPoint_radialParameter hx).symm
  have hRjet : JetBoundAlong radialParameter n R :=
    C.bounds_comp_polarPoint hScalar (fun x hx =>
      (C.chartScalar_smoothAt ((C.source_iff x).mp hx)).contDiffWithinAt)
  have hJ : JetBoundAlong radialParameter n J := hRjet.comp_limit (v := fun r => (1 - r)⁻¹)
    (C.eventually_polar_regular.mono fun x hx => hRs _ hx.1 hx.2) hRlim isOpen_Iio
    (show (0 : ℝ) < 1 by norm_num) (fun r hr =>
      ((contDiffAt_const.sub contDiffAt_id).inv (sub_pos.mpr hr).ne').contDiffWithinAt)
  have hgood : ∀ᶠ x in L∞, (C.start < (radialParameter x).1 ∧ (radialParameter x).2 ≠ 0)
      ∧ R (radialParameter x) < 1 :=
    C.eventually_polar_regular.and (hRlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)))
  have hsm := hgood.mono fun x ⟨⟨hs, hy⟩, hr⟩ =>
    show ContDiffAt ℝ ∞ V (radialParameter x) ∧ ContDiffAt ℝ ∞ H (radialParameter x) ∧
      ContDiffAt ℝ ∞ J (radialParameter x) ∧ ContDiffAt ℝ ∞ T (radialParameter x) from
        ⟨contDiffAt_const.div contDiffAt_fst (C.start_pos.trans hs).ne',
          C.polarGram_smoothAt v w hs hy,
          (contDiffAt_const.sub (hRs _ hs hy)).inv (sub_pos.mpr hr).ne',
          C.polarPair_smoothAt B hBs v w hs hy⟩
  have hVH := (inv_time_bounds n).bilinear (C.polarGram_bounds hG v w)
    (ContinuousLinearMap.mul ℝ ℝ) (hsm.mono fun _ h => ⟨h.1, h.2.1⟩)
  have hJT := hJ.bilinear hT (ContinuousLinearMap.mul ℝ ℝ) (hsm.mono fun _ h => h.2.2)
  let L (a : ℝ) := (ContinuousLinearMap.mul ℝ ℝ) a
  have hneg := hVH.clm (L (-2)) (hsm.mono fun _ h => h.1.mul h.2.1)
  have hpos := hJT.clm (L 2) (hsm.mono fun _ h => h.2.2.1.mul h.2.2.2)
  have hsum := hneg.add hpos (hsm.mono fun _ h =>
    ⟨(L (-2)).contDiff.contDiffAt.comp _ (h.1.mul h.2.1),
      (L 2).contDiff.contDiffAt.comp _ (h.2.2.1.mul h.2.2.2)⟩)
  apply hsum.congr
  filter_upwards [hgood] with x hx
  let p := radialParameter x
  have hs : ∀ᶠ q : D in 𝓝 p, C.start < q.1 :=
    (isOpen_lt continuous_const continuous_fst).mem_nhds hx.1.1
  have hy : ∀ᶠ q : D in 𝓝 p, q.2 ≠ 0 := continuous_snd.continuousAt.eventually_ne hx.1.2
  have hr : ∀ᶠ q : D in 𝓝 p, R q < 1 := (hRs p hx.1.1 hx.1.2).continuousAt.eventually_lt
    continuousAt_const hx.2
  filter_upwards [hs, hy, hr] with q hq hyq hrq
  rw [C.timePartial_polarGram hsol v w hq hyq hrq]
  change -2 * ((1 / q.1) * H q) + 2 * ((1 - R q)⁻¹ * T q) =
    -(2 / q.1) * H q + 2 / (1 - R q) * T q
  ring

end BryantBlueprint.NormalEndChart

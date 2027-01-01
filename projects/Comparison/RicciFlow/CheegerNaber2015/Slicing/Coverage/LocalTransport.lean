/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Geometry.Connection.LocalFrameRegularity
import DifferentialGeometry.Geometry.Operator.Divergence
import RicciFlow.CheegerNaber2015.Slicing.Coverage.LiftPath
import RicciFlow.CheegerNaber2015.Slicing.Coverage.MissedMass
import RicciFlow.CheegerNaber2015.Slicing.CoverageConstants.SourceBall
import RicciFlow.Geometry.Operator.LocalGradientCutoff

/-! Source-volume estimate for translates missed by the original splitting map. -/

noncomputable section

open Bundle Manifold Set Filter MeasureTheory
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry

open Analysis.ODE Integral.Measure Geometry.Operator Geometry.Connection Geometry.Riemannian
open HorizontalLift

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] in
private theorem measurableSet_missed_translate {g : SmoothRiemannianMetric I M} {k : ℕ}
    {u : Fin k → M → ℝ} {p : M} {δ τ : ℝ} (hu : IsComponentSplittingOnBall g u p 2 δ)
    (hτ : τ ≤ 2) (v : Target k) :
    MeasurableSet (riemannianBallOf g p τ ∩
      {z | euclideanTuple u z + v ∉ euclideanTuple u '' riemannianBallOf g p 1}) := by
  classical
  let A := riemannianBallOf g p τ
  let f := euclideanTuple u
  let B := f '' riemannianBallOf g p 1
  have hA : MeasurableSet A :=
    (isOpen_lt (continuous_riemannianEDist g p) continuous_const).measurableSet
  have hcont : ContinuousOn (fun z => f z + v) A :=
    ((contMDiffOn_euclideanTuple hu.smooth).continuousOn.mono (riemannianBallOf_mono g p hτ)).add
      continuousOn_const
  let F := A.indicator (fun z => f z + v)
  have hm : Measurable F := hcont.measurable_piecewise continuousOn_const hA
  have he : A ∩ {z | f z + v ∉ B} = A ∩ F ⁻¹' Bᶜ := by
    ext z
    by_cases hz : z ∈ A <;> simp [hz, F]
  rw [show riemannianBallOf g p τ ∩ {z | f z + v ∉ B} = _ from he]
  exact hA.inter (hm hu.measurableSet_image_unitBall.compl)

variable [NeZero (Module.finrank ℝ E)] [T2Space (TangentBundle I M)]

/-- The missed-source volume for a single admissible direction is paid for by
the weight deficit and transport integrals on the original radius-two ball. -/
theorem volume_missed_translate_le_reference_integrals {g : SmoothRiemannianMetric I M}
    (hg : RiemannianMetricComplete g) {k : ℕ} {u : Fin k → M → ℝ} {p : M} {δ θ τ : ℝ}
    (hu : IsComponentSplittingOnBall g u p 2 δ) (hθ : 0 < θ) (hθh : θ ≤ 1 / 2)
    (hτ : 0 < τ) (hτ1 : τ < 1) (v : Target k) (hr : τ + (1 + 2 * θ) * ‖v‖ < 1) :
    let μ := riemannianVolumeMeasure I M g
    let U := riemannianBallOf g p 2
    let Y := field g u hθ v
    let q := goodWeight g u hθ
    μ (riemannianBallOf g p τ ∩
      {z | euclideanTuple u z + v ∉ euclideanTuple u '' riemannianBallOf g p 1}) ≤
      (∫⁻ x in U, ENNReal.ofReal (1 - q x) ∂μ) +
        ∫⁻ x in U, ENNReal.ofReal
          (|mvfderiv I q x (Y x)| + |divergence (LeviCivita g) Y x|) ∂μ := by
  let μ : Measure M := riemannianVolumeMeasure I M g
  let U := riemannianBallOf g p 2
  let D := riemannianBallOf g p 1
  let K := riemannianClosedBallOf g p 1
  let A := riemannianBallOf g p τ
  let S := A ∩ {z | euclideanTuple u z + v ∉ euclideanTuple u '' D}
  let Y := field g u hθ v
  let q := goodWeight g u hθ
  have hU : IsOpen U := isOpen_lt (continuous_riemannianEDist g p) continuous_const
  have hD : IsOpen D := isOpen_lt (continuous_riemannianEDist g p) continuous_const
  have hDK : D ⊆ K := fun x hx => (show riemannianEDistOf g p x < ENNReal.ofReal 1 from hx).le
  have hKU : K ⊆ U := fun x hx =>
    (show riemannianEDistOf g p x ≤ ENNReal.ofReal 1 from hx).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num : (1 : ℝ) < 2))
  have hDU := hDK.trans hKU
  have hθ1 : θ < 1 := by linarith
  have hC : 0 ≤ (1 + 2 * θ) * ‖v‖ := by positivity
  have hY := contMDiffOn_field g u hθ hθ1 v hU hu.smooth
  obtain ⟨X, _, _, hnear, hspeed, hc⟩ := exists_complete_bounded_vectorField_cutoff g Y
    (hg.closedEBall_isCompact p 1) hU hKU hY hC (fun x _ => speed_field_le g u hθ hθh v x)
  have hflow (z : M) (hz : z ∈ S) :=
    mapsTo_curveAt_unitInterval_ball g X hc hτ.le hC hr hz.1 hspeed
  have heq (y : M) (hy : y ∈ D) : X y = Y y := (hnear y (hDK hy)).self_of_nhds
  have hq := contMDiffOn_goodWeight g u hθ hU hu.smooth
  have hqAt y (hy : y ∈ D) : ContMDiffAt I 𝓘(ℝ) ∞ q y := hq.contMDiffAt (hU.mem_nhds (hDU hy))
  have hproj y (hy : y ∈ D) (hyq : q y ≠ 0) (a : Fin k) :
      mvfderiv I (u a) y (X y) = v a := by
    rw [heq y hy]
    exact mfderiv_field_coord_of_weight_ne_zero g u hθ hθ1 v hyq a
  let cx := fun y => |mvfderiv I q y (X y)| + |divergence (LeviCivita g) X y|
  let cy := fun y => |mvfderiv I q y (Y y)| + |divergence (LeviCivita g) Y y|
  have hcxy y (hy : y ∈ D) : cx y = cy y := by
    have hcov := (LeviCivita g).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (X.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
      ((hY.contMDiffAt (hU.mem_nhds (hDU hy))).mdifferentiableAt (by simp))
      Filter.univ_mem (hnear y (hDK hy))
    simp only [cx, cy, divergence, heq y hy, hcov]
    rfl
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hcc : ContinuousOn cx D := by
    intro y hy
    have hd := mvfderiv_apply_contMDiffAt_of_section (hqAt y hy) X.contMDiff.contMDiffAt
    exact (hd.continuousAt.abs.add
      (leviCivita_divergence_contMDiff g X).continuous.continuousAt.abs).continuousWithinAt
  have hS : MeasurableSet S := measurableSet_missed_translate hu (by linarith) v
  have hmass := volume_le_deficit_add_transport_of_hits_zero g X hc hS hD.measurableSet hflow
    (fun y hy => (hqAt y hy).mdifferentiableAt (by simp)) (fun y _ => goodWeight_mem_Icc g u hθ y)
    hcc (fun _ _ => le_rfl)
    (fun z hz => exists_weight_zero_of_translate_notMem_image X hc (hflow z hz) u v q
      (fun a y hy => ((hu.smooth a).contMDiffAt (hU.mem_nhds (hDU hy))).mdifferentiableAt (by simp))
      hproj hz.2)
  apply hmass.trans
  apply add_le_add (lintegral_mono_set (fun x hx => riemannianBallOf_mono g p
    (by linarith : τ ≤ 2) (show x ∈ A from hx.1)))
  apply le_trans _ (lintegral_mono_set hDU)
  exact (setLIntegral_congr_fun hD.measurableSet fun y hy =>
    congrArg ENNReal.ofReal (hcxy y hy)).le

end DifferentialGeometry

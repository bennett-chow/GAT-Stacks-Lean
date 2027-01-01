/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Neck.StationaryOverlap
import RicciFlow.MeasureTheory.Measure.WeakBallMass
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupSliceCoordinates

/-! # Uniform concentration radius on nearby strict-past physical slices -/
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bamler
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Soliton
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence Bamler.SmoothFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Geometry.Metric
open Metric DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry
open scoped Topology Manifold ContDiff ENNReal NNReal
namespace BryantBlueprint.SmoothCylindricalModel
open SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)
universe u v
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
    [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
    (H : SmoothCylindricalModel g f) {S : ClosedFlowSource.{u}}
    {P : MetricFlowPair.{u} (Iio (0 : ℝ))} (hB : IsFiniteTimeBlowupPair S.flow P)
    (hdom : Iio (0 : ℝ) ⊆ P.times) (e : SliceCoordinates M (P.flow.restrict hdom))
    (he : IsGeometricPresentation e (fun _ => riemannianEDistOf g) (ContMDiff I₄ 𝓘(ℝ) ∞)
      (fun _ u x => laplacian (LeviCivita g) g u x +
        g.inner x (gradFun g f x) (gradientFun g u x)))
variable {a b : ℝ} (hb : b ∈ P.times) (q : P.flow.Slice ⟨b, hb⟩)
  (hW : Ioc a b ⊆ P.times) (hT : IsGreatest (Ioc a b) b)
local notation "Q" => P.closedPointedPast (Subtype.mk b hb) q hW hT


attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
local notation "ν" => P.closedPointedPastMeasure (Subtype.mk b hb) q hW hT


include H he in
/-- A neighborhood of any strict-past time admits a common physical radius about a
fixed stationary point that carries any prescribed fraction of the distinguished row. -/
theorem exists_large_strictPast_ball_near (s₀ : Ioo a b) (x₀ : M)
    {θ : ℝ≥0∞} (hθ : θ < 1) :
    ∃ R > (0 : ℝ), ∀ᶠ (s : Ioo a b) in 𝓝 s₀,
      θ < ((Q).conjugate.probability ⟨s, Ioo_subset_Ioc_self s.2⟩).toMeasure
        (ball (strictPastSliceEquiv hdom e hb q hW hT _ s.2.2 x₀) R) := by
  let := H.connected
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let t : Iio (0 : ℝ) := ⟨b,P.subset hb⟩
  let τ (s : Ioo a b) : Iio (t : ℝ) := ⟨s,s.2.2⟩
  let w := (e t).symm q
  have ht : Continuous τ := continuous_subtype_val.subtype_mk _
  have hc := ((continuous_backwardProbabilityIn he t w).comp ht).continuousAt (x := s₀)
  obtain ⟨R,hR,hr⟩ := ProbabilityMeasure.exists_pos_eventually_lt_measure_ball hc x₀ hθ
  refine ⟨R,hR,hr.mono ?_⟩
  intro s hs
  let v : Ioc a b := ⟨s,Ioo_subset_Ioc_self s.2⟩
  let u : Iio (0 : ℝ) := ⟨s,s.2.2.trans t.2⟩
  let m := strictPastSliceEquiv hdom e hb q hW hT v s.2.2 x₀
  let π := fun z : (Q).flow.Slice v => z.val
  have hπ : Isometry π := fun _ _ => rfl
  have hE : Isometry (e u) := fun x y => he.distance _ x y
  have hm := MetricFlowPair.ofConjugateHeatFlowSupport_map_probability (ν) v
  have hμ : ((Q).conjugate.probability v).toMeasure (ball m R) =
      ((ν).probability v).toMeasure (ball (e u x₀) R) := by
    rw [← hm]
    change _ = (((Q).conjugate.probability v).toMeasure.map π) (ball (π m) R)
    erw [Measure.map_apply hπ.continuous.measurable measurableSet_ball]
    exact congrArg _ (hπ.preimage_ball m R).symm
  rw [hμ]
  change θ < (((P.flow.restrict hW).conjugateHeatKernelOfGreatest hT q).probability v).toMeasure _
  rw [(P.flow.restrict hW).conjugateHeatKernelOfGreatest_probability hT q v]
  change θ < ((P.flow.kernel _ _ s.2.2.le (e t w)).map (e u).symm) (ball x₀ R) at hs
  have hball : (e u).symm ⁻¹' ball x₀ R = ball (e u x₀) R := by
    ext z
    change dist ((e u).symm z) x₀ < R ↔ dist z (e u x₀) < R
    rw [← hE.dist_eq ((e u).symm z) x₀,(e u).apply_symm_apply z]
  erw [Measure.map_apply (e u).symm.continuous.measurable measurableSet_ball] at hs
  rw [hball] at hs
  have hq : e t w = q := (e t).apply_symm_apply q
  rw [hq] at hs
  exact hs

end BryantBlueprint.SmoothCylindricalModel

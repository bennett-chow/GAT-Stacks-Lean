/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupBallGeometry
import RicciFlow.Bamler.MetricFlow.ClosedPointedPast

/-! # Physical spatial coordinates in a retained, terminally supported steady chart -/
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bamler
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator Bamler.MetricFlow
open scoped Topology Manifold ContDiff ENNReal
namespace BryantBlueprint.SmoothCylindricalModel
local notation "I₄" => 𝓘(ℝ, Euc 4)
universe u
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
  {P : MetricFlowPair.{u} (Iio (0 : ℝ))} (hdom : Iio (0 : ℝ) ⊆ P.times)
  (e : SliceCoordinates M (P.flow.restrict hdom))
  (he : IsGeometricPresentation e (fun _ => riemannianEDistOf g) (ContMDiff I₄ 𝓘(ℝ) ∞)
    (fun _ u x => laplacian (LeviCivita g) g u x +
      g.inner x (gradFun g f x) (gradientFun g u x)))
  {a b : ℝ} (hb : b ∈ P.times) (q : P.flow.Slice ⟨b, hb⟩)
  (hW : Ioc a b ⊆ P.times) (hT : IsGreatest (Ioc a b) b)
local notation "Q" => P.closedPointedPast (Subtype.mk b hb) q hW hT

/-- Each strict-past support equals the entire original steady slice, in its
stationary physical coordinates. -/
def strictPastSliceEquiv (s : Ioc a b) (hs : (s : ℝ) < b) : M ≃ (Q).flow.Slice s where
  toFun y := ⟨e ⟨s,P.subset (hW s.2)⟩ y,by
    change _ ∈ ((P.closedPointedPastMeasure ⟨b, hb⟩ q hW hT).probability s).toMeasure.support
    rw [P.closedPointedPastMeasure_support ⟨b, hb⟩ q hW hT s hs]
    trivial⟩
  invFun z := (e ⟨s,P.subset (hW s.2)⟩).symm z.val
  left_inv _ := (e _).symm_apply_apply _
  right_inv _ := Subtype.ext ((e _).apply_symm_apply _)

include he in
theorem strictPastSliceEquiv_edist (s : Ioc a b) (hs : (s : ℝ) < b) (x y : M) :
    let j := strictPastSliceEquiv hdom e hb q hW hT s hs
    edist (j x) (j y) = riemannianEDistOf g x y := by
  exact he.distance ⟨s,P.subset (hW s.2)⟩ x y

omit [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M] in
theorem continuous_strictPastSliceEquiv_symm (s : Ioc a b) (hs : (s : ℝ) < b) :
    Continuous (strictPastSliceEquiv hdom e hb q hW hT s hs).symm :=
  (e _).symm.continuous.comp continuous_subtype_val

end BryantBlueprint.SmoothCylindricalModel

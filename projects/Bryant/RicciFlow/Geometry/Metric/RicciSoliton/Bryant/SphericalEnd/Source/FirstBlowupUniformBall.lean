/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupActualBall

/-! # Uniform spatial curvature radius from a compact lower bound in the steady limit -/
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

include H hB he in
/-- A lower bound on the entire buffered limiting ball gives the same quarter bound
on the original closed time slices. Its numerical value can be set before choosing the slice. -/
theorem firstBlowup_ball_curvatureRadius_of_bound
    {t : ℕ → Ico 0 S.endTime} {p : ∀ n, S.flow.Slice (t n)} {l : ℕ → ℝ≥0}
    [∀ n, NeZero (l n)] {B : FirstBlowupSlab S t p l a b}
    {q₀ : (Q).flow.Slice ⟨b, B.greatest.1⟩} (D : B.RadiusAtlas ν q₀)
    {ns : ℕ → ℕ} (hns : StrictMono ns) (s : Ioc a b)
    (hs₀ : a + 1 < (s : ℝ)) (hs : (s : ℝ) < b)
    (htw : MetricFlowPair.ConvergesWithinOnCompacts
      (fun o => B.nativePairs B.rescaled ν D.1 (o.map ns))
      (D.2.2.terminalCorrespondence.reindex (Option.map ns)) ({b} ∪ {(s : ℝ)}))
    (hc : ∀ n, (s : ℝ) ∈ D.2.2.terminalCorrespondence.commonTimes (some (ns n)) none)
    (m : ∀ n, (MetricFlowPair.ofConjugateHeatFlowSupport
      (B.measure B.rescaled (D.1 (ns n)))).flow.Slice s) (m₀ : (Q).flow.Slice s)
    (hm : Tendsto (fun n => D.2.2.terminalCorrespondence.embedding (some (ns n))
      ⟨s, (hc n).1⟩ (m n)) atTop
      (𝓝 (D.2.2.terminalCorrespondence.embedding none ⟨s, (hc 0).2⟩ m₀)))
    {R : ℝ} (hR : 0 ≤ R) {d : ℝ≥0} (hd : 0 < d)
    (hmin : ∀ z ∈ closedBall m₀ (R + 2), (d : ℝ≥0∞) < D.2.2.radius ⟨s, z⟩) :
    ∀ᶠ n in atTop, ∀ ξ ∈ closedBall (m n) R,
      ENNReal.ofReal ((d : ℝ) / 4) < curvatureRadius (B.solution (D.1 (ns n))) ξ.val s := by
  classical
  let C := D.2.2.terminalCorrespondence
  let f₀ := C.embedding none ⟨s,(hc 0).2⟩
  let fₙ := fun n => C.embedding (some (ns n)) ⟨s,(hc n).1⟩
  let L := f₀ '' closedBall m₀ (R + 2)
  let : ProperSpace ((Q).flow.Slice s) := H.firstBlowup_limit_properSpace hdom e he hb q hW hT s
  have hcpt : IsCompact L :=
    (isCompact_closedBall m₀ (R + 2)).image (C.continuous_embedding none _)
  have cover := H.firstBlowup_slice_chart_cover hB hdom e he hb q hW hT D s hs₀ hs
  obtain ⟨T,hcap⟩ := H.firstBlowup_finite_chart_cover hB hdom e he hb q hW hT
    D.2.2.chart D.2.2.timewise hns s hs cover htw hc m m₀ hm hR
  apply eventually_uniform_bound_of_compact_capture (j := fₙ) hcpt
  · intro ε hε
    filter_upwards [hcap ε hε] with n hn
    intro ξ hξ
    obtain ⟨z,hz,hz'⟩ := (hn ξ hξ).2
    exact mem_thickening_iff.mpr ⟨f₀ z,⟨z,hz,rfl⟩,hz'⟩
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨i,h,y,rfl⟩ := cover z
    have hpos : 0 < (d : ℝ) := by exact_mod_cast hd
    refine ⟨(d : ℝ)/4,div_pos hpos (by norm_num),?_⟩
    apply FirstBlowupSlab.neighborhood_radius_lower_of_chart (D.2.2.chart i) (D.2.2.timewise i)
      ⟨s,h⟩ hs y hd (hmin _ hz) _ hns htw hc
    intro xs hx
    have hiff := D.2.2.point_iff id
    rw [Option.map_id] at hiff
    exact D.2.2.point_limits _ hs xs ((hiff _ _).mp hx)

end BryantBlueprint.SmoothCylindricalModel

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupFiniteCover
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupNeighborhoodRadius

/-! # Original curvature-radius lower bounds over entire retained balls -/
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
/-- A retained ball of arbitrary fixed radius in the smooth first blowup has a
positive lower bound on the original two-sided curvature radius, uniform over
every point of the entire closed-manifold ball and all sufficiently late stages. -/
theorem firstBlowup_ball_curvatureRadius_lower
    {t : ℕ → Ico 0 S.endTime} {p : ∀ n, S.flow.Slice (t n)} {l : ℕ → ℝ≥0}
    [∀ n, NeZero (l n)] {B : FirstBlowupSlab S t p l a b}
    {ρ : ℕ → ℕ} {U J : Set ℝ}
    {C : Correspondence (fun o => (B.nativePairs B.rescaled ν ρ o).flow) U} {ι : Type*}
    (K : ι → ConvergenceChart (B.nativePairs B.rescaled ν ρ) C J)
    (htime : ∀ i, TimewiseTendsto (K i))
    {ns : ℕ → ℕ} (hns : StrictMono ns) (s : Ioc a b) (hs : (s : ℝ) < b)
    (hcover : ∀ x : (Q).flow.Slice s, ∃ i, ∃ h : (s : ℝ) ∈ (K i).lim.times,
      ∃ z, (K i).lim.slice ⟨s,h⟩ z = x)
    (rad : (Q).flow.SpaceTime → ℝ≥0∞)
    (hr : ∀ x : (Q).flow.Slice s, 0 < rad ⟨s,x⟩)
    (hlim : ∀ x : (Q).flow.Slice s, ∀ xs : ∀ k,
      (B.nativePairs B.rescaled ν ρ (some k)).flow.SpaceTime,
      C.PointConvergesWithin (fun o => (extend (P := B.nativePairs B.rescaled ν ρ) ⟨s,x⟩ xs o).time)
        (fun o => (extend (P := B.nativePairs B.rescaled ν ρ) ⟨s,x⟩ xs o).point) J →
      Tendsto (fun k => curvatureRadius (B.solution (ρ k)) (xs k).point.val (xs k).time)
        atTop (𝓝 (rad ⟨s,x⟩)))
    (htw : MetricFlowPair.ConvergesWithinOnCompacts
      (fun o => B.nativePairs B.rescaled ν ρ (o.map ns)) (C.reindex (Option.map ns))
      (J ∪ {(s : ℝ)}))
    (hc : ∀ n, (s : ℝ) ∈ C.commonTimes (some (ns n)) none)
    (m : ∀ n, (MetricFlowPair.ofConjugateHeatFlowSupport
      (B.measure B.rescaled (ρ (ns n)))).flow.Slice s)
    (m₀ : (Q).flow.Slice s)
    (hm : Tendsto (fun n => C.embedding (some (ns n)) ⟨s,(hc n).1⟩ (m n)) atTop
      (𝓝 (C.embedding none ⟨s,(hc 0).2⟩ m₀))) {R : ℝ} (hR : 0 ≤ R) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop, ∀ ξ ∈ closedBall (m n) R,
      ENNReal.ofReal r < curvatureRadius (B.solution (ρ (ns n))) ξ.val s := by
  classical
  let f₀ := C.embedding none ⟨s,(hc 0).2⟩
  let fₙ := fun n => C.embedding (some (ns n)) ⟨s,(hc n).1⟩
  let L := f₀ '' closedBall m₀ (R + 2)
  let : ProperSpace ((Q).flow.Slice s) := H.firstBlowup_limit_properSpace hdom e he hb q hW hT s
  have hcpt : IsCompact L :=
    (isCompact_closedBall m₀ (R + 2)).image (C.continuous_embedding none _)
  obtain ⟨T,hT'⟩ := H.firstBlowup_finite_chart_cover hB hdom e he hb q hW hT K htime hns
    s hs hcover htw hc m m₀ hm hR
  apply exists_eventually_uniform_radius_of_compact_capture (j := fₙ) hcpt
  · intro ε hε
    filter_upwards [hT' ε hε] with n hn
    intro ξ hξ
    obtain ⟨z,hz,hd⟩ := (hn ξ hξ).2
    exact mem_thickening_iff.mpr ⟨f₀ z,⟨z,hz,rfl⟩,hd⟩
  · rintro _ ⟨x,_,rfl⟩
    obtain ⟨i,h,y,rfl⟩ := hcover x
    exact FirstBlowupSlab.exists_neighborhood_radius_lower_of_chart (K i) (htime i)
      ⟨s,h⟩ hs y (hr _) (hlim _) hns htw hc

end BryantBlueprint.SmoothCylindricalModel

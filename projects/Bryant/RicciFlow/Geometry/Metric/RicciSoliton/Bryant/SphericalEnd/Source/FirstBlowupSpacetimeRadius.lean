/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupEveryPoint
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupSliceCoordinates

/-! # Positive first-limit curvature radius on compact physical spacetime cylinders -/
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
/-- Stationary physical coordinates give a continuous map of the open interior slab
into the terminally supported pointed past, including joint spatial and time dependence. -/
theorem continuous_strictPast_physical :
    Continuous (fun z : M × Ioo a b => (⟨⟨z.2, Ioo_subset_Ioc_self z.2.2⟩,
      strictPastSliceEquiv hdom e hb q hW hT _ z.2.2.2 z.1⟩ : (Q).flow.SpaceTime)) := by
  let := H.connected
  let φ := H.physicalCanonicalRegularChart hB hdom e he
  let ψ := P.closedPointedPastRegularChart hb q hW hT φ
  let t (r : Ioo a b) : Iio (0 : ℝ) := ⟨r,P.subset (hW (Ioo_subset_Ioc_self r.2))⟩
  let v (z : M × Ioo a b) : M × Iio (0 : ℝ) := (z.1,t z.2)
  have hv : Continuous v := continuous_fst.prodMk
    ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
  let E := steadyProductGauge g f H.complete H.steady
  let tm (r : Ioo a b) : ψ.times := ⟨r,⟨(t r).2,r.2⟩⟩
  have hm : Continuous (fun z : M × Ioo a b => tm z.2) :=
    (continuous_subtype_val.comp continuous_snd).subtype_mk _
  have hw := ψ.isOpenEmbedding_toSpaceTime.continuous.comp
    ((continuous_fst.comp (E.symm.continuous.comp hv)).prodMk hm)
  apply hw.congr
  intro z
  let Φ := DifferentialGeometry.PDE.RicciFlow.Soliton.canonicalFlowDiffeomorph
    g (-f) 0 H.complete H.steady (t z.2)
  apply congrArg (fun x : (Q).flow.Slice ⟨z.2,Ioo_subset_Ioc_self z.2.2⟩ =>
    (⟨⟨z.2, Ioo_subset_Ioc_self z.2.2⟩,x⟩ : (Q).flow.SpaceTime))
  apply Subtype.ext
  exact congrArg (e (t z.2)) (Φ.apply_symm_apply z.1)

include H hB he in
/-- A single positive number bounds the native limiting radius below at every
stationary point of a compact spatial set throughout a compact interior time band. -/
theorem firstBlowup_compact_spacetime_radius
    {t : ℕ → Ico 0 S.endTime} {p : ∀ n, S.flow.Slice (t n)} {l : ℕ → ℝ≥0}
    [∀ n, NeZero (l n)] {B : FirstBlowupSlab S t p l a b}
    {q₀ : (Q).flow.Slice ⟨b, B.greatest.1⟩} (D : B.RadiusAtlas ν q₀)
    {K : Set M} (hK : IsCompact K) {T : Set (Ioo a b)} (hT' : IsCompact T)
    (hbuf : ∀ s ∈ T, a + 1 < (s : ℝ)) :
    ∃ d : ℝ≥0, 0 < d ∧ ∀ x ∈ K, ∀ s ∈ T, (d : ℝ≥0∞) < D.2.2.radius
      ⟨⟨s, Ioo_subset_Ioc_self s.2⟩, strictPastSliceEquiv hdom e hb q hW hT _ s.2.2 x⟩ := by
  classical
  let F (z : M × Ioo a b) : (Q).flow.SpaceTime := ⟨⟨z.2, Ioo_subset_Ioc_self z.2.2⟩,
    strictPastSliceEquiv hdom e hb q hW hT _ z.2.2.2 z.1⟩
  have hc : Continuous F := H.continuous_strictPast_physical hB hdom e he hb q hW hT
  have hpos : ∀ z ∈ K ×ˢ T, 0 < D.2.2.radius (F z) := fun z hz =>
    (H.firstBlowup_mem_chart_of_steady hB hdom e he hb q hW hT D (F z)
      (hbuf z.2 hz.2) z.2.2.2).1
  have hr : ContinuousOn (D.2.2.radius ∘ F) (K ×ˢ T) :=
    D.2.2.continuous.comp hc.continuousOn (fun z _ => z.2.2.2)
  rcases (K ×ˢ T).eq_empty_or_nonempty with hem | hne
  · refine ⟨1,zero_lt_one,fun x hx s hs => ?_⟩
    exact (Set.notMem_empty (x,s) (hem ▸ (show (x,s) ∈ K ×ˢ T from ⟨hx,hs⟩))).elim
  obtain ⟨z,hz,hm⟩ := (hK.prod hT').exists_isMinOn hne hr
  obtain ⟨d,hd,hd'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (hpos z hz)
  refine ⟨d,by exact_mod_cast hd,fun x hx s hs => ?_⟩
  exact hd'.trans_le (hm (show (x,s) ∈ K ×ˢ T from ⟨hx,hs⟩))

end BryantBlueprint.SmoothCylindricalModel

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupSpacetimeRadius
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupUniformMass

/-! # Fixed concentration and curvature radii in a first-limit time neighborhood -/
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
/-- In a whole neighborhood of an interior first time, the terminal row lies mostly in
one fixed ball and the entire enlarged ball has one uniform positive limiting radius. -/
theorem exists_firstBlowup_ball_bounds_near_time
    {t : ℕ → Ico 0 S.endTime} {p : ∀ n, S.flow.Slice (t n)} {l : ℕ → ℝ≥0}
    [∀ n, NeZero (l n)] {B : FirstBlowupSlab S t p l a b}
    {q₀ : (Q).flow.Slice ⟨b, B.greatest.1⟩} (D : B.RadiusAtlas ν q₀)
    (s₀ : Ioo a b) (hs₀ : a + 1 < (s₀ : ℝ)) (x₀ : M) {θ : ℝ≥0∞} (hθ : θ < 1) (T : ℝ) :
    ∃ R > (0 : ℝ), ∃ d : ℝ≥0, 0 < d ∧ ∀ᶠ (s : Ioo a b) in 𝓝 s₀,
      let v : Ioc a b := ⟨s, Ioo_subset_Ioc_self s.2⟩
      let m := strictPastSliceEquiv hdom e hb q hW hT v s.2.2 x₀
      θ < ((Q).conjugate.probability v).toMeasure (ball m R) ∧
        ∀ z ∈ closedBall m (2 * R + 1 + T), (d : ℝ≥0∞) < D.2.2.radius ⟨v, z⟩ := by
  obtain ⟨R,hR,hm⟩ := H.exists_large_strictPast_ball_near hdom e he hb q hW hT s₀ x₀ hθ
  let K := riemannianClosedBallOf g x₀ (2*R+1+T)
  have hc : IsCompact K := H.complete.closedEBall_isCompact _ _
  let : LocallyCompactSpace (Ioo a b) := isOpen_Ioo.isOpenEmbedding_subtypeVal.locallyCompactSpace
  let W := {s : Ioo a b | a+1 < (s : ℝ)}
  have hW' : IsOpen W := isOpen_lt continuous_const continuous_subtype_val
  obtain ⟨L,hL,hsi,hLW⟩ := exists_compact_between (isCompact_singleton (x := s₀)) hW'
    (singleton_subset_iff.mpr hs₀)
  obtain ⟨d,hd,hmin⟩ := H.firstBlowup_compact_spacetime_radius hB hdom e he hb q hW hT D
    hc hL (fun z hz => hLW hz)
  refine ⟨R,hR,d,hd,?_⟩
  filter_upwards [hm,isOpen_interior.mem_nhds (hsi (mem_singleton s₀))] with s hs hsL
  refine ⟨hs,?_⟩
  intro z hz
  let v : Ioc a b := ⟨s,Ioo_subset_Ioc_self s.2⟩
  let E := strictPastSliceEquiv hdom e hb q hW hT v s.2.2
  have hdist : riemannianEDistOf g x₀ (E.symm z) ≤ ENNReal.ofReal (2*R+1+T) := by
    rw [← strictPastSliceEquiv_edist hdom e he hb q hW hT v s.2.2 x₀ (E.symm z)]
    change edist (E x₀) (E (E.symm z)) ≤ _
    rw [E.apply_symm_apply,edist_comm,edist_dist]
    exact ENNReal.ofReal_le_ofReal (mem_closedBall.mp hz)
  have hh := hmin (E.symm z) hdist s (interior_subset hsL)
  change (d : ℝ≥0∞) < D.2.2.radius ⟨v,E (E.symm z)⟩ at hh
  rwa [E.apply_symm_apply] at hh

end BryantBlueprint.SmoothCylindricalModel

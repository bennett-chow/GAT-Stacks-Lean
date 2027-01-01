/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.CompactJetBounds

/-! # Normalized moving pullbacks as smooth bilinear-map-valued fields -/

noncomputable section
open Manifold Filter Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open BryantBlueprint
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Cart)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Cart M] [IsManifold I₄ ∞ M] [T3Space M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
local notation "Two" => Tensor0SField (I := I₄) (M := M) ∞ 2

/-- The actual normalized moving tensor, with both tangent slots bundled. -/
def normalMovingForm (C : NormalEndChart g f) (r m t : ℝ) (A : Two) (y : Cart) :
    CartesianBilinear :=
  let p := normalMovingMap C r t y
  let d := mfderiv I₄ I₄ (normalMovingMap C r t) y
  let B : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Cart) ℝ :=
    (A p).compContinuousLinearMap (fun _ => d)
  let curry := (continuousMultilinearCurryFin1 ℝ Cart ℝ).toContinuousLinearEquiv
  m • curry.toContinuousLinearMap.comp B.curryLeft

omit [T3Space M] in
theorem normalMovingForm_apply (C : NormalEndChart g f) (r m t : ℝ) (A : Two) (y u v : Cart) :
    normalMovingForm C r m t A y u v = normalMovingTensor C r m t A y u v := by
  let p := normalMovingMap C r t y
  let d := mfderiv I₄ I₄ (normalMovingMap C r t) y
  apply congrArg (fun s => m * A p s)
  funext j
  fin_cases j <;> rfl

theorem normalMovingForm_contDiffOn (C : NormalEndChart g f) {r : ℝ} (hr : 0 < r)
    (m : ℝ) (A : Two) : ContDiffOn ℝ ∞ (fun p : ℝ × Cart => normalMovingForm C r m p.1 A p.2)
      (normalSpacetimeDomain C r) := by
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  apply contDiffAt_bilinear_of_pairs
  intro v w
  simpa only [normalMovingForm_apply] using (normalMovingTensor_contDiffOn C hr m A v w p hp)
    |>.contDiffAt ((normalSpacetimeDomain_isOpen C r).mem_nhds hp)

/-- Every ordinary spatial derivative of the full bilinear pullback is bounded
on every compact subset of the open limiting spacetime. -/
theorem normalMovingForm_compact_jet_bounds (C : NormalEndChart g f) (hs : PositiveSolitonChart g f)
    (hc : C.ScaledCurvatureEstimates) (hrd : C.UniformRoundLimit) (ha : C.BoundedAngularMetricJets)
    (hscalar : Tendsto (fun x => ‖x‖ * metricScalarAt g (C.chart x))
      (comap (norm : Cart → ℝ) atTop) (𝓝 (3 / 2 : ℝ)))
    {R m : ℕ → ℝ} {A : ℕ → Two} (hR : Tendsto R atTop atTop)
    (hA : ∀ i, SteadyStabilityEquation g (-f) (A i))
    (hstrip : NormalizedStripBounds atTop g f R m A) :
    SpacetimeSpatialBounds polarSpacetime (fun i t => normalMovingForm C (R i) (m i) t (A i)) := by
  intro k K hK hKD
  apply compact_bound_of_product_bounds hK
  intro p hp
  obtain ⟨ht,hy⟩ := hKD hp
  let L := (atTop : Filter ℕ) ×ˢ 𝓝 p
  let t (q : ℕ × (ℝ × Cart)) := q.2.1
  let y (q : ℕ × (ℝ × Cart)) := q.2.2
  have ht' : Tendsto t L (𝓝 p.1) := continuous_fst.continuousAt.tendsto.comp tendsto_snd
  have hy' : Tendsto y L (𝓝 p.2) := continuous_snd.continuousAt.tendsto.comp tendsto_snd
  have hgood := eventually_moving_levels C (hR.comp tendsto_fst) ht' hy' ht.2 hy
    (a := 0) (b := 2-p.1) (sub_pos.mpr ht.2) (by linarith)
  let F (q : ℕ × (ℝ × Cart)) := normalMovingForm C (R q.1) (m q.1) (t q) (A q.1)
  have hsm : ∀ᶠ q in L, ContDiffAt ℝ ∞ (F q) (y q) := by
    filter_upwards [hgood] with q hq
    have h₀ : (t q,y q) ∈ normalSpacetimeDomain C (R q.1) := ⟨hq.2.1,hq.2.2.1⟩
    exact ((normalMovingForm_contDiffOn C hq.1 (m q.1) (A q.1) _ h₀).contDiffAt
      ((normalSpacetimeDomain_isOpen C _).mem_nhds h₀)).comp _
        (contDiffAt_const.prodMk contDiffAt_id)
  have h : MovingJetBound L y k F := by
    apply MovingJetBound.bilinearForm_of_components hsm
    intro v w
    simpa only [F,L,Function.comp_apply,normalMovingForm_apply] using!
      normalMovingTensor_spatial_jets C hs hc hrd ha hscalar
      (hR.comp tendsto_fst) ht' hy' ht hy (fun q => hA q.1) (hstrip.comp tendsto_fst) k v w
  obtain ⟨B,_,hB⟩ := h
  exact ⟨B,hB.mono fun _ hi => hi k le_rfl⟩

end BryantLaw

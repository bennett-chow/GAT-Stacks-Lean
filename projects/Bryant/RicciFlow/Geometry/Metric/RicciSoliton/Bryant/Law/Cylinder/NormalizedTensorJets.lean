/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.PolarMetricJets
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.RescaledStableJets
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Blowdown.NormalChartSpacetime

/-! # Spatial estimates in the actual moving chart for stationary two-tensors -/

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

/-- An intrinsic zeroth-order estimate on each closed potential strip whose relative
heights lie strictly between zero and one. Both scales and tensor amplitudes may vary. -/
def NormalizedStripBounds {ι : Type*} (L : Filter ι) (g : SmoothRiemannianMetric I₄ M)
    (f : C^∞⟮I₄, M; ℝ⟯) (R m : ι → ℝ) (A : ι → Two) : Prop :=
  ∀ a b : ℝ, 0 < a → a < b → b < 1 → ∃ B : ℝ, ∀ᶠ i in L,
    ∃ K ≥ 0, R i * |m i| * K ≤ B ∧
      ∀ z, a * R i ≤ f z → f z ≤ b * R i → covariantJetSize g (A i) 0 z ≤ K

theorem NormalizedStripBounds.comp {ι β : Type*} {L : Filter ι} {J : Filter β} {k : β → ι}
    {R m : ι → ℝ} {A : ι → Two} (h : NormalizedStripBounds L g f R m A) (hk : Tendsto k J L) :
    NormalizedStripBounds J g f (R ∘ k) (m ∘ k) (A ∘ k) := by
  intro a b ha hab hb
  obtain ⟨B,hB⟩ := h a b ha hab hb
  exact ⟨B,hk.eventually hB⟩

private theorem normalTensorJets_on_source (C : NormalEndChart g f) (hs : PositiveSolitonChart g f)
    (hc : C.ScaledCurvatureEstimates) (hrd : C.UniformRoundLimit) (ha : C.BoundedAngularMetricJets)
    (hscalar : Tendsto (fun x => ‖x‖ * metricScalarAt g (C.chart x))
      (comap (norm : Cart → ℝ) atTop) (𝓝 (3 / 2 : ℝ)))
    {ι : Type*} {L : Filter ι} {R t m : ι → ℝ} {y : ι → Cart} {A : ι → Two} {T : ℝ} {Y : Cart}
    (hR : Tendsto R L atTop) (ht : Tendsto t L (𝓝 T)) (hy : Tendsto y L (𝓝 Y))
    (hT : T ∈ Ioo (0 : ℝ) 1) (hY : Y ≠ 0) (hpos : ∀ i, 0 < R i)
    (hreg : ∀ i, y i ≠ 0 ∧ C.start < movingHeight (R i) (t i) (Real.log ‖y i‖))
    (hA : ∀ i, SteadyStabilityEquation g (-f) (A i)) (hstrip : NormalizedStripBounds L g f R m A)
    (n : ℕ) (v w : Cart) : MovingJetBound L y n
      (fun i x => normalMovingTensor C (R i) (m i) (t i) (A i) x v w) := by
  let P i := (nonempty_pullbackGerm (normalMovingChart C (R i) (t i) (hpos i))
    (scaleMetric (R i)⁻¹ (inv_pos.mpr (hpos i)) g) (m i • A i) (isCompact_singleton (x := y i))
    (singleton_subset_iff.mpr (mem_normalMovingChart C (hpos i) (hreg i).1 (hreg i).2))).some
  have hP i : y i ∈ (P i).region := (P i).covers (mem_singleton _)
  let G := fun i => (P i).metric
  have hge := fun i => (P i).euclideanGram_agrees C (hpos i) (hP i)
  have hg : MovingJetBound L y n (fun i => euclideanGram (G i)) :=
    (polarGramModel_spatial_jets C hs hc hrd ha hscalar hR ht hy hT.2 hY n).congr
      (.of_forall fun i => (hge i).symm)
  have hi : MovingJetBound L y 0 (fun i x => (euclideanGram (G i) x).inverse) :=
    (polarGramModel_inverse_zero C hrd hscalar hR ht hy hT.2 hY).congr
      (.of_forall fun i => (hge i).symm.mono fun _ hx => congrArg _ hx)
  obtain ⟨D,hD⟩ := gram_upper_of_zero (hg.mono (Nat.zero_le n))
  have hval (k : ℕ) (V : Fin (2+k) → Cart) : MovingJetBound L y 0
      (fun i => modelCovComponent (G i) (P i).tensor k V) := by
    obtain ⟨B,hB⟩ := bounded_scaled_stable_at_moving_points C hs hc hR ht hy hT hY hpos hA hstrip k
    apply modelCovComponent_value (fun i => (P i).tensor) k V hD (B := B)
    filter_upwards [hB] with i hbi
    rw [(P i).normSq_iterCov k (hP i)]
    exact hbi
  have h := modelCovComponent_movingJets G (fun i => (P i).tensor) n hg hi hval
    0 (vec2 (I := I₄) (x := (0 : Cart)) v w)
  apply h.congr (.of_forall fun i => ?_)
  filter_upwards [(P i).region.isOpen.mem_nhds (hP i)] with x hx
  exact ((P i).normal_tensor C (hpos i) hx v w).symm

/-- All Cartesian spatial jets are bounded at arbitrary convergent observation points.
Only a zeroth-order intrinsic strip estimate on the stationary solutions is required. -/
theorem normalMovingTensor_spatial_jets (C : NormalEndChart g f) (hs : PositiveSolitonChart g f)
    (hc : C.ScaledCurvatureEstimates) (hrd : C.UniformRoundLimit) (ha : C.BoundedAngularMetricJets)
    (hscalar : Tendsto (fun x => ‖x‖ * metricScalarAt g (C.chart x))
      (comap (norm : Cart → ℝ) atTop) (𝓝 (3 / 2 : ℝ)))
    {ι : Type*} {L : Filter ι} {R t m : ι → ℝ} {y : ι → Cart} {A : ι → Two} {T : ℝ} {Y : Cart}
    (hR : Tendsto R L atTop) (ht : Tendsto t L (𝓝 T)) (hy : Tendsto y L (𝓝 Y))
    (hT : T ∈ Ioo (0 : ℝ) 1) (hY : Y ≠ 0)
    (hA : ∀ i, SteadyStabilityEquation g (-f) (A i)) (hstrip : NormalizedStripBounds L g f R m A)
    (n : ℕ) (v w : Cart) : MovingJetBound L y n
      (fun i x => normalMovingTensor C (R i) (m i) (t i) (A i) x v w) := by
  let S := {i | 0 < R i ∧ y i ≠ 0 ∧ C.start < movingHeight (R i) (t i) (Real.log ‖y i‖)}
  have hS : S ∈ L := (eventually_moving_levels C hR ht hy hT.2 hY (a := 0) (b := 2-T)
    (sub_pos.mpr hT.2) (by linarith)).mono fun i hi => ⟨hi.1,hi.2.1,hi.2.2.1⟩
  apply MovingJetBound.of_subtype hS
  exact normalTensorJets_on_source C hs hc hrd ha hscalar (hR.comp tendsto_comap)
    (ht.comp tendsto_comap) (hy.comp tendsto_comap) hT hY (fun i : S => i.property.1)
    (fun i : S => i.property.2) (fun i => hA i) (hstrip.comp tendsto_comap) n v w

end BryantLaw

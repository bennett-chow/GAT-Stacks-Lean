/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupLimitAtlas
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupPhysicalEmbeddings

import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupUniformCurvature
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupBilateralObservation

/-! # Parabolic and measured approximation using the same original closed-flow labels -/
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bamler
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Soliton
open Bamler.MetricFlow Bamler.SmoothFlow
open scoped Topology Manifold ContDiff NNReal ENNReal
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


attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact


open Bamler.MetricFlowPair DifferentialGeometry.CheegerGromovCompactness
open Metric DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩

/-- The measured first-scale approximation, its marked curvature atlas and a
physical observation about its terminal poles occur on a single original sequence. -/
def HasObservedParabolicSlab
    (t : ℕ → Ico 0 S.endTime) (p : ∀ n, S.flow.Slice (t n)) (l : ℕ → ℝ≥0)
    [∀ n, NeZero (l n)] (b : P.times) (q : P.flow.Slice b) (a : ℝ)
    (O : Ico 0 S.endTime → S.Space → ℝ≥0 → Prop) : Prop :=
  ∃ B : FirstBlowupSlab S t p l a b,
    let hW : Ioc a (b : ℝ) ⊆ P.times := fun _ h => hdom (h.2.trans_lt (P.subset b.2))
    let ν := P.closedPointedPastMeasure b q hW B.greatest
    let Q := ofConjugateHeatFlowSupport ν
    Tendsto (fun n => fDistance (B.pair n) Q ∅) atTop (𝓝 0) ∧
    (∀ᶠ n in atTop, O (B.terminal n) (B.physicalPole n) (l (B.index n))) ∧
    ∃ y : Q.flow.Slice ⟨b,B.greatest.1⟩, Nonempty (B.RadiusAtlas ν y)

include H hB he in
theorem hasObservedParabolicSlab_true
    (t : ℕ → Ico 0 S.endTime) (p : ∀ n, S.flow.Slice (t n)) (l : ℕ → ℝ≥0)
    [∀ n, NeZero (l n)] (hc : FConvergesOnCompactIntervals
      (fun n => S.flow.rescaledPointedPair (t n) (p n) (l n)) P)
    (b : P.times) (q : P.flow.Slice b) {a : ℝ} (ha : a < b) :
    HasObservedParabolicSlab hdom t p l b q a (fun _ _ _ => True) := by
  obtain ⟨B,hF,_,hD⟩ := H.exists_firstBlowup_radius_atlas_with_distances
    hB hdom e he t p l hc b q ha
  exact ⟨B,hF,.of_forall fun _ => trivial,hD⟩

set_option maxHeartbeats 850000 in
-- The same three nested subsequences index the kernel, tensors, and ambient comparisons.
include H hB he in
/-- On the same sequence that approximates the terminal row and the marked spatial
metric, all finite collections of curvature-derivative norms track the steady
worldlines throughout buffered time intervals. This holds both for the whole
closed reference ball and for the preimages of an arbitrary steady compact set. -/
theorem exists_firstBlowup_observed_parabolic_approximation
    (t : ℕ → Ico 0 S.endTime) (p : ∀ n, S.flow.Slice (t n)) (l : ℕ → ℝ≥0)
    [∀ n, NeZero (l n)]
    (b : P.times) (q : P.flow.Slice b) {a lo hi : ℝ}
    (O : Ico 0 S.endTime → S.Space → ℝ≥0 → Prop)
    (hsupply : HasObservedParabolicSlab hdom t p l b q a O)
    (hlo : a + 1 ≤ lo) (hw : lo < hi) (hhi : hi ≤ b) (x₀ : M) :
    ∃ B : FirstBlowupSlab S t p l a b,
      let hW : Ioc a (b : ℝ) ⊆ P.times := fun _ h => hdom (h.2.trans_lt (P.subset b.2))
      ∃ κ : ℕ → ℕ, StrictMono κ ∧
        (∀ᶠ n in atTop, O (B.terminal (κ n)) (B.physicalPole (κ n)) (l (B.index (κ n)))) ∧
        ∃ (s : Ioc a (b : ℝ)) (hs : (s : ℝ) ∈ Ioo lo hi),
        ∃ (x : ℕ → S.Space) (Φ : ℕ → PartialDiffeomorph I₄ I₄ S.Space M ∞),
          (∀ n, Φ n (x n) = x₀) ∧
          Tendsto (fun n => fDistance (B.pair (κ n))
            (P.closedPointedPast b q hW B.greatest) ∅) atTop (𝓝 0) ∧
          (∀ r > (0 : ℝ), ∀ θ : ℝ≥0∞,
            θ < ((P.closedPointedPast b q hW B.greatest).conjugate.probability s : Measure _)
              (ball (strictPastSliceEquiv hdom e b.2 q hW B.greatest s (hs.2.trans_le hhi) x₀) r) →
            ∀ᶠ n in atTop, θ < ((B.measure B.rescaled (κ n)).probability s).toMeasure
              (riemannianClosedBallOf (M := S.Space) (B.metric (κ n) s) (x n) (2 * r + 1))) ∧
          (∀ θ : ℝ≥0∞, θ < 1 → ∃ T > 0, ∀ᶠ n in atTop, θ <
            ((B.measure B.rescaled (κ n)).probability s).toMeasure
              (riemannianClosedBallOf (M := S.Space) (B.metric (κ n) s) (x n) T)) ∧
          (∀ c : ℝ, ∀ hc : 0 < c, ∀ R ≥ 0, ∀ order : ℕ, ∀ ε ∈ Ioo (0 : ℝ) 1,
            ∀ᶠ n in atTop,
              let gk := scaleMetric c hc (B.metric (κ n) s)
              let A := riemannianClosedBallOf gk (x n) R
              A ⊆ (Φ n).source ∧ Nonempty (MapMetricApproximationOn A ε order
                (Φ n) gk (scaleMetric c hc g))) ∧
          letI := H.connected
          let Ψ := canonicalFlowDiffeomorph g (-f) 0 H.complete H.steady
          ∀ R ≥ (0 : ℝ), ∀ A : Set M, IsCompact A → ∀ c d : ℝ, a+1 < c → d < b →
            ∀ k : ℕ, ∀ δ > (0 : ℝ), ∀ᶠ n in atTop,
            let good := fun z (y : M) => ∀ v ∈ Icc c d, ∀ j ≤ k,
              |curvDerivNorm j (B.metric (κ n) v) z -
                curvDerivNorm j g (Ψ v ((Ψ s).symm y))| < δ
            (∀ z ∈ riemannianClosedBallOf (B.metric (κ n) s) (x n) R,
              z ∈ (Φ n).source ∧ good z (Φ n z)) ∧
              (∀ y ∈ A, y ∈ (Φ n).target ∧ good ((Φ n).symm y) y) := by
  obtain ⟨B,hF,ho,y,⟨D⟩⟩ := hsupply
  refine ⟨B,?_⟩
  intro hW
  obtain ⟨ns,hns,s,hs,ht,htw,hball⟩ :=
    H.exists_retained_firstBlowup_setting_control_and_mass hB hdom e he b.2 q hW
      B.greatest D hlo hw hhi
  have hsb : (s : ℝ) < b := hs.2.trans_le hhi
  let E := strictPastSliceEquiv hdom e b.2 q hW B.greatest s hsb
  obtain ⟨m,hm,hfixed,hmass₀,hR⟩ := hball (E x₀)
  let ρ := D.1 ∘ ns
  obtain ⟨L,τ,hτ,huniform⟩ := H.firstBlowup_exists_uniform_curvature_marking hB hdom e he
    b.2 q hW B.greatest D hns s hsb (hlo.trans_lt hs.1) ht htw x₀ m hm hR
  let κ := ρ ∘ L.limit.subseq ∘ τ
  have hκ : StrictMono κ := (D.2.1.comp hns).comp (L.limit.strictMono.comp hτ)
  have hclosed (r : ℝ) (hr : 0 ≤ r) (θ : ℝ≥0∞)
      (hh : ∀ᶠ n in atTop, θ < ((ofConjugateHeatFlowSupport
        (B.measure B.rescaled (D.1 (ns n)))).conjugate.probability s).toMeasure (ball (m n) r)) :
      ∀ᶠ n in atTop, θ < ((B.measure B.rescaled (κ n)).probability s).toMeasure
        (riemannianClosedBallOf (M := S.Space) (B.metric (κ n) s)
          (m (L.limit.subseq (τ n))).val r) := by
    filter_upwards [(L.limit.strictMono.comp hτ).tendsto_atTop.eventually hh] with n hn
    let μ := B.measure B.rescaled (κ n)
    let m' := m (L.limit.subseq (τ n))
    let A := riemannianClosedBallOf (B.metric (κ n) s) m'.val r
    have hA : MeasurableSet A :=
      (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf
        (B.metric (κ n) s) m'.val r).measurableSet
    change θ < (μ.probability s).toMeasure A
    rw [← ofConjugateHeatFlowSupport_map_probability μ s]
    erw [Measure.map_apply measurable_subtype_coe hA]
    apply hn.trans_le
    apply measure_mono
    intro z hz
    apply (B.stageSlicePoint_mem_closedBall hsb m' hr z.val).mp
    have heq : B.stageSlicePoint (κ n) s hsb z.val = z := Subtype.ext rfl
    exact (congrArg (fun y => y ∈ closedBall m' r) heq).mpr (ball_subset_closedBall hz)
  refine ⟨κ,hκ,hκ.tendsto_atTop.eventually ho,s,hs,fun n => (m (L.limit.subseq (τ n))).val,
    (fun n => L.closedToSteady (τ n)),
    (fun n => L.closedToSteady_marked (τ n)),hF.comp hκ.tendsto_atTop,?_,?_,fun c h R hr p ε hε =>
      hτ.tendsto_atTop.eventually
        (L.eventually_scaled_closedBall_inverse_approximation c h R hr p hε.1 hε.2),?_⟩
  · intro r hr θ hθ
    exact hclosed (2*r+1) (by linarith) θ (hfixed r hr θ hθ)
  · intro θ hθ
    obtain ⟨T,hT,hmass⟩ := hmass₀ θ hθ
    exact ⟨T,hT,hclosed T hT.le θ hmass⟩
  · let := H.connected
    intro Ψ R hR A hA c d hc hd k δ hδ
    refine L.eventually_steady_and_closed_observation τ hτ (fun n z y =>
      ∀ v ∈ Icc c d, ∀ j ≤ k, |curvDerivNorm j (B.metric (κ n) v) z -
        curvDerivNorm j g (Ψ v ((Ψ s).symm y))| < δ) ?_ hR A hA
    intro K hK
    have hg := (eventually_all_finset (Finset.Iic k)).mpr
      (fun j _ => huniform K hK c d hc hd j δ hδ)
    exact hg.mono fun n h x hx v hv j hj => h j (Finset.mem_Iic.mpr hj) x hx v hv

include H hB he in
/-- Original parabolic approximation without an extra observation. -/
theorem exists_firstBlowup_anchored_parabolic_approximation
    (t : ℕ → Ico 0 S.endTime) (p : ∀ n, S.flow.Slice (t n)) (l : ℕ → ℝ≥0)
    [∀ n, NeZero (l n)] (hc : FConvergesOnCompactIntervals
      (fun n => S.flow.rescaledPointedPair (t n) (p n) (l n)) P)
    (b : P.times) (q : P.flow.Slice b) {a lo hi : ℝ}
    (hlo : a + 1 ≤ lo) (hw : lo < hi) (hhi : hi ≤ b) (x₀ : M) :
    ∃ B : FirstBlowupSlab S t p l a b,
      let hW : Ioc a (b : ℝ) ⊆ P.times := fun _ h => hdom (h.2.trans_lt (P.subset b.2))
      ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ (s : Ioc a (b : ℝ)) (hs : (s : ℝ) ∈ Ioo lo hi),
        ∃ (x : ℕ → S.Space) (Φ : ℕ → PartialDiffeomorph I₄ I₄ S.Space M ∞),
          (∀ n, Φ n (x n) = x₀) ∧
          Tendsto (fun n => fDistance (B.pair (κ n))
            (P.closedPointedPast b q hW B.greatest) ∅) atTop (𝓝 0) ∧
          (∀ r > (0 : ℝ), ∀ θ : ℝ≥0∞,
            θ < ((P.closedPointedPast b q hW B.greatest).conjugate.probability s : Measure _)
              (ball (strictPastSliceEquiv hdom e b.2 q hW B.greatest s (hs.2.trans_le hhi) x₀) r) →
            ∀ᶠ n in atTop, θ < ((B.measure B.rescaled (κ n)).probability s).toMeasure
              (riemannianClosedBallOf (M := S.Space) (B.metric (κ n) s) (x n) (2 * r + 1))) ∧
          (∀ θ : ℝ≥0∞, θ < 1 → ∃ T > 0, ∀ᶠ n in atTop, θ <
            ((B.measure B.rescaled (κ n)).probability s).toMeasure
              (riemannianClosedBallOf (M := S.Space) (B.metric (κ n) s) (x n) T)) ∧
          (∀ c : ℝ, ∀ hc : 0 < c, ∀ R ≥ 0, ∀ order : ℕ, ∀ ε ∈ Ioo (0 : ℝ) 1,
            ∀ᶠ n in atTop,
              let gk := scaleMetric c hc (B.metric (κ n) s)
              let A := riemannianClosedBallOf gk (x n) R
              A ⊆ (Φ n).source ∧ Nonempty (MapMetricApproximationOn A ε order
                (Φ n) gk (scaleMetric c hc g))) ∧
          letI := H.connected
          let Ψ := canonicalFlowDiffeomorph g (-f) 0 H.complete H.steady
          ∀ R ≥ (0 : ℝ), ∀ A : Set M, IsCompact A → ∀ c d : ℝ, a+1 < c → d < b →
            ∀ k : ℕ, ∀ δ > (0 : ℝ), ∀ᶠ n in atTop,
            let good := fun z (y : M) => ∀ v ∈ Icc c d, ∀ j ≤ k,
              |curvDerivNorm j (B.metric (κ n) v) z -
                curvDerivNorm j g (Ψ v ((Ψ s).symm y))| < δ
            (∀ z ∈ riemannianClosedBallOf (B.metric (κ n) s) (x n) R,
              z ∈ (Φ n).source ∧ good z (Φ n z)) ∧
              (∀ y ∈ A, y ∈ (Φ n).target ∧ good ((Φ n).symm y) y) := by
  have h₀ := H.hasObservedParabolicSlab_true hB hdom e he t p l hc b q
    (show a < (b : ℝ) by linarith)
  obtain ⟨B,κ,hκ,_,h⟩ := H.exists_firstBlowup_observed_parabolic_approximation hB hdom e he
    t p l b q _ h₀ hlo hw hhi x₀
  exact ⟨B,κ,hκ,h⟩

end BryantBlueprint.SmoothCylindricalModel

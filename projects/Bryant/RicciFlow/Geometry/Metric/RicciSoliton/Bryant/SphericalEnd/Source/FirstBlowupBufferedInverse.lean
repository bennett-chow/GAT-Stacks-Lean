/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupSpatialComparison
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.LocalDiffeomorphPartial
import RicciFlow.Bamler.MetricFlow.ConvergenceChartLocalIdentificationGeneric

/-! # Buffered inverses between the physical closed and steady metrics -/
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bamler
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Soliton
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence Bamler.SmoothFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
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
/-- The inverse comparison is a genuine partial diffeomorphism from the original
closed source to the steady manifold. Its source and target both contain the
specified buffered physical balls, and it identifies the actual comparison images. -/
theorem firstBlowup_buffered_inverse
    {t : ℕ → Ico 0 S.endTime} {p : ∀ n, S.flow.Slice (t n)} {l : ℕ → ℝ≥0}
    [∀ n, NeZero (l n)] {B : FirstBlowupSlab S t p l a b}
    {ρ : ℕ → ℕ} {U J : Set ℝ}
    {C : Correspondence (fun o => (B.nativePairs B.rescaled ν ρ o).flow) U}
    (K : ConvergenceChart (B.nativePairs B.rescaled ν ρ) C J)
    (s : K.lim.times) (hs : (s : ℝ) < b) (y : K.lim.Carrier) {R : ℝ} (hR : 0 < R)
    (hL : IsCompact (riemannianClosedBallOf (K.lim.metric s) y R)) :
    let t₀ : Iio (0 : ℝ) := ⟨s,P.subset (hW (K.lim.times_subset s.2))⟩
    let π : K.lim.Carrier → M := fun x => (e t₀).symm (K.lim.slice s x).val
    ∀ᶠ n in atTop, ∃ hn : (s : ℝ) ∈ (K.chart n).times,
      let σ : K.lim.Carrier → S.Space :=
        fun x => ((K.chart n).slice ⟨s,hn⟩ (K.toCarrier n x)).val
      ∃ Ψ : PartialDiffeomorph I₄ I₄ S.Space M ∞,
        Ψ.source = range σ ∧ Ψ.target = range π ∧ (∀ x, Ψ (σ x) = π x) ∧
          riemannianClosedBallOf (B.metric (ρ n) s) (σ y) (R/3) ⊆ Ψ.source ∧
          riemannianClosedBallOf g (π y) (R/3) ⊆ Ψ.target ∧
          riemannianClosedBallOf (B.metric (ρ n) s) (σ y) (R/3) ⊆
            σ '' riemannianClosedBallOf (K.lim.metric s) y R := by
  classical
  intro t₀ π
  let : Nonempty K.lim.Carrier := ⟨y⟩
  obtain ⟨hπ,hπD,hπg,hevent⟩ := H.firstBlowup_spatial_comparison hB hdom e he hb q hW hT K s hs y
  let P₀ := partialDiffeomorphOfInjectiveLocalDiffeomorph π hπD hπ
  have hπs : P₀.source = univ := rfl
  have hπt : P₀.target = range π := by simp [P₀]
  let L := riemannianClosedBallOf (K.lim.metric s) y R
  have hπimage : riemannianClosedBallOf g (π y) (R/3) ⊆ π '' L := by
    apply DifferentialGeometry.PartialDiffeomorph.closedBall_subset_image_closedBall_of_metric_lower
      (K.lim.metric s) g P₀ y hR zero_lt_one (by linarith : R/3 < R/1) hL
      (fun _ _ => mem_univ _)
    intro x _ v
    change _ ≤ 1^2 * g.inner (π x) (mfderiv _ _ π x v) (mfderiv _ _ π x v)
    rw [← localPullMetric_inner g π hπD, hπg]
    simp
  filter_upwards [hevent L hL 0 (1/2) (by norm_num)] with n hn
  obtain ⟨ht,hσ,hσD,hσg⟩ := hn
  let σ : K.lim.Carrier → S.Space := fun x => ((K.chart n).slice ⟨s,ht⟩ (K.toCarrier n x)).val
  let S₀ := partialDiffeomorphOfInjectiveLocalDiffeomorph σ hσD hσ
  let Ψ := S₀.symm.trans P₀
  have hσs : S₀.source = univ := rfl
  have hσt : S₀.target = range σ := by simp [S₀]
  have hsrc : Ψ.source = range σ := by
    ext z
    change (z ∈ S₀.target ∧ S₀.symm z ∈ P₀.source) ↔ _
    simp only [hπs,mem_univ,and_true,hσt]
  have htgt : Ψ.target = range π := by
    ext z
    change (z ∈ P₀.target ∧ P₀.symm z ∈ S₀.source) ↔ _
    simp only [hσs,mem_univ,and_true,hπt]
  have hσimage : riemannianClosedBallOf (B.metric (ρ n) s) (σ y) (R/3) ⊆ σ '' L := by
    apply DifferentialGeometry.PartialDiffeomorph.closedBall_subset_image_closedBall_of_metric_lower
      (K.lim.metric s) (B.metric (ρ n) s) S₀ y hR (show (0:ℝ)<2 by norm_num)
      (by linarith : R/3 < R/2) hL (fun _ _ => mem_univ _)
    intro x hx v
    rw [hπg] at hσg
    have he := (inner_comparison_of_metricDerivNormSupOn_lt hL
      (by norm_num : (1:ℝ)<4) (hσg.trans (by norm_num)) hx v).1
    change (K.lim.metric s).inner x v v ≤ (2 : ℝ)^2 *
      (B.metric (ρ n) s).inner (σ x) (mfderiv _ _ σ x v) (mfderiv _ _ σ x v)
    rw [show (2 : ℝ)^2 = 4 by norm_num, ← localPullMetric_inner (B.metric (ρ n) s) σ hσD]
    exact he
  refine ⟨ht,Ψ,hsrc,htgt,?_,?_,
    htgt.symm.subset.trans' (hπimage.trans (image_subset_range ..)),hσimage⟩
  · intro x
    change P₀ (S₀.symm (S₀ x)) = π x
    exact congrArg P₀ (S₀.left_inv (show x ∈ S₀.source from mem_univ x))
  · rw [hsrc]
    exact hσimage.trans (image_subset_range ..)

end BryantBlueprint.SmoothCylindricalModel

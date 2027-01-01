/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointmaximal
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointdualgap
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingFullgap
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingHeatmove
import RicciFlow.Geometry.Flow.RicciFlow.NativeScalarPaths
import RicciFlow.Geometry.Flow.RicciFlow.NativeProperLipschitz
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointmetric
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingRestore
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointlimit
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscResolutionCover
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointgaporder
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscCompactTwist
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClockJets
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointtransport
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcompatible
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcurveforms
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointfull
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointreach
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscSourceInverse

/-! # Uniform terminal heat trace on the full source -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

open CategoryTheory AlgebraicGeometry

open DifferentialGeometry.Integral.Measure
attribute [local instance] ComplexManifold.realIsManifold

open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Riemannian UniformSpace

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped BoundedContinuousFunction

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian

open DifferentialGeometry.Geometry.VectorField

open FCapacityCanonicalApproximation

open HomogeneousLocalization

open FCapacityReferenceVolumeRicciProof

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.ConvexLogCutoff

open GromovHausdorff
open scoped ENNReal

/-- The same physical density gives the trace at every regular source
point and convergence uniform in that point for each fixed test. -/
def nativeDiscPointUniformTrace {V : Type*} [TopologicalSpace V] [MeasurableSpace V]
    {N : Type*} [TopologicalSpace N] (μ : Measure V) (p : V → N)
    (T : ℝ) (P : ℝ → (V →ᵇ ℝ) → V →ᵇ ℝ) (k : N → Lp ℝ 2 μ) : Prop :=
  nativeDiscRowTrace μ p id T P k ∧
    ∀ f : V →ᵇ ℝ, TendstoUniformly (fun t y => P t f y)
      (fun y => ∫ x, f x ∂nativeRowMeasure μ (k (p y))) (𝓝[<] T)

/-- Use marked distortion to move a finite set of terminal tests back
to the proper metrics. Only the original dense family needs a trace. -/
def nativeDiscMarkingPointuniformtraceContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℝ, F) ∞ V]
    [T2Space V] [ConnectedSpace V] [MeasurableSpace V]
    {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    {W N : Type*} [TopologicalSpace N]
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) V) (T : ℝ) (p : V → N)
    (e : X ≃ₜ N) (G : ℝ → N → N → ℝ) (q : W → N) (j : W → V),
    nativeDiscPointJoint g T p e G → DenseRange q → (∀ x, p (j x) = q x) →
    ∀ (μ : Measure V) (P : ℝ → (V →ᵇ ℝ) → V →ᵇ ℝ) (k : N → Lp ℝ 2 μ),
      nativeDiscRowTrace μ q j T P k →
      (∀ f : V →ᵇ ℝ, ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ t in 𝓝[<] T, ∀ x y,
        |P t f y - P t f x| ≤ L * (riemannianEDistOf (g t) x y).toReal) →
      nativeDiscPointUniformTrace μ p T P k

/-- Marked distortion transfers a fixed finite net to every sufficiently
late time. The centers are fixed before using pointwise convergence. -/
theorem native_disc_marking_pointuniformtrace :
    nativeDiscMarkingPointuniformtraceContract := by
  intro F _ _ _ V _ _ _ _ _ _ X _ _ _ W N _ g T p e G q j hjoint hq hpq μ P k hk hP
  let r := e.symm ∘ q
  have hr : DenseRange r := e.symm.surjective.denseRange.comp hq e.symm.continuous
  have hall (f : V →ᵇ ℝ) : TendstoUniformly (fun t y => P t f y)
      (fun y => ∫ x, f x ∂nativeRowMeasure μ (k (p y))) (𝓝[<] T) := by
    let H := fun z => ∫ x, f x ∂nativeRowMeasure μ (k z)
    obtain ⟨hH, hW⟩ := hk.2 f
    obtain ⟨L, hL, hsp⟩ := hP f
    refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    have h4 : 0 < ε / 4 := by positivity
    let δ := ε / (4 * (L + 1))
    have hd : 0 < δ := by unfold δ; positivity
    have hb : 4 * (L + 1) * δ = ε := mul_div_cancel₀ _ (by positivity)
    have hu : UniformContinuous (H ∘ e) :=
      CompactSpace.uniformContinuous_of_continuous (hH.comp e.continuous)
    obtain ⟨η, hη, hmod⟩ := Metric.uniformContinuous_iff.mp hu _ h4
    obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover
      (fun w => Metric.ball (r w) (min δ η)) (fun _ => Metric.isOpen_ball)
      (fun x _ => by
        obtain ⟨w, hw⟩ := hr.exists_dist_lt x (lt_min hd hη)
        exact mem_iUnion.mpr ⟨w, Metric.mem_ball.mpr hw⟩)
    have hfin : ∀ᶠ t in 𝓝[<] T, ∀ w ∈ S, dist (P t f (j w)) (H (q w)) < ε / 4 :=
      (eventually_all_finset S).mpr fun w _ => Metric.tendsto_nhds.mp (hW w) _ h4
    filter_upwards [hsp, hjoint.2 δ hd, hfin] with t ht hdist hcent
    let : LocallyCompactSpace V := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
    let : PseudoMetricSpace V := (g t).toPseudoMetricSpace
    let Z := Completion V
    obtain ⟨_, m, _, hm, _, _, _, hlt, hle, _⟩ := hdist
    intro y
    obtain ⟨w, hw, hy⟩ := mem_iUnion₂.mp (hS (mem_univ (e.symm (p y))))
    have hsmall : dist (e.symm (p y)) (e.symm (q w)) < min δ η := Metric.mem_ball.mp hy
    have h₁ := hmod (lt_of_lt_of_le hsmall (min_le_right _ _))
    simp only [Function.comp_apply, e.apply_symm_apply] at h₁
    have h₂ := hcent w hw
    have h₃ := (hle (y : Z) (j w : Z)).trans_lt hlt
    change |dist (y : Z) (j w : Z) - dist (e.symm (m y)) (e.symm (m (j w)))| < δ at h₃
    rw [Completion.dist_eq, hm, hm, hpq] at h₃
    have hnear : dist y (j w) ≤ 2 * δ := by
      linarith only [(abs_lt.mp h₃).2, lt_min_iff.mp hsmall |>.1]
    have h₄ := ht (j w) y
    rw [← (g t).toPseudoMetricSpace_edist, ← dist_edist, dist_comm] at h₄
    have h₅ := h₄.trans (mul_le_mul_of_nonneg_left hnear hL)
    change dist (H (p y)) (P t f y) < ε
    rw [Real.dist_eq] at h₁ h₂ ⊢
    exact abs_lt.mpr ⟨by linarith only [(abs_lt.mp h₁).1, (abs_lt.mp h₂).2,
      (abs_le.mp h₅).2, hb, hd], by linarith only [(abs_lt.mp h₁).2, (abs_lt.mp h₂).1,
      (abs_le.mp h₅).1, hb, hd]⟩
  exact ⟨⟨hk.1, fun f => ⟨(hk.2 f).1, fun y => (hall f).tendsto_at y⟩⟩, hall⟩

end DifferentialGeometry.PDE.RicciFlow
end

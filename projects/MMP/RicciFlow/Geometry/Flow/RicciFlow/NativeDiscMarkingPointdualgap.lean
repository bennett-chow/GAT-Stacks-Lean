/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointpropermove
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-! # Optimal tests on the completed physical slices -/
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

/-- The supremum in the original completed-slice gap is a maximum.
The pole dependence is joint, and zero gap detects equality of the
pushed probabilities without a density assumption on the boundary. -/
def nativeDiscPointDualGap {V : Type*} [PseudoMetricSpace V] [MeasurableSpace V]
    {N : Type*} [TopologicalSpace N] (μ : Measure V) (k : N → Lp ℝ 2 μ) : Prop :=
  let C := Completion V
  letI : MeasurableSpace C := borel C
  letI : BorelSpace C := ⟨rfl⟩
  let ρ := fun y => (nativeRowMeasure μ (k y)).map (fun x : V => (x : C))
  let G := fun y z => nativeDiscCompletedGap (nativeRowMeasure μ (k y)) (nativeRowMeasure μ (k z))
  (∀ f : C → ℝ, LipschitzWith 1 f → ∀ y, Integrable f (ρ y)) ∧
    Continuous (fun p : N × N => G p.1 p.2) ∧
    ∀ y z, IsGreatest {r : ℝ | ∃ f : C → ℝ, LipschitzWith 1 f ∧
        |(∫ x, f x ∂ρ y) - ∫ x, f x ∂ρ z| = r} (G y z) ∧
      (G y z = 0 ↔ ρ y = ρ z) ∧ G y z = G z y ∧
      ∀ w, G y z ≤ G y w + G w z

/-- Apply compactness only at the selected source clock, preserving
the original probability family and all its poles. -/
def nativeDiscMarkingPointdualgapContract : Prop :=
  ∀ {V : Type*} [PseudoMetricSpace V] [MeasurableSpace V]
    [Nonempty V] [CompactSpace (Completion V)] {N W : Type*} [TopologicalSpace N]
    (μ : Measure V) (q : W → N) (j : W → V)
    (T : ℝ) (P : ℝ → (V →ᵇ ℝ) → V →ᵇ ℝ) (k : N → Lp ℝ 2 μ),
    nativeDiscPointProbability μ q j T P k → nativeDiscPointDualGap μ k

open private probability_ext_unit from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointprobability

section
variable {C : Type*} [MetricSpace C] [CompactSpace C]

private lemma anchored_compact (p : C) :
    IsCompact {f : C →ᵇ ℝ | LipschitzWith 1 f ∧ f p = 0} := by
  refine BoundedContinuousFunction.arzela_ascoli₂
    (Metric.closedBall 0 (Metric.diam (univ : Set C))) (isCompact_closedBall _ _) _ ?_ ?_ ?_
  · have hl : IsClosed {f : C →ᵇ ℝ | LipschitzWith 1 f} :=
      by
        have h : Continuous (fun f : C →ᵇ ℝ => (f : C → ℝ)) :=
          BoundedContinuousFunction.continuous_coe
        exact (isClosed_setOfPred_lipschitzWith (α := C) (β := ℝ) 1).preimage h
    exact hl.inter (isClosed_eq
      (BoundedContinuousFunction.lipschitz_eval_const p).continuous continuous_const)
  · rintro f x ⟨hl, hp⟩
    rw [Metric.mem_closedBall, ← hp]
    exact (show dist (f x) (f p) ≤ dist x p by simpa using hl.dist_le_mul x p).trans
      (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ x) (mem_univ p))
  · refine Metric.equicontinuous_of_continuity_modulus (fun t : ℝ => t) tendsto_id _ ?_
    rintro x y ⟨f, hf, _⟩
    simpa using hf.dist_le_mul x y

variable [MeasurableSpace C] [BorelSpace C]

omit [CompactSpace C] in
private lemma joint_expectation {N : Type*} [TopologicalSpace N]
    (ρ : N → Measure C) (h : ∀ y, IsProbabilityMeasure (ρ y))
    (hc : ∀ f : C →ᵇ ℝ, Continuous fun y => ∫ x, f x ∂ρ y) :
    Continuous fun p : N × (C →ᵇ ℝ) => ∫ x, p.2 x ∂ρ p.1 := by
  apply continuous_prod_of_continuous_lipschitzWith' _ 1
  · intro y
    have := h y
    refine LipschitzWith.mk_one fun f g => ?_
    change dist (∫ x, f x ∂ρ y) (∫ x, g x ∂ρ y) ≤ dist f g
    rw [dist_eq_norm, ← integral_sub (f.integrable (ρ y)) (g.integrable (ρ y))]
    have he : ∀ᵐ x ∂ρ y, ‖f x - g x‖ ≤ dist f g :=
      Eventually.of_forall fun x => by
        rw [← dist_eq_norm]
        exact BoundedContinuousFunction.dist_coe_le_dist x
    simpa using norm_integral_le_of_norm_le_const he
  · exact hc

private lemma anchored_image (p : C) (μ ν : Measure C)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    {r : ℝ | ∃ f : C → ℝ, LipschitzWith 1 f ∧
        |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| = r} =
      (fun f : C →ᵇ ℝ => |(∫ x, f x ∂μ) - ∫ x, f x ∂ν|) ''
        {f : C →ᵇ ℝ | LipschitzWith 1 f ∧ f p = 0} := by
  apply Set.Subset.antisymm
  · rintro _ ⟨f, hf, rfl⟩
    let g := BoundedContinuousFunction.mkOfCompact (⟨fun x => f x - f p,
      hf.continuous.sub continuous_const⟩ : C(C, ℝ))
    refine ⟨g, ⟨LipschitzWith.mk_one ?_, sub_self _⟩, ?_⟩
    · intro x y
      change dist (f x - f p) (f y - f p) ≤ dist x y
      simpa [dist_sub_right] using hf.dist_le_mul x y
    · let F := BoundedContinuousFunction.mkOfCompact (⟨f, hf.continuous⟩ : C(C, ℝ))
      change |(∫ x, F x - f p ∂μ) - ∫ x, F x - f p ∂ν| =
        |(∫ x, F x ∂μ) - ∫ x, F x ∂ν|
      rw [integral_sub (F.integrable μ) (integrable_const _),
        integral_sub (F.integrable ν) (integrable_const _)]
      simp
  · rintro _ ⟨f, hf, rfl⟩
    exact ⟨f, hf.1, rfl⟩

private lemma dual_maximum {N : Type*} [TopologicalSpace N] (p : C)
    (ρ : N → Measure C) (h : ∀ y, IsProbabilityMeasure (ρ y))
    (hcont : ∀ f : C →ᵇ ℝ, Continuous fun y => ∫ x, f x ∂ρ y) :
    let S := fun y z => {r : ℝ | ∃ f : C → ℝ, LipschitzWith 1 f ∧
      |(∫ x, f x ∂ρ y) - ∫ x, f x ∂ρ z| = r}
    Continuous (fun a : N × N => sSup (S a.1 a.2)) ∧
      ∀ y z, IsGreatest (S y z) (sSup (S y z)) := by
  intro S
  let K := {f : C →ᵇ ℝ | LipschitzWith 1 f ∧ f p = 0}
  have hc : IsCompact K := anchored_compact p
  have hn : K.Nonempty :=
    ⟨0, LipschitzWith.mk_one fun x y => by simp, rfl⟩
  let F := fun (a : N × N) (f : C →ᵇ ℝ) =>
    |(∫ x, f x ∂ρ a.1) - ∫ x, f x ∂ρ a.2|
  have hj := joint_expectation ρ h hcont
  have hF : Continuous ↿F := by
    exact ((hj.comp (continuous_fst.fst.prodMk continuous_snd)).sub
      (hj.comp (continuous_fst.snd.prodMk continuous_snd))).abs
  have he (y z) : S y z = F (y, z) '' K := anchored_image p (ρ y) (ρ z)
  refine ⟨?_, fun y z => ?_⟩
  · simp_rw [he]
    exact hc.continuous_sSup (f := F) hF
  · rw [he]
    have hfk : Continuous (F (y, z)) := hF.comp (.prodMk_right (y, z))
    exact (hc.image hfk).isGreatest_sSup (hn.image _)
end

/-- Normalize each test at one common point. The identical probability
masses cancel the normalization. Maximize the original difference over
the resulting compact family, jointly in the two poles. -/
theorem native_disc_marking_pointdualgap : nativeDiscMarkingPointdualgapContract := by
  intro V _ _ hV _ N W _ μ q j T P k hp
  unfold nativeDiscPointDualGap
  intro C
  let : MeasurableSpace C := borel C
  have : BorelSpace C := ⟨rfl⟩
  intro ρ G
  obtain ⟨hρ, hR⟩ := hp.1
  have h : ∀ y, IsProbabilityMeasure (ρ y) := hρ
  have hcont : ∀ f : C →ᵇ ℝ, Continuous fun y => ∫ x, f x ∂ρ y :=
    ProbabilityMeasure.continuous_iff_forall_continuous_integral.mp hR
  let p : C := ↑(Classical.choice hV)
  let S := fun y z => {r : ℝ | ∃ f : C → ℝ, LipschitzWith 1 f ∧
    |(∫ x, f x ∂ρ y) - ∫ x, f x ∂ρ z| = r}
  have hmax := dual_maximum p ρ h hcont
  have hg (y z) : IsGreatest (S y z) (G y z) := hmax.2 y z
  refine ⟨?_, hmax.1, fun y z => ⟨hg y z, ?_, ?_, ?_⟩⟩
  · intro f hf y
    exact (BoundedContinuousFunction.mkOfCompact (⟨f, hf.continuous⟩ : C(C, ℝ))).integrable (ρ y)
  · constructor
    · intro heq
      apply probability_ext_unit
      intro f hf
      have hle := (hg y z).2 (show |(∫ x, f x ∂ρ y) - ∫ x, f x ∂ρ z| ∈ S y z from
        ⟨f, hf, rfl⟩)
      rw [heq] at hle
      exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)
    · intro heq
      obtain ⟨f, _, hmax⟩ := (hg y z).1
      rw [heq, sub_self, abs_zero] at hmax
      exact hmax.symm
  · have hsym (u v) : G u v ≤ G v u := by
      obtain ⟨f, hf, hmax⟩ := (hg u v).1
      exact (hg v u).2 ⟨f, hf, (abs_sub_comm _ _).trans hmax⟩
    exact le_antisymm (hsym y z) (hsym z y)
  · intro w
    obtain ⟨f, hf, hmax⟩ := (hg y z).1
    rw [← hmax]
    exact (abs_sub_le _ (∫ x, f x ∂ρ w) _).trans
      (add_le_add ((hg y w).2 ⟨f, hf, rfl⟩) ((hg w z).2 ⟨f, hf, rfl⟩))

end DifferentialGeometry.PDE.RicciFlow
end

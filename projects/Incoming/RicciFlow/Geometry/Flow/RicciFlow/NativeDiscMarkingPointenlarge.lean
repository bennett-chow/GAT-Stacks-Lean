/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcurveorder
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

/-! # Restoration of the original terminal marking on a larger open -/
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

/-- Both the intrinsic limit and its ordered supremum on the given completion. -/
def nativeDiscPointEnlarge {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {V : Type*} [TopologicalSpace V] [ChartedSpace F V]
    [IsManifold 𝓘(ℂ, F) ∞ V] [T2Space V] (Z : TopologicalSpace.Opens V)
    [PreconnectedSpace Z] (g : SmoothRiemannianMetric 𝓘(ℝ, F) Z)
    {N : Type*} [TopologicalSpace N] (q : Z → N) (T : ℝ) (G : ℝ → N → N → ℝ) : Prop :=
  let : LocallyCompactSpace Z := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
  let : PseudoMetricSpace Z := g.toPseudoMetricSpace
  let j := fun z : Z => (z : Completion Z)
  nativeDiscMarkedLimit j q T G ∧ nativeDiscPointGapOrder j q T G

/-- Both limits come from precisely the same proper metrics. No isometry,
density or extension of the completed marking is assumed. -/
def nativeDiscMarkingPointenlargeContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    [T2Space V] [SigmaCompactSpace V] (h : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) V)
    (T : ℝ), 0 < T →
  ∀ (Z O : TopologicalSpace.Opens V) [Nonempty Z] [PreconnectedSpace Z] [PreconnectedSpace O]
    (hle : Z ≤ O) (g : SmoothRiemannianMetric 𝓘(ℝ, F) Z)
    {N : Type*} [TopologicalSpace N] [T2Space N] (q : V → N) (G : ℝ → N → N → ℝ),
    let i : Z → O := TopologicalSpace.Opens.inclusion hle
    Continuous q → nativeDiscPrincipalRange F (Set.range i) →
    nativeDiscPointMetricLimit h T Z g →
    nativeDiscPointEnlarge Z g (fun z => q z.val) T G →
    ∀ k, nativeDiscPointMetricLimit h T O k →
      let : LocallyCompactSpace Z := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
      let : LocallyCompactSpace O := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
      let : PseudoMetricSpace Z := g.toPseudoMetricSpace
      let : PseudoMetricSpace O := k.toPseudoMetricSpace
      Isometry i ∧ DenseRange i ∧
        (∃! e : Completion Z ≃ᵢ Completion O,
          ∀ x : Z, e x = (i x : Completion O)) ∧
        nativeDiscPointEnlarge O k (fun y => q y.val) T G

open DifferentialGeometry.Topology.Manifold

private lemma enlarge_gap {Z O : Type*} [PseudoMetricSpace Z] [PseudoMetricSpace O]
    {N : Type*} [TopologicalSpace N] [T2Space N]
    (i : Z → O) (hi : DenseRange i) (e : Completion Z ≃ᵢ Completion O)
    (he : ∀ x : Z, e x = (i x : Completion O))
    (q : O → N) (hq : Continuous q) (T : ℝ) (G : ℝ → N → N → ℝ)
    (hm : nativeDiscMarkedLimit (fun z : Z => (z : Completion Z)) (q ∘ i) T G)
    (ho : nativeDiscPointGapOrder (fun z : Z => (z : Completion Z)) (q ∘ i) T G) :
    let j := fun y : O => (y : Completion O)
    nativeDiscMarkedLimit j q T G ∧ nativeDiscPointGapOrder j q T G := by
  intro j
  obtain ⟨f, hf, hu, hl, hδ, hall⟩ := hm
  let m := e.symm.toHomeomorph.trans f
  have hq' : (m : Completion O → N) ∘ j = q := by
    apply hi.equalizer (m.continuous.comp (Completion.continuous_coe O)) hq
    funext z
    change f (e.symm (i z : Completion O)) = q (i z)
    rw [← he, e.symm_apply_apply]
    exact hf z
  have hdist : (fun y z => dist (m.symm y) (m.symm z)) =
      fun y z => dist (f.symm y) (f.symm z) :=
    funext fun y => funext fun z => e.dist_eq _ _
  have huniq (u : Completion O → N) (hc : Continuous u) (h : ∀ y, u (j y) = q y) :
      u = m := by
    have hh := hu (u ∘ e) (hc.comp e.continuous) fun x => by
      rw [Function.comp_apply, he]
      exact h (i x)
    funext y
    change u y = f (e.symm y)
    rw [← congrFun hh, Function.comp_apply, e.apply_symm_apply]
  refine ⟨⟨m, congrFun hq', huniq, ?_⟩, ?_⟩
  · dsimp only
    simp only [show ∀ y z, dist (m.symm y) (m.symm z) = dist (f.symm y) (f.symm z)
      from fun y z => congrFun (congrFun hdist y) z]
    exact ⟨hl, hδ, hall⟩
  intro a ha
  have heq : a = m := Homeomorph.ext (congrFun (huniq a a.continuous ha))
  rw [heq, hdist]
  exact ho f hf

/-- The inclusion preserves each tangent pairing before the terminal limit.
This gives the principal deletion theorem on the larger smooth metric.
Density then identifies the marking even at the restored points. -/
theorem native_disc_marking_pointenlarge : nativeDiscMarkingPointenlargeContract := by
  intro F _ _ _ V _ _ _ _ _ h T _ Z O _ _ _ hle g N _ _ q G i hq hp hg hm k hk
  let : SigmaCompactSpace Z := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, F) Z.isOpen)
  let : SigmaCompactSpace O := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, F) O.isOpen)
  have hc : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ i := contMDiff_inclusion hle
  have hj (x : Z) (v : TangentSpace 𝓘(ℝ, F) x) :
      mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) i x v = v := by
    have he := mfderiv_comp x
      ((contMDiff_subtype_val (U := O) (I := 𝓘(ℝ, F)) (n := ∞)).mdifferentiableAt (by decide)
        (x := i x))
      (hc.mdifferentiableAt (by decide))
    change mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (Subtype.val : Z → V) x = _ at he
    rw [mfderiv_subtype_val, mfderiv_subtype_val] at he
    exact congrArg (fun f => f v) he.symm
  have hl : IsLocalDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ i :=
    isLocalDiffeomorph_of_injective_mfderiv i hc
      (fun x v w h' => (hj x v).symm.trans (h'.trans (hj x w))) rfl
  have hinj : Function.Injective i := fun _ _ hxy =>
    Subtype.ext (congrArg (Subtype.val : O → V) hxy)
  obtain ⟨hi, hd, _, _, he⟩ := native_disc_marking_restore g k i hl hinj hp (by
    intro x v w
    rw [hj, hj]
    have h₁ := hg x v w
    have h₂ := hk (i x) v w
    simp only [SmoothRiemannianMetric.restrictOpen_inner] at h₁ h₂
    exact tendsto_nhds_unique h₁ h₂)
  intro lZ lO
  refine ⟨hi, hd, he, ?_⟩
  let : PseudoMetricSpace Z := g.toPseudoMetricSpace
  let : PseudoMetricSpace O := k.toPseudoMetricSpace
  obtain ⟨e, h₀, _⟩ := he
  exact enlarge_gap i hd e h₀ (fun y : O => q y.val)
    (hq.comp continuous_subtype_val) T G hm.1 hm.2

end DifferentialGeometry.PDE.RicciFlow
end

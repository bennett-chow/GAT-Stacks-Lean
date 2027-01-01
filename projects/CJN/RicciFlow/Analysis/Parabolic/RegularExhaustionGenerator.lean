/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.FunctionalAnalysis.OneSubInverse
import RicciFlow.Analysis.Elliptic.RegularExhaustionResolventInjectivity
import RicciFlow.Analysis.Parabolic.RegularExhaustionResolventEvolution

/-!
# The actual strong generator of the exhaustion heat semigroup

Construct the partial operator `1 - R₁⁻¹` on the actual resolvent range. It is
self-adjoint and nonpositive. The integral evolution identity gives the strong
heat derivative on this range, including the right derivative at time zero.
Conversely, symmetry and self-adjointness show that every existing strong right
derivative at zero belongs to this graph. Thus the full generator is identified.

Identification with the local smooth Laplacian and a complete pointwise heat
kernel require further results.
-/
noncomputable section
open Manifold Set Filter
open scoped Manifold ContDiff ENNReal Topology
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Integral.Measure
open _root_.MeasureTheory
namespace DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
variable {m : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ (MorseModel (m + 1)) H)
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (g : SmoothRiemannianMetric I M)
local notation "L2" => Lp ℝ 2 (riemannianVolumeMeasure I M g)

/-- The canonical partial generator `1 - R₁⁻¹` on the range of the unit resolvent. -/
def regularExhaustionGenerator : L2 →ₗ.[ℝ] L2 :=
  (regularExhaustionResolvent I g 1 zero_lt_one).oneSubInverse
    (regularExhaustionResolvent_injective I g 1 zero_lt_one)

/-- The generator acts by `R₁ f - f` on its defining resolvent range. -/
theorem regularExhaustionGenerator_apply (f : L2) :
    regularExhaustionGenerator I g
      ⟨regularExhaustionResolvent I g 1 zero_lt_one f, ⟨f, rfl⟩⟩ =
      regularExhaustionResolvent I g 1 zero_lt_one f - f :=
  ContinuousLinearMap.oneSubInverse_apply _ _ f

/-- The canonical exhaustion generator is self-adjoint. -/
theorem regularExhaustionGenerator_isSelfAdjoint :
    IsSelfAdjoint (regularExhaustionGenerator I g) :=
  ContinuousLinearMap.oneSubInverse_isSelfAdjoint _ _
    (regularExhaustionResolvent_isSelfAdjoint I g 1 zero_lt_one)
    (regularExhaustionResolvent_denseRange I g 1 zero_lt_one)

/-- The canonical exhaustion generator is nonpositive in the ambient L² pairing. -/
theorem regularExhaustionGenerator_nonpos
    (u : (regularExhaustionGenerator I g).domain) :
    inner ℝ (regularExhaustionGenerator I g u) (u : L2) ≤ 0 := by
  obtain ⟨f, hf⟩ := u.property
  have hu : u = (⟨regularExhaustionResolvent I g 1 zero_lt_one f, ⟨f, rfl⟩⟩ :
      (regularExhaustionGenerator I g).domain) := Subtype.ext hf.symm
  rw [hu, regularExhaustionGenerator_apply, inner_sub_left]
  change inner ℝ (regularExhaustionResolvent I g 1 zero_lt_one f)
      (regularExhaustionResolvent I g 1 zero_lt_one f) -
    inner ℝ f (regularExhaustionResolvent I g 1 zero_lt_one f) ≤ 0
  rw [real_inner_self_eq_norm_sq, real_inner_comm]
  exact sub_nonpos.mpr (regularExhaustionResolvent_quadratic I g 1 zero_lt_one f)

end DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open DifferentialGeometry.Integral.Measure
open _root_.MeasureTheory
variable {m : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ (MorseModel (m + 1)) H)
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (g : SmoothRiemannianMetric I M)
local notation "L2" => Lp ℝ 2 (riemannianVolumeMeasure I M g)

/-- Resolvent data have the expected strong heat derivative on nonnegative times. -/
theorem regularExhaustionHeat_resolvent_hasDerivWithinAt
    (F : L2) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun s => regularExhaustionHeatSemigroup I g s
        (regularExhaustionResolvent I g 1 zero_lt_one F))
      (regularExhaustionHeatSemigroup I g t
        (regularExhaustionResolvent I g 1 zero_lt_one F - F)) (Ici 0) t := by
  let S := regularExhaustionHeatSemigroup I g
  let R := regularExhaustionResolvent I g 1 zero_lt_one
  let W : ℝ → L2 := fun s => S (max s 0) (R F - F)
  have hw : Continuous W := (S.continuousOn_apply (R F - F)).comp_continuous
    (continuous_id.max continuous_const) (fun x => show 0 ≤ max x 0 from le_max_right x 0)
  have hd := intervalIntegral.integral_hasDerivAt_right (a := 0) (b := t)
    (hw.intervalIntegrable 0 t) hw.aestronglyMeasurable.stronglyMeasurableAtFilter
    hw.continuousAt
  have heq (s : ℝ) (hs : s ∈ Ici 0) : S s (R F) = (∫ w in (0 : ℝ)..s, W w) + R F := by
    have hi : (∫ w in (0 : ℝ)..s, W w) = ∫ w in (0 : ℝ)..s, S w (R F - F) := by
      apply intervalIntegral.integral_congr
      intro w hw
      rw [uIcc_of_le hs] at hw
      exact congrArg (fun r => S r (R F - F)) (max_eq_left hw.1)
    rw [hi]
    exact (sub_eq_iff_eq_add).mp (regularExhaustionHeat_resolvent_integral I g F s hs)
  have hder := (hd.add_const (R F)).hasDerivWithinAt.congr_of_mem heq ht
  simpa only [W, max_eq_left ht] using hder

/-- Every generator-domain orbit has derivative equal to heat evolution of its generator. -/
theorem regularExhaustionHeat_generator_hasDerivWithinAt
    (u : (regularExhaustionGenerator I g).domain) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => regularExhaustionHeatSemigroup I g s (u : L2))
      (regularExhaustionHeatSemigroup I g t (regularExhaustionGenerator I g u))
      (Ici 0) t := by
  obtain ⟨F, hF⟩ := u.property
  have hu : u = (⟨regularExhaustionResolvent I g 1 zero_lt_one F, ⟨F, rfl⟩⟩ :
      (regularExhaustionGenerator I g).domain) := Subtype.ext hF.symm
  rw [hu, regularExhaustionGenerator_apply]
  exact regularExhaustionHeat_resolvent_hasDerivWithinAt I g F t ht

/-- The generator graph is exactly the strong right derivative relation at time zero. -/
theorem regularExhaustionGenerator_graph_iff (u v : L2) :
    (u, v) ∈ (regularExhaustionGenerator I g).graph ↔
      HasDerivWithinAt (fun t => regularExhaustionHeatSemigroup I g t u) v (Ici 0) 0 := by
  let A := regularExhaustionGenerator I g
  let S := regularExhaustionHeatSemigroup I g
  have hself : A.adjoint = A := regularExhaustionGenerator_isSelfAdjoint I g
  have hdense : Dense (A.domain : Set L2) :=
    (regularExhaustionGenerator_isSelfAdjoint I g).dense_domain
  constructor
  · intro huv
    obtain ⟨w, hw, hv⟩ := A.mem_graph_iff.mp huv
    have h := regularExhaustionHeat_generator_hasDerivWithinAt I g w 0 le_rfl
    rw [S.apply_zero] at h
    change regularExhaustionGenerator I g w = v at hv
    simpa only [hw, hv, ContinuousLinearMap.id_apply] using h
  · intro hd
    have hpair (w : A.domain) : inner ℝ v (w : L2) = inner ℝ u (A w) := by
      change HasDerivWithinAt (fun t => S t u) v (Ici 0) 0 at hd
      have hwd := regularExhaustionHeat_generator_hasDerivWithinAt I g w 0 le_rfl
      change HasDerivWithinAt (fun t => S t w) (S 0 (A w)) (Ici 0) 0 at hwd
      rw [S.apply_zero] at hwd
      have hd₁ : HasDerivWithinAt (fun t => inner ℝ (S t u) (w : L2))
          (inner ℝ v (w : L2)) (Ici 0) 0 := by
        simpa only [inner_zero_right, zero_add] using
          hd.inner ℝ (hasDerivWithinAt_const 0 (Ici 0) (w : L2))
      have hd₂ : HasDerivWithinAt (fun t => inner ℝ u (S t w))
          (inner ℝ u (A w)) (Ici 0) 0 := by
        simpa only [inner_zero_left, add_zero, ContinuousLinearMap.id_apply] using
          (hasDerivWithinAt_const 0 (Ici 0) u).inner ℝ hwd
      have heq : (fun t => inner ℝ (S t u) (w : L2)) =ᶠ[
          𝓝[Ici 0] (0 : ℝ)] (fun t => inner ℝ u (S t w)) := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact regularExhaustionHeatSemigroup_inner I g t ht u w
      have hx : inner ℝ (S 0 u) (w : L2) = inner ℝ u (S 0 w) :=
        regularExhaustionHeatSemigroup_inner I g 0 le_rfl u w
      exact (uniqueDiffWithinAt_Ici 0).eq_deriv _ hd₁
        (hd₂.congr_of_eventuallyEq heq hx)
    have hu : u ∈ A.adjoint.domain := A.mem_adjoint_domain_of_exists u ⟨v, hpair⟩
    have hv : A.adjoint ⟨u, hu⟩ = v := A.adjoint_apply_eq hdense ⟨u, hu⟩ hpair
    have hg : (u, v) ∈ A.adjoint.graph := A.adjoint.mem_graph_iff.mpr ⟨⟨u, hu⟩, rfl, hv⟩
    rwa [hself] at hg
end DifferentialGeometry.Analysis.Parabolic.Dirichlet

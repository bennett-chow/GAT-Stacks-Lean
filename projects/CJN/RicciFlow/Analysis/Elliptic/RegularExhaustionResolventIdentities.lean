/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Elliptic.RegularSublevelResolvent
import RicciFlow.Analysis.Elliptic.DirichletResolventIdentities
import RicciFlow.Analysis.FunctionalAnalysis.StrongOperatorConvergence

/-!
# Identities for the canonical regular-exhaustion resolvent

The L² zero-extension isometry transports the compact-domain resolvent identities
exactly. Uniform bounds allow products to pass through strong domain limits,
giving the canonical exhaustion resolvent its resolvent identity, self-adjointness,
and quadratic contraction estimate.
-/

noncomputable section
open Manifold Set Function TopologicalSpace Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open DifferentialGeometry.Topology.Morse
variable {m : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ (MorseModel (m + 1)) H)
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
variable (f : M → ℝ) (a : ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
  (hreg : ∀ x : M, f x = a → ¬ IsCriticalPointAt I f x)
local notation "J" => modelWithCornersEuclideanHalfSpace (m + 1)


open _root_.MeasureTheory
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Laplacian.WithBoundary
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace (SublevelSpace f a) := borel (SublevelSpace f a)
private local instance : BorelSpace (SublevelSpace f a) := ⟨rfl⟩


/-- The ambiently transported domain resolvent is symmetric. -/
theorem sublevelAmbientResolvent_inner [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (hD : IsCompact (sublevel f a))
    (τ : ℝ) (hτ : 0 < τ) (F G : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
    inner ℝ (sublevelAmbientResolvent I f a hf hreg g hD τ hτ F) G =
      inner ℝ F (sublevelAmbientResolvent I f a hf hreg g hD τ hτ G) := by
  let := manifoldSublevelEuclideanChartedSpace I f a hf hreg
  let := manifoldSublevelEuclidean_isManifold I f a hf hreg
  let : CompactSpace (SublevelSpace f a) := isCompact_iff_compactSpace.mp hD
  let E := (sublevelL2ZeroExtend I f a hf hreg g).toContinuousLinearMap
  let R := weightedResolventDirichletL2 (sublevelMetric I g f a hf hreg) τ hτ
  change inner ℝ (E (R (E.adjoint F))) G = inner ℝ F (E (R (E.adjoint G)))
  rw [← E.adjoint_inner_right, weightedResolventDirichletL2_inner,
    E.adjoint_inner_left]

/-- The ambient domain resolvent satisfies the quadratic contraction estimate. -/
theorem sublevelAmbientResolvent_quadratic [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (hD : IsCompact (sublevel f a))
    (τ : ℝ) (hτ : 0 < τ) (F : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
    ‖sublevelAmbientResolvent I f a hf hreg g hD τ hτ F‖ ^ 2 ≤
      inner ℝ (sublevelAmbientResolvent I f a hf hreg g hD τ hτ F) F := by
  let := manifoldSublevelEuclideanChartedSpace I f a hf hreg
  let := manifoldSublevelEuclidean_isManifold I f a hf hreg
  let : CompactSpace (SublevelSpace f a) := isCompact_iff_compactSpace.mp hD
  let E := sublevelL2ZeroExtend I f a hf hreg g
  let R := weightedResolventDirichletL2 (sublevelMetric I g f a hf hreg) τ hτ
  change ‖E (R (E.toContinuousLinearMap.adjoint F))‖ ^ 2 ≤
    inner ℝ (E.toContinuousLinearMap (R (E.toContinuousLinearMap.adjoint F))) F
  rw [E.norm_map, ← E.toContinuousLinearMap.adjoint_inner_right]
  exact weightedResolventDirichletL2_quadratic _ τ hτ _

/-- Zero-extension transport preserves the actual domain resolvent identity. -/
theorem sublevelAmbientResolvent_resolventIdentity [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (hD : IsCompact (sublevel f a))
    (τ : ℝ) (hτ : 0 < τ) (σ : ℝ) (hσ : 0 < σ) :
    τ • sublevelAmbientResolvent I f a hf hreg g hD τ hτ -
        σ • sublevelAmbientResolvent I f a hf hreg g hD σ hσ =
      (τ - σ) • (sublevelAmbientResolvent I f a hf hreg g hD τ hτ).comp
        (sublevelAmbientResolvent I f a hf hreg g hD σ hσ) := by
  let := manifoldSublevelEuclideanChartedSpace I f a hf hreg
  let := manifoldSublevelEuclidean_isManifold I f a hf hreg
  let : CompactSpace (SublevelSpace f a) := isCompact_iff_compactSpace.mp hD
  let E := sublevelL2ZeroExtend I f a hf hreg g
  let A := E.toContinuousLinearMap
  let R := weightedResolventDirichletL2 (sublevelMetric I g f a hf hreg) τ hτ
  let S := weightedResolventDirichletL2 (sublevelMetric I g f a hf hreg) σ hσ
  have hAE (u) : A.adjoint (A u) = u := by
    have h := congrArg (fun T => T u) E.adjoint_comp_self
    exact h
  apply ContinuousLinearMap.ext
  intro F
  change τ • A (R (A.adjoint F)) - σ • A (S (A.adjoint F)) =
    (τ - σ) • A (R (A.adjoint (A (S (A.adjoint F)))))
  have hid : τ • R (A.adjoint F) - σ • S (A.adjoint F) =
      (τ - σ) • R (S (A.adjoint F)) :=
    congrArg (fun T => T (A.adjoint F))
      (weightedResolventDirichletL2_resolventIdentity _ τ hτ σ hσ)
  have hout := congrArg A hid
  simp only [map_sub, map_smul] at hout
  rw [hAE]
  exact hout


/-- The canonical exhaustion resolvent is symmetric in the ambient L² pairing. -/
theorem regularExhaustionResolvent_inner [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (τ : ℝ) (hτ : 0 < τ)
    (F G : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
    inner ℝ (regularExhaustionResolvent I g τ hτ F) G =
      inner ℝ F (regularExhaustionResolvent I g τ hτ G) := by
  obtain ⟨D⟩ := nonempty_regularSublevelExhaustion (M := M) I
  have hF := tendsto_regularExhaustionResolvent I g D τ hτ F
  have hG := tendsto_regularExhaustionResolvent I g D τ hτ G
  apply tendsto_nhds_unique (hF.inner tendsto_const_nhds)
  apply (tendsto_const_nhds.inner hG).congr'
  exact Eventually.of_forall fun n =>
    (sublevelAmbientResolvent_inner I (D.function n) (D.level n) (D.smooth n)
      (D.regular n) g (D.compact n) τ hτ F G).symm

/-- The canonical exhaustion resolvent satisfies the quadratic contraction estimate. -/
theorem regularExhaustionResolvent_quadratic [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (τ : ℝ) (hτ : 0 < τ)
    (F : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
    ‖regularExhaustionResolvent I g τ hτ F‖ ^ 2 ≤
      inner ℝ (regularExhaustionResolvent I g τ hτ F) F := by
  obtain ⟨D⟩ := nonempty_regularSublevelExhaustion (M := M) I
  have hF := tendsto_regularExhaustionResolvent I g D τ hτ F
  exact le_of_tendsto_of_tendsto (hF.norm.pow 2) (hF.inner tendsto_const_nhds)
    (Eventually.of_forall fun n => sublevelAmbientResolvent_quadratic I
      (D.function n) (D.level n) (D.smooth n) (D.regular n) g (D.compact n) τ hτ F)

/-- Strong domain limits satisfy the resolvent identity at every pair of positive parameters. -/
theorem regularExhaustionResolvent_resolventIdentity [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (τ : ℝ) (hτ : 0 < τ) (σ : ℝ) (hσ : 0 < σ) :
    τ • regularExhaustionResolvent I g τ hτ - σ • regularExhaustionResolvent I g σ hσ =
      (τ - σ) • (regularExhaustionResolvent I g τ hτ).comp
        (regularExhaustionResolvent I g σ hσ) := by
  obtain ⟨D⟩ := nonempty_regularSublevelExhaustion (M := M) I
  let Rs := fun n => sublevelAmbientResolvent I (D.function n) (D.level n) (D.smooth n)
    (D.regular n) g (D.compact n) τ hτ
  let Ss := fun n => sublevelAmbientResolvent I (D.function n) (D.level n) (D.smooth n)
    (D.regular n) g (D.compact n) σ hσ
  let R := regularExhaustionResolvent I g τ hτ
  let S := regularExhaustionResolvent I g σ hσ
  have hR : ∀ F, Tendsto (fun n => Rs n F) atTop (𝓝 (R F)) :=
    tendsto_regularExhaustionResolvent I g D τ hτ
  have hS : ∀ F, Tendsto (fun n => Ss n F) atTop (𝓝 (S F)) :=
    tendsto_regularExhaustionResolvent I g D σ hσ
  have hbound (n : ℕ) : ‖Rs n‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro F
    simpa only [one_mul] using sublevelAmbientResolvent_norm_le I (D.function n) (D.level n)
      (D.smooth n) (D.regular n) g (D.compact n) τ hτ F
  apply ContinuousLinearMap.ext
  intro F
  have hprod := ContinuousLinearMap.tendsto_apply_of_uniform_bound Rs R 1 hbound hR
    (hS F)
  have hleft := ((hR F).const_smul τ).sub ((hS F).const_smul σ)
  have hright := hprod.const_smul (τ - σ)
  change τ • R F - σ • S F = (τ - σ) • R (S F)
  apply tendsto_nhds_unique hleft
  apply hright.congr'
  apply Eventually.of_forall
  intro n
  exact (congrArg (fun T => T F) (sublevelAmbientResolvent_resolventIdentity I
    (D.function n) (D.level n) (D.smooth n) (D.regular n) g (D.compact n) τ hτ σ hσ)).symm


/-- The canonical exhaustion resolvent is a self-adjoint bounded operator on ambient L². -/
theorem regularExhaustionResolvent_isSelfAdjoint [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (τ : ℝ) (hτ : 0 < τ) :
    IsSelfAdjoint (regularExhaustionResolvent I g τ hτ) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    (regularExhaustionResolvent_inner I g τ hτ)

end DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet

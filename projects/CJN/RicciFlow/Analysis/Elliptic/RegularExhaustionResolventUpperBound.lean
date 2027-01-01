/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Elliptic.RegularSublevelResolvent
import RicciFlow.Analysis.Elliptic.DirichletResolventUpperBound
import RicciFlow.Analysis.Sobolev.RegularSublevelUpperBounds

/-!
# Constant bounds for the canonical exhaustion resolvent

The actual domain resolvents preserve upper bounds after restriction and zero
extension. Closedness in L2 passes the same bound to the exhaustion limit.
-/
noncomputable section
open Manifold Set Function TopologicalSpace Filter
open scoped Manifold ContDiff Topology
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


theorem sublevelAmbientResolvent_le_const [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (hD : IsCompact (sublevel f a))
    (τ : ℝ) (hτ : 0 < τ) (F : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    {c : ℝ} (hc : 0 ≤ c) (hF : ∀ᵐ x ∂riemannianVolumeMeasure I M g, F x ≤ c) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      sublevelAmbientResolvent I f a hf hreg g hD τ hτ F x ≤ c := by
  let := manifoldSublevelEuclideanChartedSpace I f a hf hreg
  let := manifoldSublevelEuclidean_isManifold I f a hf hreg
  let : CompactSpace (SublevelSpace f a) := isCompact_iff_compactSpace.mp hD
  let E := sublevelL2ZeroExtend I f a hf hreg g
  let gD := sublevelMetric I g f a hf hreg
  change ∀ᵐ x ∂riemannianVolumeMeasure I M g,
    E (weightedResolventDirichletL2 gD τ hτ (E.toContinuousLinearMap.adjoint F)) x ≤ c
  exact sublevelL2ZeroExtend_le_const I f a hf hreg g c hc _
    (weightedResolventDirichletL2_le_const gD τ hτ _ hc
      (sublevelL2ZeroExtend_adjoint_le_const I f a hf hreg g F c hF))

omit f a hf hreg in
theorem regularExhaustionResolvent_le_const [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (τ : ℝ) (hτ : 0 < τ)
    (F : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    {c : ℝ} (hc : 0 ≤ c) (hF : ∀ᵐ x ∂riemannianVolumeMeasure I M g, F x ≤ c) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      regularExhaustionResolvent I g τ hτ F x ≤ c := by
  obtain ⟨D⟩ := nonempty_regularSublevelExhaustion (M := M) I
  apply (Lp.isClosed_ae_le_const c hc).mem_of_tendsto
    (tendsto_regularExhaustionResolvent I g D τ hτ F)
  exact Eventually.of_forall fun n =>
    sublevelAmbientResolvent_le_const I (D.function n) (D.level n) (D.smooth n)
      (D.regular n) g (D.compact n) τ hτ F hc hF
end DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet

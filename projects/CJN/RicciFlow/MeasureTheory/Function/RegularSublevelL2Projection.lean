/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.MeasureTheory.Function.LpExhaustionProjection
import RicciFlow.Analysis.Sobolev.RegularSublevelDirichletRestriction
import RicciFlow.Topology.Manifold.RegularSublevelExhaustion

/-!
# L² projections onto regular sublevel domains

The canonical manifold zero-extension map has the same ambient range projection
as zero extension from the restricted measure. It is the actual strict-sublevel
indicator, and regular exhaustions give strong convergence to the identity.
-/

noncomputable section
open Manifold Set Function TopologicalSpace Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open _root_.MeasureTheory
open DifferentialGeometry.Integral.Measure
namespace DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
variable {m : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ (MorseModel (m + 1)) H)
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (f : M → ℝ) (a : ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
  (hreg : ∀ x : M, f x = a → ¬ IsCriticalPointAt I f x)
variable (g : SmoothRiemannianMetric I M)
local notation "J" => modelWithCornersEuclideanHalfSpace (m + 1)
local notation "L2" => Lp ℝ 2 (riemannianVolumeMeasure I M g)
private local instance : MeasurableSpace (SublevelSpace f a) := borel (SublevelSpace f a)
private local instance : BorelSpace (SublevelSpace f a) := ⟨rfl⟩

/-- The regular-sublevel range projection equals the restricted-measure range projection. -/
theorem sublevelL2Projection_eq :
    let E := (sublevelL2ZeroExtend I f a hf hreg g).toContinuousLinearMap
    let Z := (Lp.zeroExtendₗᵢ (μ := riemannianVolumeMeasure I M g)
      (s := {x | f x < a}) (𝕜 := ℝ) (E := ℝ) (p := 2)
      (isOpen_lt hf.continuous continuous_const).measurableSet).toContinuousLinearMap
    E.comp E.adjoint = Z.comp Z.adjoint := by
  let := manifoldSublevelEuclideanChartedSpace I f a hf hreg
  let := manifoldSublevelEuclidean_isManifold I f a hf hreg
  let : SigmaCompactSpace (SublevelSpace f a) :=
    (isClosed_le hf.continuous continuous_const).sigmaCompactSpace
  let μ := riemannianVolumeMeasure I M g
  let ν := riemannianVolumeMeasure J (SublevelSpace f a) (sublevelMetric I g f a hf hreg)
  have hclosed : IsClosed (sublevel f a) := isClosed_le hf.continuous continuous_const
  have he : MeasurableEmbedding (Subtype.val : SublevelSpace f a → M) :=
    hclosed.isClosedEmbedding_subtypeVal.measurableEmbedding (mα := borel (SublevelSpace f a))
  have hmp : MeasurePreserving (Subtype.val : SublevelSpace f a → M) ν
      (μ.restrict {x | f x < a}) :=
    ⟨he.measurable, map_riemannianVolumeMeasure_sublevelMetric_eq_restrict_lt I g f a hf hreg⟩
  let U := (he.lpEquiv (𝕜 := ℝ) (E := ℝ) (p := 2) hmp).symm
  let Z := (Lp.zeroExtendₗᵢ (μ := μ) (s := {x | f x < a}) (𝕜 := ℝ) (E := ℝ) (p := 2)
    (isOpen_lt hf.continuous continuous_const).measurableSet).toContinuousLinearMap
  have hE : (sublevelL2ZeroExtend I f a hf hreg g).toContinuousLinearMap =
      Z.comp (U : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 (μ.restrict {x | f x < a})) := rfl
  change (sublevelL2ZeroExtend I f a hf hreg g).toContinuousLinearMap.comp
    (sublevelL2ZeroExtend I f a hf hreg g).toContinuousLinearMap.adjoint = Z.comp Z.adjoint
  rw [hE, ContinuousLinearMap.adjoint_comp, U.adjoint_eq_symm]
  apply ContinuousLinearMap.ext
  intro F
  change Z (U (U.symm (Z.adjoint F))) = Z (Z.adjoint F)
  rw [U.apply_symm_apply]

/-- The regular-sublevel L² projection is the strict-sublevel indicator almost everywhere. -/
theorem coeFn_sublevelL2Projection (F : L2) :
    let E := sublevelL2ZeroExtend I f a hf hreg g
    (E (E.toContinuousLinearMap.adjoint F) : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g]
      {x | f x < a}.indicator F := by
  have heq := congrArg (fun T => T F) (sublevelL2Projection_eq I f a hf hreg g)
  change ((sublevelL2ZeroExtend I f a hf hreg g).toContinuousLinearMap.comp
    (sublevelL2ZeroExtend I f a hf hreg g).toContinuousLinearMap.adjoint) F =ᵐ[_] _
  rw [heq]
  exact Lp.coeFn_zeroExtend_adjoint_projection _ F

omit f a hf hreg in
/-- Regular-sublevel L² projections converge strongly to the identity. -/
theorem tendsto_sublevelL2Projection
    (D : RegularSublevelExhaustion (M := M) I) (F : L2) :
    Tendsto (fun n =>
      let E := sublevelL2ZeroExtend I (D.function n) (D.level n)
        (D.smooth n) (D.regular n) g
      E (E.toContinuousLinearMap.adjoint F)) atTop (𝓝 F) := by
  have hmono : Monotone (fun n => {x : M | D.function n x < D.level n}) := by
    apply monotone_nat_of_le_succ
    intro n x hx
    exact D.nested n (show D.function n x ≤ D.level n from hx.le)
  have hcover : AECover (riemannianVolumeMeasure I M g) atTop
      (fun n => {x : M | D.function n x < D.level n}) := by
    constructor
    · apply Eventually.of_forall
      intro x
      obtain ⟨N, hN⟩ := D.exhaustive x
      exact eventually_atTop.mpr ⟨N, fun n hn => hmono hn hN⟩
    · intro n
      exact (isOpen_lt (D.smooth n).continuous continuous_const).measurableSet
  have h := Lp.tendsto_zeroExtend_adjoint_projection hcover F
  apply h.congr'
  apply Eventually.of_forall
  intro n
  exact (congrArg (fun T => T F) (sublevelL2Projection_eq I
    (D.function n) (D.level n) (D.smooth n) (D.regular n) g)).symm
end DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet

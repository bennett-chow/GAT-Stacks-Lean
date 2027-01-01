/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.MeasureTheory.Function.LpBoundedMultiplier
import RicciFlow.Analysis.Sobolev.RegularSublevelDirichletRestriction
import DifferentialGeometry.Analysis.Elliptic.Regularity.SmoothScalar.MulLp

/-!
# Smooth multipliers commute with regular-sublevel L2 transport

Restriction of the actual smooth weight commutes with the adjoint L2 restriction
and zero-extension isometry. The proofs use the representative laws, actual
sublevel volume transport, and the real L2 pairing.
-/
noncomputable section
namespace DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open _root_.Manifold Set Function TopologicalSpace _root_.MeasureTheory
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal _root_.InnerProductSpace
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
variable {m : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ (MorseModel (m + 1)) H)
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable (f : M → ℝ) (a : ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
  (hreg : ∀ x : M, f x = a → ¬ IsCriticalPointAt I f x)
local notation "J" => modelWithCornersEuclideanHalfSpace (m + 1)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace (SublevelSpace f a) := borel (SublevelSpace f a)
private local instance : BorelSpace (SublevelSpace f a) := ⟨rfl⟩

def sublevelSmoothScalarRestriction (φ : C^∞⟮I, M; ℝ⟯) :
    letI := manifoldSublevelEuclideanChartedSpace I f a hf hreg
    letI := manifoldSublevelEuclidean_isManifold I f a hf hreg
    C^∞⟮J, SublevelSpace f a; ℝ⟯ := by
  let := manifoldSublevelEuclideanChartedSpace I f a hf hreg
  let := manifoldSublevelEuclidean_isManifold I f a hf hreg
  exact ⟨φ ∘ Subtype.val, φ.contMDiff.comp
    (contMDiff_manifoldSublevelEuclideanInclusion I f a hf hreg)⟩

theorem sublevelL2ZeroExtend_adjoint_smoothMul (g : SmoothRiemannianMetric I M)
    (hD : IsCompact (sublevel f a)) (φ : C^∞⟮I, M; ℝ⟯)
    (hφ : MemLp (φ : M → ℝ) ∞ (riemannianVolumeMeasure I M g))
    (F : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
    letI := manifoldSublevelEuclideanChartedSpace I f a hf hreg
    letI := manifoldSublevelEuclidean_isManifold I f a hf hreg
    letI : CompactSpace (SublevelSpace f a) := isCompact_iff_compactSpace.mp hD
    (sublevelL2ZeroExtend I f a hf hreg g).toContinuousLinearMap.adjoint (hφ.mulLp F) =
      smoothMulLp (sublevelMetric I g f a hf hreg)
        (sublevelSmoothScalarRestriction I f a hf hreg φ)
        ((sublevelL2ZeroExtend I f a hf hreg g).toContinuousLinearMap.adjoint F) := by
  let := manifoldSublevelEuclideanChartedSpace I f a hf hreg
  let := manifoldSublevelEuclidean_isManifold I f a hf hreg
  let : CompactSpace (SublevelSpace f a) := isCompact_iff_compactSpace.mp hD
  let ν := riemannianVolumeMeasure J (SublevelSpace f a) (sublevelMetric I g f a hf hreg)
  have hclosed : IsClosed (sublevel f a) := isClosed_le hf.continuous continuous_const
  have he : MeasurableEmbedding (Subtype.val : SublevelSpace f a → M) :=
    hclosed.isClosedEmbedding_subtypeVal.measurableEmbedding
      (mα := borel (SublevelSpace f a))
  have hmap : (hφ.mulLp F : M → ℝ) =ᵐ[Measure.map (Subtype.val : SublevelSpace f a → M) ν]
      (fun x => φ x * F x) := by
    rw [map_riemannianVolumeMeasure_sublevelMetric_eq_restrict_lt I g f a hf hreg]
    exact ae_restrict_of_ae (hφ.coeFn_mulLp F)
  apply Lp.ext
  filter_upwards [coeFn_sublevelL2ZeroExtend_adjoint I f a hf hreg g (hφ.mulLp F),
    coeFn_sublevelL2ZeroExtend_adjoint I f a hf hreg g F, he.ae_map_iff.mp hmap,
    smoothMulLp_apply_coeFn (sublevelMetric I g f a hf hreg)
      (sublevelSmoothScalarRestriction I f a hf hreg φ)
      ((sublevelL2ZeroExtend I f a hf hreg g).toContinuousLinearMap.adjoint F)]
    with x h1 h2 h3 h4
  change _ = _ * _ at h4
  rw [h1, h4, h2]
  exact h3

theorem sublevelL2ZeroExtend_smoothMul (g : SmoothRiemannianMetric I M)
    (hD : IsCompact (sublevel f a)) (φ : C^∞⟮I, M; ℝ⟯)
    (hφ : MemLp (φ : M → ℝ) ∞ (riemannianVolumeMeasure I M g)) :
    letI := manifoldSublevelEuclideanChartedSpace I f a hf hreg
    letI := manifoldSublevelEuclidean_isManifold I f a hf hreg
    letI : CompactSpace (SublevelSpace f a) := isCompact_iff_compactSpace.mp hD
    ∀ u : Lp ℝ 2 (riemannianVolumeMeasure J (SublevelSpace f a)
      (sublevelMetric I g f a hf hreg)),
      hφ.mulLp (sublevelL2ZeroExtend I f a hf hreg g u) =
        sublevelL2ZeroExtend I f a hf hreg g
          (smoothMulLp (sublevelMetric I g f a hf hreg)
            (sublevelSmoothScalarRestriction I f a hf hreg φ) u) := by
  let := manifoldSublevelEuclideanChartedSpace I f a hf hreg
  let := manifoldSublevelEuclidean_isManifold I f a hf hreg
  let : CompactSpace (SublevelSpace f a) := isCompact_iff_compactSpace.mp hD
  intro u
  let Z := sublevelL2ZeroExtend I f a hf hreg g
  apply ext_inner_right ℝ
  intro F
  rw [hφ.inner_mulLp]
  change ⟪Z.toContinuousLinearMap u, hφ.mulLp F⟫_ℝ = _
  rw [← Z.toContinuousLinearMap.adjoint_inner_right]
  rw [sublevelL2ZeroExtend_adjoint_smoothMul I f a hf hreg g hD φ hφ]
  have hm (v w) : ⟪smoothMulLp (sublevelMetric I g f a hf hreg)
      (sublevelSmoothScalarRestriction I f a hf hreg φ) v, w⟫_ℝ =
      ⟪v, smoothMulLp (sublevelMetric I g f a hf hreg)
        (sublevelSmoothScalarRestriction I f a hf hreg φ) w⟫_ℝ := by
    rw [L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [smoothMulLp_apply_coeFn (sublevelMetric I g f a hf hreg)
      (sublevelSmoothScalarRestriction I f a hf hreg φ) v,
      smoothMulLp_apply_coeFn (sublevelMetric I g f a hf hreg)
        (sublevelSmoothScalarRestriction I f a hf hreg φ) w] with x hv hw
    simp only [hv, hw, RCLike.inner_apply, conj_trivial]
    ring
  rw [← hm]
  exact Z.toContinuousLinearMap.adjoint_inner_right _ _
end DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet

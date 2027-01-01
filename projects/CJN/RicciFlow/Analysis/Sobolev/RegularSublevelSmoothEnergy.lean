/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Sobolev.RegularSublevelDirichletExtension

/-!
# Smooth restriction and the exact regular-sublevel energy pairing

A smooth ambient scalar function supported inside a compact regular sublevel
restricts to an actual smooth Dirichlet function. Its completed H¹ pairing
with another such restriction is the ambient mass plus gradient pairing,
using the actual sublevel metric and Riemannian volume.
-/
noncomputable section
open Manifold Set Function TopologicalSpace Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open DifferentialGeometry.Topology.Morse
open _root_.MeasureTheory
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Laplacian.WithBoundary
variable {m : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ (MorseModel (m + 1)) H)
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable (f : M → ℝ) (a : ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
  (hreg : ∀ x : M, f x = a → ¬ IsCriticalPointAt I f x)
variable (g : SmoothRiemannianMetric I M) (hD : IsCompact (sublevel f a))
local notation "J" => modelWithCornersEuclideanHalfSpace (m + 1)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace (SublevelSpace f a) := borel (SublevelSpace f a)
private local instance : BorelSpace (SublevelSpace f a) := ⟨rfl⟩

/-- Restriction of an ambient smooth scalar function supported in the strict sublevel. -/
def sublevelSmoothRestriction (F : M → ℝ)
    (hF : ContMDiff I 𝓘(ℝ, ℝ) ∞ F) (hFs : tsupport F ⊆ {x | f x < a}) :
    letI := manifoldSublevelEuclideanChartedSpace I f a hf hreg
    letI := manifoldSublevelEuclidean_isManifold I f a hf hreg
    letI : CompactSpace (SublevelSpace f a) := isCompact_iff_compactSpace.mp hD
    SmoothScalarDirichlet (sublevelMetric I g f a hf hreg) := by
  let := manifoldSublevelEuclideanChartedSpace I f a hf hreg
  let := manifoldSublevelEuclidean_isManifold I f a hf hreg
  let : CompactSpace (SublevelSpace f a) := isCompact_iff_compactSpace.mp hD
  refine { toFun := F ∘ (Subtype.val : SublevelSpace f a → M)
           smooth := hF.comp (contMDiff_manifoldSublevelEuclideanInclusion I f a hf hreg)
           interior_support := ?_ }
  intro x hx
  have hxF := tsupport_comp_subset_preimage F continuous_subtype_val hx
  have hxf := hFs hxF
  apply ((J).isInteriorPoint_iff_not_isBoundaryPoint x).mpr
  intro hb
  exact hxf.ne ((manifoldSublevelEuclidean_isBoundaryPoint_iff I f a hf hreg x).mp hb)

/-- The completed H¹ pairing of smooth restrictions is the actual ambient mass
plus gradient pairing. -/
theorem sublevel_smoothH1Inner_eq_ambient
    (F G : M → ℝ) (hF : ContMDiff I 𝓘(ℝ, ℝ) ∞ F)
    (hG : ContMDiff I 𝓘(ℝ, ℝ) ∞ G)
    (hFs : tsupport F ⊆ {x | f x < a}) (hGs : tsupport G ⊆ {x | f x < a}) :
    letI := manifoldSublevelEuclideanChartedSpace I f a hf hreg
    letI := manifoldSublevelEuclidean_isManifold I f a hf hreg
    letI : CompactSpace (SublevelSpace f a) := isCompact_iff_compactSpace.mp hD
    let q := sublevelMetric I g f a hf hreg
    inner ℝ
      (smoothToH1ComplDirichlet q (sublevelSmoothRestriction I f a hf hreg g hD F hF hFs))
      (smoothToH1ComplDirichlet q (sublevelSmoothRestriction I f a hf hreg g hD G hG hGs)) =
      (∫ x, F x * G x ∂riemannianVolumeMeasure I M g) +
        ∫ x, g.inner x (gradFun g F x) (gradFun g G x) ∂riemannianVolumeMeasure I M g := by
  let := manifoldSublevelEuclideanChartedSpace I f a hf hreg
  let := manifoldSublevelEuclidean_isManifold I f a hf hreg
  let : CompactSpace (SublevelSpace f a) := isCompact_iff_compactSpace.mp hD
  let q := sublevelMetric I g f a hf hreg
  let μ := riemannianVolumeMeasure I M g
  let ν := riemannianVolumeMeasure J (SublevelSpace f a) q
  have hclosed : IsClosed (sublevel f a) := isClosed_le hf.continuous continuous_const
  have hm : MeasurableEmbedding (Subtype.val : SublevelSpace f a → M) :=
    hclosed.isClosedEmbedding_subtypeVal.measurableEmbedding (mα := borel (SublevelSpace f a))
  have hmp : MeasurePreserving (Subtype.val : SublevelSpace f a → M) ν
      (μ.restrict {x | f x < a}) :=
    ⟨hm.measurable, map_riemannianVolumeMeasure_sublevelMetric_eq_restrict_lt I g f a hf hreg⟩
  have hgrad (x : SublevelSpace f a) :
      q.inner x (gradFun q (F ∘ Subtype.val) x) (gradFun q (G ∘ Subtype.val) x) =
        g.inner x.1 (gradFun g F x.1) (gradFun g G x.1) := by
    have hΦ := (contMDiff_manifoldSublevelEuclideanInclusion I f a hf hreg).mdifferentiable
      (by simp) x
    have hΦF := mfderiv_gradientFun_eq_of_pullback_inner q g Subtype.val x hΦ
      (sublevelMetric_inner I g f a hf hreg x)
      (mfderiv_manifoldSublevelEuclideanInclusion_bijective I f a hf hreg x).surjective F
      (hF.mdifferentiable (by simp) x.1)
    have hΦG := mfderiv_gradientFun_eq_of_pullback_inner q g Subtype.val x hΦ
      (sublevelMetric_inner I g f a hf hreg x)
      (mfderiv_manifoldSublevelEuclideanInclusion_bijective I f a hf hreg x).surjective G
      (hG.mdifferentiable (by simp) x.1)
    rw [sublevelMetric_inner]
    change g.inner x.1 (mfderiv J I Subtype.val x (gradientFun q (F ∘ Subtype.val) x))
      (mfderiv J I Subtype.val x (gradientFun q (G ∘ Subtype.val) x)) = _
    rw [hΦF, hΦG]
    rfl
  have hz (x : M) (hx : x ∉ {x | f x < a}) : F x = 0 := by
    by_contra hn
    exact hx (hFs (subset_tsupport F hn))
  have hgz (x : M) (hx : x ∉ {x | f x < a}) :
      g.inner x (gradFun g F x) (gradFun g G x) = 0 := by
    have hgradzero : gradFun g F x = 0 := by
      by_contra hn
      exact hx (hFs (support_gradFun_subset g F hn))
    rw [hgradzero, map_zero, zero_apply]
  dsimp only
  have hi := inner_smoothToH1ComplInterior_smoothToH1ComplInterior
    (sublevelSmoothRestriction I f a hf hreg g hD F hF hFs)
    (sublevelSmoothRestriction I f a hf hreg g hD G hG hGs)
  refine hi.trans ?_
  rw [interiorSmoothScalarH1Inner_def]
  change (∫ x : SublevelSpace f a, F x.1 * G x.1 ∂ν) +
    (∫ x : SublevelSpace f a, q.inner x (gradFun q (F ∘ Subtype.val) x)
      (gradFun q (G ∘ Subtype.val) x) ∂ν) = _
  simp_rw [hgrad]
  rw [hmp.integral_comp hm (fun x => F x * G x),
    hmp.integral_comp hm (fun x => g.inner x (gradFun g F x) (gradFun g G x)),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hz x hx, zero_mul]),
    setIntegral_eq_integral_of_forall_compl_eq_zero hgz]
end DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet

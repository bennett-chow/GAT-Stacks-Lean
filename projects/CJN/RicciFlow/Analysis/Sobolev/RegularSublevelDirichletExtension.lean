/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Topology.Manifold.RegularSublevelScalarExtension
import RicciFlow.MeasureTheory.Function.LpMeasurableEmbedding
import DifferentialGeometry.Analysis.Integration.Lp.ZeroExtension
import DifferentialGeometry.Analysis.Integration.Measure.SublevelVolume
import DifferentialGeometry.Analysis.Elliptic.WithBoundary.DirichletH1Compl
import DifferentialGeometry.Geometry.Operator.GradientPullback
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Dirichlet Sobolev zero extension between regular sublevels

For compact regular sublevels D₁ contained in the strict interior of D₂, actual
zero extension of smooth Dirichlet functions preserves the H¹ norm. Completion
gives an H¹ linear isometry with exact composition and smooth-input laws. Its
L² component agrees with direct zero extension into the ambient manifold.

The canonical sublevel construction uses the finite-dimensional `MorseModel`
and its Euclidean half-space boundary charts. The ambient metric is arbitrary
smooth Riemannian; the ambient manifold need only be sigma compact.
-/

noncomputable section
open Manifold Set Function TopologicalSpace
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open DifferentialGeometry.Topology.Morse
variable {m : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ (MorseModel (m + 1)) H)
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
variable (f : M → ℝ) (a : ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
  (hreg : ∀ x : M, f x = a → ¬ IsCriticalPointAt I f x)
local notation "J" => modelWithCornersEuclideanHalfSpace (m + 1)


open MeasureTheory
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Laplacian.WithBoundary
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace (SublevelSpace f a) := borel (SublevelSpace f a)
private local instance : BorelSpace (SublevelSpace f a) := ⟨rfl⟩

private theorem sublevel_norm_sq_eq_ambient [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (hD : IsCompact (sublevel f a)) :
    letI := manifoldSublevelEuclideanChartedSpace I f a hf hreg
    letI := manifoldSublevelEuclidean_isManifold I f a hf hreg
    letI : CompactSpace (SublevelSpace f a) := isCompact_iff_compactSpace.mp hD
    ∀ (u : SmoothScalarDirichlet (sublevelMetric I g f a hf hreg)) (F : M → ℝ),
      ContMDiff I 𝓘(ℝ, ℝ) ∞ F → tsupport F ⊆ {x | f x < a} →
      (∀ x : SublevelSpace f a, u.toFun x = F x.1) →
      ‖u‖ ^ 2 = (∫ x, F x * F x ∂riemannianVolumeMeasure I M g) +
        ∫ x, normGradSqFun g F x ∂riemannianVolumeMeasure I M g := by
  let := manifoldSublevelEuclideanChartedSpace I f a hf hreg
  let := manifoldSublevelEuclidean_isManifold I f a hf hreg
  let : CompactSpace (SublevelSpace f a) := isCompact_iff_compactSpace.mp hD
  intro u F hF hs hu
  let gs := sublevelMetric I g f a hf hreg
  let μ := riemannianVolumeMeasure I M g
  let ν := riemannianVolumeMeasure J (SublevelSpace f a) gs
  have hclosed : IsClosed (sublevel f a) := isClosed_le hf.continuous continuous_const
  have hm : MeasurableEmbedding (Subtype.val : SublevelSpace f a → M) :=
    hclosed.isClosedEmbedding_subtypeVal.measurableEmbedding (mα := borel (SublevelSpace f a))
  have hmp : MeasurePreserving (Subtype.val : SublevelSpace f a → M) ν
      (μ.restrict {x | f x < a}) :=
    ⟨hm.measurable, map_riemannianVolumeMeasure_sublevelMetric_eq_restrict_lt I g f a hf hreg⟩
  have hgrad (x : SublevelSpace f a) :
      normGradSqFun gs u.toFun x = normGradSqFun g F x.1 := by
    have heq : u.toFun = F ∘ (Subtype.val : SublevelSpace f a → M) := funext hu
    rw [heq]
    exact normGradSqFun_eq_of_pullback_inner gs g (Subtype.val : SublevelSpace f a → M) x
      ((contMDiff_manifoldSublevelEuclideanInclusion I f a hf hreg).mdifferentiable (by simp) x)
      (sublevelMetric_inner I g f a hf hreg x)
      (mfderiv_manifoldSublevelEuclideanInclusion_bijective I f a hf hreg x).surjective F
      (hF.mdifferentiable (by simp) x.1)
  have hz (x : M) (hx : x ∉ {x | f x < a}) : F x = 0 := by
    by_contra h
    exact hx (hs (subset_closure h))
  have hgz (x : M) (hx : x ∉ {x | f x < a}) : normGradSqFun g F x = 0 := by
    have hgradzero : gradFun g F x = 0 := by
      by_contra h
      exact hx (hs (support_gradFun_subset g F h))
    rw [normGradSqFun_def, hgradzero]
    simp
  rw [u.norm_sq_eq_inner_self, interiorSmoothScalarH1Inner_def]
  change (∫ x : SublevelSpace f a, u.toFun x * u.toFun x ∂ν) +
    (∫ x : SublevelSpace f a, normGradSqFun gs u.toFun x ∂ν) = _
  simp_rw [hu, hgrad]
  rw [hmp.integral_comp hm (fun x => F x * F x),
    hmp.integral_comp hm (normGradSqFun g F),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hz x hx, zero_mul]),
    setIntegral_eq_integral_of_forall_compl_eq_zero hgz]

private def smoothSublevelExtension
    (g : SmoothRiemannianMetric I M) (hD : IsCompact (sublevel f a))
    (k : M → ℝ) (b : ℝ) (hk : ContMDiff I 𝓘(ℝ, ℝ) ∞ k)
    (hregk : ∀ x : M, k x = b → ¬ IsCriticalPointAt I k x)
    (hsub : sublevel f a ⊆ {x | k x < b}) :
    letI := manifoldSublevelEuclideanChartedSpace I f a hf hreg
    letI := manifoldSublevelEuclidean_isManifold I f a hf hreg
    letI : CompactSpace (SublevelSpace f a) := isCompact_iff_compactSpace.mp hD
    letI := manifoldSublevelEuclideanChartedSpace I k b hk hregk
    letI := manifoldSublevelEuclidean_isManifold I k b hk hregk
    SmoothScalarDirichlet (sublevelMetric I g f a hf hreg) →
      SmoothScalarDirichlet (sublevelMetric I g k b hk hregk) := by
  letI := manifoldSublevelEuclideanChartedSpace I f a hf hreg
  letI := manifoldSublevelEuclidean_isManifold I f a hf hreg
  letI : CompactSpace (SublevelSpace f a) := isCompact_iff_compactSpace.mp hD
  letI := manifoldSublevelEuclideanChartedSpace I k b hk hregk
  letI := manifoldSublevelEuclidean_isManifold I k b hk hregk
  intro u
  let F := Function.extend (Subtype.val : SublevelSpace f a → M) u.toFun 0
  have hF := sublevel_zeroExtension_properties I f a hf hreg u.toFun u.smooth
    (HasCompactSupport.of_compactSpace _) u.interior_support
  refine { toFun := F ∘ (Subtype.val : SublevelSpace k b → M)
           smooth := hF.1.comp (contMDiff_manifoldSublevelEuclideanInclusion I k b hk hregk)
           interior_support := ?_ }
  intro x hx
  have hFx : x.1 ∈ tsupport F := tsupport_comp_subset_preimage F continuous_subtype_val hx
  have hxk : k x.1 < b := hsub (show f x.1 ≤ a from (hF.2.2 hFx).le)
  apply ((J).isInteriorPoint_iff_not_isBoundaryPoint x).mpr
  intro hb
  exact hxk.ne ((manifoldSublevelEuclidean_isBoundaryPoint_iff I k b hk hregk x).mp hb)

private theorem smoothSublevelExtension_norm [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (hD : IsCompact (sublevel f a))
    (k : M → ℝ) (b : ℝ) (hk : ContMDiff I 𝓘(ℝ, ℝ) ∞ k)
    (hregk : ∀ x : M, k x = b → ¬ IsCriticalPointAt I k x)
    (hK : IsCompact (sublevel k b)) (hsub : sublevel f a ⊆ {x | k x < b}) :
    letI := manifoldSublevelEuclideanChartedSpace I f a hf hreg
    letI := manifoldSublevelEuclidean_isManifold I f a hf hreg
    letI : CompactSpace (SublevelSpace f a) := isCompact_iff_compactSpace.mp hD
    letI := manifoldSublevelEuclideanChartedSpace I k b hk hregk
    letI := manifoldSublevelEuclidean_isManifold I k b hk hregk
    letI : CompactSpace (SublevelSpace k b) := isCompact_iff_compactSpace.mp hK
    ∀ u : SmoothScalarDirichlet (sublevelMetric I g f a hf hreg),
      ‖smoothSublevelExtension I f a hf hreg g hD k b hk hregk hsub u‖ = ‖u‖ := by
  let := manifoldSublevelEuclideanChartedSpace I f a hf hreg
  let := manifoldSublevelEuclidean_isManifold I f a hf hreg
  let : CompactSpace (SublevelSpace f a) := isCompact_iff_compactSpace.mp hD
  let := manifoldSublevelEuclideanChartedSpace I k b hk hregk
  let := manifoldSublevelEuclidean_isManifold I k b hk hregk
  let : CompactSpace (SublevelSpace k b) := isCompact_iff_compactSpace.mp hK
  intro u
  let v := smoothSublevelExtension I f a hf hreg g hD k b hk hregk hsub u
  let F := Function.extend (Subtype.val : SublevelSpace f a → M) u.toFun 0
  have hF := sublevel_zeroExtension_properties I f a hf hreg u.toFun u.smooth
    (HasCompactSupport.of_compactSpace _) u.interior_support
  have hs2 : tsupport F ⊆ {x | k x < b} := fun x hx =>
    hsub (show f x ≤ a from (hF.2.2 hx).le)
  have hnormu := sublevel_norm_sq_eq_ambient I f a hf hreg g hD u F hF.1 hF.2.2
    (fun x => (Subtype.val_injective.extend_apply u.toFun 0 x).symm)
  have hnormv := sublevel_norm_sq_eq_ambient I k b hk hregk g hK v F hF.1 hs2 (fun _ => rfl)
  apply (sq_eq_sq₀ (norm_nonneg v) (norm_nonneg u)).mp
  exact hnormv.trans hnormu.symm

/-- Actual zero extension of smooth Dirichlet functions is an H¹ linear isometry. -/
def sublevelDirichletSmoothExtension [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (hD : IsCompact (sublevel f a))
    (k : M → ℝ) (b : ℝ) (hk : ContMDiff I 𝓘(ℝ, ℝ) ∞ k)
    (hregk : ∀ x : M, k x = b → ¬ IsCriticalPointAt I k x)
    (hK : IsCompact (sublevel k b)) (hsub : sublevel f a ⊆ {x | k x < b}) :
    letI := manifoldSublevelEuclideanChartedSpace I f a hf hreg
    letI := manifoldSublevelEuclidean_isManifold I f a hf hreg
    letI : CompactSpace (SublevelSpace f a) := isCompact_iff_compactSpace.mp hD
    letI := manifoldSublevelEuclideanChartedSpace I k b hk hregk
    letI := manifoldSublevelEuclidean_isManifold I k b hk hregk
    letI : CompactSpace (SublevelSpace k b) := isCompact_iff_compactSpace.mp hK
    SmoothScalarDirichlet (sublevelMetric I g f a hf hreg) →ₗᵢ[ℝ]
      SmoothScalarDirichlet (sublevelMetric I g k b hk hregk) := by
  letI := manifoldSublevelEuclideanChartedSpace I f a hf hreg
  letI := manifoldSublevelEuclidean_isManifold I f a hf hreg
  letI : CompactSpace (SublevelSpace f a) := isCompact_iff_compactSpace.mp hD
  letI := manifoldSublevelEuclideanChartedSpace I k b hk hregk
  letI := manifoldSublevelEuclidean_isManifold I k b hk hregk
  letI : CompactSpace (SublevelSpace k b) := isCompact_iff_compactSpace.mp hK
  refine
    { toFun := smoothSublevelExtension I f a hf hreg g hD k b hk hregk hsub
      map_add' := ?_
      map_smul' := ?_
      norm_map' := smoothSublevelExtension_norm I f a hf hreg g hD k b hk hregk hK hsub }
  · intro u v
    apply InteriorSmoothScalar.ext
    funext x
    change Function.extend (Subtype.val : SublevelSpace f a → M) (u + v).toFun 0 x.1 =
      Function.extend (Subtype.val : SublevelSpace f a → M) u.toFun 0 x.1 +
        Function.extend (Subtype.val : SublevelSpace f a → M) v.toFun 0 x.1
    simpa only [InteriorSmoothScalar.toFun_add, Function.ExtendByZero.linearMap_apply,
      Pi.add_apply] using congrFun
        ((Function.ExtendByZero.linearMap ℝ (Subtype.val : SublevelSpace f a → M)).map_add
          u.toFun v.toFun) x.1
  · intro c u
    apply InteriorSmoothScalar.ext
    funext x
    change Function.extend (Subtype.val : SublevelSpace f a → M) (c • u).toFun 0 x.1 =
      c * Function.extend (Subtype.val : SublevelSpace f a → M) u.toFun 0 x.1
    simpa only [InteriorSmoothScalar.toFun_smul, Function.ExtendByZero.linearMap_apply,
      Pi.smul_apply, smul_eq_mul] using congrFun
        ((Function.ExtendByZero.linearMap ℝ (Subtype.val : SublevelSpace f a → M)).map_smul
          c u.toFun) x.1

/-- Zero extension between the completed Dirichlet H¹ spaces of nested regular sublevels. -/
def sublevelDirichletH1Extension [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (hD : IsCompact (sublevel f a))
    (k : M → ℝ) (b : ℝ) (hk : ContMDiff I 𝓘(ℝ, ℝ) ∞ k)
    (hregk : ∀ x : M, k x = b → ¬ IsCriticalPointAt I k x)
    (hK : IsCompact (sublevel k b)) (hsub : sublevel f a ⊆ {x | k x < b}) :
    letI := manifoldSublevelEuclideanChartedSpace I f a hf hreg
    letI := manifoldSublevelEuclidean_isManifold I f a hf hreg
    letI : CompactSpace (SublevelSpace f a) := isCompact_iff_compactSpace.mp hD
    letI := manifoldSublevelEuclideanChartedSpace I k b hk hregk
    letI := manifoldSublevelEuclidean_isManifold I k b hk hregk
    letI : CompactSpace (SublevelSpace k b) := isCompact_iff_compactSpace.mp hK
    H1ComplDirichlet (sublevelMetric I g f a hf hreg) →ₗᵢ[ℝ]
      H1ComplDirichlet (sublevelMetric I g k b hk hregk) := by
  letI := manifoldSublevelEuclideanChartedSpace I f a hf hreg
  letI := manifoldSublevelEuclidean_isManifold I f a hf hreg
  letI : CompactSpace (SublevelSpace f a) := isCompact_iff_compactSpace.mp hD
  letI := manifoldSublevelEuclideanChartedSpace I k b hk hregk
  letI := manifoldSublevelEuclidean_isManifold I k b hk hregk
  letI : CompactSpace (SublevelSpace k b) := isCompact_iff_compactSpace.mp hK
  let g₁ := sublevelMetric I g f a hf hreg
  let g₂ := sublevelMetric I g k b hk hregk
  let L := sublevelDirichletSmoothExtension I f a hf hreg g hD k b hk hregk hK hsub
  let A := (smoothToH1ComplDirichlet g₂).toLinearMap.comp L.toLinearMap
  apply A.extendOfIsometry (e := (smoothToH1ComplDirichlet g₁).toLinearMap)
    (denseRange_smoothToH1ComplDirichlet g₁)
  intro u
  change ‖smoothToH1ComplDirichlet g₂ (L u)‖ = ‖smoothToH1ComplDirichlet g₁ u‖
  rw [show ∀ (v : SmoothScalarDirichlet g₂), ‖smoothToH1ComplDirichlet g₂ v‖ = ‖v‖
      from fun v => UniformSpace.Completion.norm_coe v,
    show ‖smoothToH1ComplDirichlet g₁ u‖ = ‖u‖ from UniformSpace.Completion.norm_coe u]
  exact L.norm_map u

/-- Completed zero extension agrees with the smooth zero extension on smooth inputs. -/
theorem sublevelDirichletH1Extension_smooth [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (hD : IsCompact (sublevel f a))
    (k : M → ℝ) (b : ℝ) (hk : ContMDiff I 𝓘(ℝ, ℝ) ∞ k)
    (hregk : ∀ x : M, k x = b → ¬ IsCriticalPointAt I k x)
    (hK : IsCompact (sublevel k b)) (hsub : sublevel f a ⊆ {x | k x < b}) :
    letI := manifoldSublevelEuclideanChartedSpace I f a hf hreg
    letI := manifoldSublevelEuclidean_isManifold I f a hf hreg
    letI : CompactSpace (SublevelSpace f a) := isCompact_iff_compactSpace.mp hD
    letI := manifoldSublevelEuclideanChartedSpace I k b hk hregk
    letI := manifoldSublevelEuclidean_isManifold I k b hk hregk
    letI : CompactSpace (SublevelSpace k b) := isCompact_iff_compactSpace.mp hK
    ∀ u : SmoothScalarDirichlet (sublevelMetric I g f a hf hreg),
      sublevelDirichletH1Extension I f a hf hreg g hD k b hk hregk hK hsub
        (smoothToH1ComplDirichlet (sublevelMetric I g f a hf hreg) u) =
      smoothToH1ComplDirichlet (sublevelMetric I g k b hk hregk)
        (sublevelDirichletSmoothExtension I f a hf hreg g hD k b hk hregk hK hsub u) := by
  let := manifoldSublevelEuclideanChartedSpace I f a hf hreg
  let := manifoldSublevelEuclidean_isManifold I f a hf hreg
  let : CompactSpace (SublevelSpace f a) := isCompact_iff_compactSpace.mp hD
  let := manifoldSublevelEuclideanChartedSpace I k b hk hregk
  let := manifoldSublevelEuclidean_isManifold I k b hk hregk
  let : CompactSpace (SublevelSpace k b) := isCompact_iff_compactSpace.mp hK
  intro u
  let g₁ := sublevelMetric I g f a hf hreg
  let g₂ := sublevelMetric I g k b hk hregk
  let L := sublevelDirichletSmoothExtension I f a hf hreg g hD k b hk hregk hK hsub
  refine LinearMap.extendOfIsometry_eq
    ((smoothToH1ComplDirichlet g₂).toLinearMap.comp L.toLinearMap)
    (e := (smoothToH1ComplDirichlet g₁).toLinearMap)
    (denseRange_smoothToH1ComplDirichlet g₁) ?_ u
  intro v
  change ‖smoothToH1ComplDirichlet g₂ (L v)‖ = ‖smoothToH1ComplDirichlet g₁ v‖
  exact (UniformSpace.Completion.norm_coe (L v)).trans
    ((L.norm_map v).trans (UniformSpace.Completion.norm_coe v).symm)

private theorem extend_subtype_restrict_eq {A : Type*} (s : Set A) (F : A → ℝ)
    (hF : ∀ x, x ∉ s → F x = 0) :
    Function.extend (Subtype.val : s → A) (F ∘ Subtype.val) 0 = F := by
  funext x
  by_cases hx : x ∈ s
  · exact Subtype.val_injective.extend_apply (F ∘ Subtype.val) 0 (⟨x, hx⟩ : s)
  · have hn : ¬∃ y : s, y.1 = x := by rintro ⟨y, rfl⟩; exact hx y.2
    rw [Function.extend_apply' (f := Subtype.val) (F ∘ Subtype.val) (0 : A → ℝ) x hn]
    exact (hF x hx).symm

/-- Zero extensions through three nested regular domains compose exactly. -/
theorem sublevelDirichletH1Extension_comp [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (hD : IsCompact (sublevel f a))
    (k : M → ℝ) (b : ℝ) (hk : ContMDiff I 𝓘(ℝ, ℝ) ∞ k)
    (hregk : ∀ x : M, k x = b → ¬ IsCriticalPointAt I k x)
    (hK : IsCompact (sublevel k b)) (hsub : sublevel f a ⊆ {x | k x < b})
    (l : M → ℝ) (c : ℝ) (hl : ContMDiff I 𝓘(ℝ, ℝ) ∞ l)
    (hregl : ∀ x : M, l x = c → ¬ IsCriticalPointAt I l x)
    (hL : IsCompact (sublevel l c)) (hsub' : sublevel k b ⊆ {x | l x < c}) :
    letI := manifoldSublevelEuclideanChartedSpace I f a hf hreg
    letI := manifoldSublevelEuclidean_isManifold I f a hf hreg
    letI : CompactSpace (SublevelSpace f a) := isCompact_iff_compactSpace.mp hD
    letI := manifoldSublevelEuclideanChartedSpace I k b hk hregk
    letI := manifoldSublevelEuclidean_isManifold I k b hk hregk
    letI : CompactSpace (SublevelSpace k b) := isCompact_iff_compactSpace.mp hK
    letI := manifoldSublevelEuclideanChartedSpace I l c hl hregl
    letI := manifoldSublevelEuclidean_isManifold I l c hl hregl
    letI : CompactSpace (SublevelSpace l c) := isCompact_iff_compactSpace.mp hL
    ∀ u : H1ComplDirichlet (sublevelMetric I g f a hf hreg),
      sublevelDirichletH1Extension I k b hk hregk g hK l c hl hregl hL hsub'
        (sublevelDirichletH1Extension I f a hf hreg g hD k b hk hregk hK hsub u) =
      sublevelDirichletH1Extension I f a hf hreg g hD l c hl hregl hL
        (fun x hx => hsub' (show k x ≤ b from (hsub hx).le)) u := by
  let := manifoldSublevelEuclideanChartedSpace I f a hf hreg
  let := manifoldSublevelEuclidean_isManifold I f a hf hreg
  let : CompactSpace (SublevelSpace f a) := isCompact_iff_compactSpace.mp hD
  let := manifoldSublevelEuclideanChartedSpace I k b hk hregk
  let := manifoldSublevelEuclidean_isManifold I k b hk hregk
  let : CompactSpace (SublevelSpace k b) := isCompact_iff_compactSpace.mp hK
  let := manifoldSublevelEuclideanChartedSpace I l c hl hregl
  let := manifoldSublevelEuclidean_isManifold I l c hl hregl
  let : CompactSpace (SublevelSpace l c) := isCompact_iff_compactSpace.mp hL
  let T₁₂ := sublevelDirichletH1Extension I f a hf hreg g hD k b hk hregk hK hsub
  let T₂₃ := sublevelDirichletH1Extension I k b hk hregk g hK l c hl hregl hL hsub'
  let T₁₃ := sublevelDirichletH1Extension I f a hf hreg g hD l c hl hregl hL
    (fun x hx => hsub' (show k x ≤ b from (hsub hx).le))
  intro u
  apply (denseRange_smoothToH1ComplDirichlet (sublevelMetric I g f a hf hreg)).induction_on u
    (p := fun u => T₂₃ (T₁₂ u) = T₁₃ u)
    (isClosed_eq (T₂₃.continuous.comp T₁₂.continuous) T₁₃.continuous)
  intro v
  dsimp only [T₁₂, T₂₃, T₁₃]
  rw [sublevelDirichletH1Extension_smooth, sublevelDirichletH1Extension_smooth]
  refine Eq.trans ?_ (sublevelDirichletH1Extension_smooth I f a hf hreg g hD l c hl hregl hL
    (fun x hx => hsub' (show k x ≤ b from (hsub hx).le)) v).symm
  congr 1
  apply InteriorSmoothScalar.ext
  funext x
  let F := Function.extend (Subtype.val : SublevelSpace f a → M) v.toFun 0
  change Function.extend (Subtype.val : SublevelSpace k b → M) (F ∘ Subtype.val) 0 x.1 = F x.1
  apply congrFun (extend_subtype_restrict_eq (sublevel k b) F _) x.1
  intro y hy
  have hF := sublevel_zeroExtension_properties I f a hf hreg v.toFun v.smooth
    (HasCompactSupport.of_compactSpace _) v.interior_support
  by_contra h
  exact hy (show k y ≤ b from (hsub (show f y ≤ a from (hF.2.2 (subset_closure h)).le)).le)

/-- Isometric L² zero extension from a regular sublevel to the ambient manifold. -/
def sublevelL2ZeroExtend [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) :
    letI := manifoldSublevelEuclideanChartedSpace I f a hf hreg
    letI := manifoldSublevelEuclidean_isManifold I f a hf hreg
    letI : SigmaCompactSpace (SublevelSpace f a) :=
      (isClosed_le hf.continuous continuous_const).sigmaCompactSpace
    Lp ℝ 2 (riemannianVolumeMeasure J (SublevelSpace f a) (sublevelMetric I g f a hf hreg)) →ₗᵢ[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure I M g) := by
  letI := manifoldSublevelEuclideanChartedSpace I f a hf hreg
  letI := manifoldSublevelEuclidean_isManifold I f a hf hreg
  letI : SigmaCompactSpace (SublevelSpace f a) :=
    (isClosed_le hf.continuous continuous_const).sigmaCompactSpace
  let μ := riemannianVolumeMeasure I M g
  let ν := riemannianVolumeMeasure J (SublevelSpace f a) (sublevelMetric I g f a hf hreg)
  have hclosed : IsClosed (sublevel f a) := isClosed_le hf.continuous continuous_const
  have he : MeasurableEmbedding (Subtype.val : SublevelSpace f a → M) :=
    hclosed.isClosedEmbedding_subtypeVal.measurableEmbedding (mα := borel (SublevelSpace f a))
  have hmp : MeasurePreserving (Subtype.val : SublevelSpace f a → M) ν
      (μ.restrict {x | f x < a}) :=
    ⟨he.measurable, map_riemannianVolumeMeasure_sublevelMetric_eq_restrict_lt I g f a hf hreg⟩
  exact (Lp.zeroExtendₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2)
    (isOpen_lt hf.continuous continuous_const).measurableSet).comp
      (he.lpEquiv (𝕜 := ℝ) (E := ℝ) (p := 2) hmp).symm.toLinearIsometry

/-- Ambient L² zero extension realizes pointwise zero extension on smooth Dirichlet inputs. -/
theorem sublevelL2ZeroExtend_smooth [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (hD : IsCompact (sublevel f a)) :
    letI := manifoldSublevelEuclideanChartedSpace I f a hf hreg
    letI := manifoldSublevelEuclidean_isManifold I f a hf hreg
    letI : CompactSpace (SublevelSpace f a) := isCompact_iff_compactSpace.mp hD
    ∀ u : SmoothScalarDirichlet (sublevelMetric I g f a hf hreg),
      (sublevelL2ZeroExtend I f a hf hreg g
        (smoothToLpDirichlet (sublevelMetric I g f a hf hreg) u) : M → ℝ)
        =ᵐ[riemannianVolumeMeasure I M g]
          Function.extend (Subtype.val : SublevelSpace f a → M) u.toFun 0 := by
  let := manifoldSublevelEuclideanChartedSpace I f a hf hreg
  let := manifoldSublevelEuclidean_isManifold I f a hf hreg
  let : CompactSpace (SublevelSpace f a) := isCompact_iff_compactSpace.mp hD
  intro u
  let μ := riemannianVolumeMeasure I M g
  let ν := riemannianVolumeMeasure J (SublevelSpace f a) (sublevelMetric I g f a hf hreg)
  have hclosed : IsClosed (sublevel f a) := isClosed_le hf.continuous continuous_const
  have he : MeasurableEmbedding (Subtype.val : SublevelSpace f a → M) :=
    hclosed.isClosedEmbedding_subtypeVal.measurableEmbedding (mα := borel (SublevelSpace f a))
  have hmp : MeasurePreserving (Subtype.val : SublevelSpace f a → M) ν
      (μ.restrict {x | f x < a}) :=
    ⟨he.measurable, map_riemannianVolumeMeasure_sublevelMetric_eq_restrict_lt I g f a hf hreg⟩
  let e := he.lpEquiv (𝕜 := ℝ) (E := ℝ) (p := 2) hmp
  let uLp := smoothToLpDirichlet (sublevelMetric I g f a hf hreg) u
  let F := Function.extend (Subtype.val : SublevelSpace f a → M) u.toFun (0 : M → ℝ)
  have hF := sublevel_zeroExtension_properties I f a hf hreg u.toFun u.smooth
    (HasCompactSupport.of_compactSpace _) u.interior_support
  have hstrict : MeasurableSet {x | f x < a} :=
    (isOpen_lt hf.continuous continuous_const).measurableSet
  have hco := he.coeFn_lpEquiv (𝕜 := ℝ) hmp (e.symm uLp)
  change (e (e.symm uLp) : SublevelSpace f a → ℝ) =ᵐ[ν]
    (e.symm uLp : M → ℝ) ∘ Subtype.val at hco
  rw [e.apply_symm_apply] at hco
  have hu : (uLp : SublevelSpace f a → ℝ) =ᵐ[ν] u.toFun := MemLp.coeFn_toLp u.memLp_two
  have hcomp : ∀ᵐ x : SublevelSpace f a ∂ν, e.symm uLp x.1 = F x.1 := by
    filter_upwards [hco, hu] with x hx hux
    exact hx.symm.trans (hux.trans (Subtype.val_injective.extend_apply u.toFun 0 x).symm)
  have hres : (e.symm uLp : M → ℝ) =ᵐ[μ.restrict {x | f x < a}] F := by
    have hmap : (e.symm uLp : M → ℝ) =ᵐ[Measure.map Subtype.val ν] F :=
      he.ae_map_iff.mpr hcomp
    simpa only [hmp.map_eq] using hmap
  have ha := (ae_restrict_iff' hstrict).mp hres
  change (Lp.zeroExtend hstrict (e.symm uLp) : M → ℝ) =ᵐ[μ] F
  filter_upwards [Lp.coeFn_zeroExtend hstrict (e.symm uLp), ha] with x hx hax
  rw [hx]
  by_cases hxs : f x < a
  · rw [Set.indicator_of_mem (s := {x | f x < a}) hxs, hax hxs]
  · rw [Set.indicator_of_notMem (s := {x | f x < a}) hxs]
    apply Eq.symm
    by_contra hn
    exact hxs (hF.2.2 (subset_closure hn))

/-- The H¹ extension commutes with the actual ambient L² zero-extension maps. -/
theorem sublevelDirichletH1Extension_L2_compat [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (hD : IsCompact (sublevel f a))
    (k : M → ℝ) (b : ℝ) (hk : ContMDiff I 𝓘(ℝ, ℝ) ∞ k)
    (hregk : ∀ x : M, k x = b → ¬ IsCriticalPointAt I k x)
    (hK : IsCompact (sublevel k b)) (hsub : sublevel f a ⊆ {x | k x < b}) :
    letI := manifoldSublevelEuclideanChartedSpace I f a hf hreg
    letI := manifoldSublevelEuclidean_isManifold I f a hf hreg
    letI : CompactSpace (SublevelSpace f a) := isCompact_iff_compactSpace.mp hD
    letI := manifoldSublevelEuclideanChartedSpace I k b hk hregk
    letI := manifoldSublevelEuclidean_isManifold I k b hk hregk
    letI : CompactSpace (SublevelSpace k b) := isCompact_iff_compactSpace.mp hK
    ∀ u : H1ComplDirichlet (sublevelMetric I g f a hf hreg),
      sublevelL2ZeroExtend I k b hk hregk g
        (H1ComplDirichletToLp (sublevelMetric I g k b hk hregk)
          (sublevelDirichletH1Extension I f a hf hreg g hD k b hk hregk hK hsub u)) =
      sublevelL2ZeroExtend I f a hf hreg g
        (H1ComplDirichletToLp (sublevelMetric I g f a hf hreg) u) := by
  let := manifoldSublevelEuclideanChartedSpace I f a hf hreg
  let := manifoldSublevelEuclidean_isManifold I f a hf hreg
  let : CompactSpace (SublevelSpace f a) := isCompact_iff_compactSpace.mp hD
  let := manifoldSublevelEuclideanChartedSpace I k b hk hregk
  let := manifoldSublevelEuclidean_isManifold I k b hk hregk
  let : CompactSpace (SublevelSpace k b) := isCompact_iff_compactSpace.mp hK
  let T := sublevelDirichletH1Extension I f a hf hreg g hD k b hk hregk hK hsub
  let E₁ := sublevelL2ZeroExtend I f a hf hreg g
  let E₂ := sublevelL2ZeroExtend I k b hk hregk g
  let A₁ := H1ComplDirichletToLp (sublevelMetric I g f a hf hreg)
  let A₂ := H1ComplDirichletToLp (sublevelMetric I g k b hk hregk)
  intro u
  apply (denseRange_smoothToH1ComplDirichlet (sublevelMetric I g f a hf hreg)).induction_on u
    (p := fun u => E₂ (A₂ (T u)) = E₁ (A₁ u))
    (isClosed_eq (E₂.continuous.comp (A₂.continuous.comp T.continuous))
      (E₁.continuous.comp A₁.continuous))
  intro v
  dsimp only [T, E₁, E₂, A₁, A₂]
  rw [sublevelDirichletH1Extension_smooth]
  simp only [H1ComplDirichletToLp_smoothToH1ComplDirichlet]
  apply Lp.ext
  let v₂ := sublevelDirichletSmoothExtension I f a hf hreg g hD k b hk hregk hK hsub v
  have he₂ := sublevelL2ZeroExtend_smooth I k b hk hregk g hK v₂
  have he₁ := sublevelL2ZeroExtend_smooth I f a hf hreg g hD v
  let F := Function.extend (Subtype.val : SublevelSpace f a → M) v.toFun (0 : M → ℝ)
  have hglobal : Function.extend (Subtype.val : SublevelSpace k b → M) v₂.toFun 0 = F := by
    change Function.extend (Subtype.val : SublevelSpace k b → M) (F ∘ Subtype.val) 0 = F
    apply extend_subtype_restrict_eq
    intro x hx
    have hF := sublevel_zeroExtension_properties I f a hf hreg v.toFun v.smooth
      (HasCompactSupport.of_compactSpace _) v.interior_support
    by_contra h
    exact hx (show k x ≤ b from (hsub (show f x ≤ a from (hF.2.2 (subset_closure h)).le)).le)
  rw [hglobal] at he₂
  exact he₂.trans he₁.symm

/-- On smooth inputs, the extension is the pointwise zero extension along the smaller inclusion. -/
theorem sublevelDirichletSmoothExtension_apply [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (hD : IsCompact (sublevel f a))
    (k : M → ℝ) (b : ℝ) (hk : ContMDiff I 𝓘(ℝ, ℝ) ∞ k)
    (hregk : ∀ x : M, k x = b → ¬ IsCriticalPointAt I k x)
    (hK : IsCompact (sublevel k b)) (hsub : sublevel f a ⊆ {x | k x < b}) :
    letI := manifoldSublevelEuclideanChartedSpace I f a hf hreg
    letI := manifoldSublevelEuclidean_isManifold I f a hf hreg
    letI : CompactSpace (SublevelSpace f a) := isCompact_iff_compactSpace.mp hD
    letI := manifoldSublevelEuclideanChartedSpace I k b hk hregk
    letI := manifoldSublevelEuclidean_isManifold I k b hk hregk
    letI : CompactSpace (SublevelSpace k b) := isCompact_iff_compactSpace.mp hK
    ∀ (u : SmoothScalarDirichlet (sublevelMetric I g f a hf hreg))
      (x : SublevelSpace k b),
      (sublevelDirichletSmoothExtension I f a hf hreg g hD k b hk hregk hK hsub u).toFun x =
        Function.extend (Subtype.val : SublevelSpace f a → M) u.toFun 0 x.1 := by
  let := manifoldSublevelEuclideanChartedSpace I f a hf hreg
  let := manifoldSublevelEuclidean_isManifold I f a hf hreg
  let : CompactSpace (SublevelSpace f a) := isCompact_iff_compactSpace.mp hD
  let := manifoldSublevelEuclideanChartedSpace I k b hk hregk
  let := manifoldSublevelEuclidean_isManifold I k b hk hregk
  let : CompactSpace (SublevelSpace k b) := isCompact_iff_compactSpace.mp hK
  intro u x
  rfl

/-- Completed Dirichlet zero extension preserves the L² pairing separately from the H¹ pairing. -/
theorem sublevelDirichletH1Extension_L2_inner [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (hD : IsCompact (sublevel f a))
    (k : M → ℝ) (b : ℝ) (hk : ContMDiff I 𝓘(ℝ, ℝ) ∞ k)
    (hregk : ∀ x : M, k x = b → ¬ IsCriticalPointAt I k x)
    (hK : IsCompact (sublevel k b)) (hsub : sublevel f a ⊆ {x | k x < b}) :
    letI := manifoldSublevelEuclideanChartedSpace I f a hf hreg
    letI := manifoldSublevelEuclidean_isManifold I f a hf hreg
    letI : CompactSpace (SublevelSpace f a) := isCompact_iff_compactSpace.mp hD
    letI := manifoldSublevelEuclideanChartedSpace I k b hk hregk
    letI := manifoldSublevelEuclidean_isManifold I k b hk hregk
    letI : CompactSpace (SublevelSpace k b) := isCompact_iff_compactSpace.mp hK
    ∀ (u v : H1ComplDirichlet (sublevelMetric I g f a hf hreg)),
      let T := sublevelDirichletH1Extension I f a hf hreg g hD k b hk hregk hK hsub
      inner ℝ (H1ComplDirichletToLp (sublevelMetric I g k b hk hregk) (T u))
        (H1ComplDirichletToLp (sublevelMetric I g k b hk hregk) (T v)) =
      inner ℝ (H1ComplDirichletToLp (sublevelMetric I g f a hf hreg) u)
        (H1ComplDirichletToLp (sublevelMetric I g f a hf hreg) v) := by
  let := manifoldSublevelEuclideanChartedSpace I f a hf hreg
  let := manifoldSublevelEuclidean_isManifold I f a hf hreg
  let : CompactSpace (SublevelSpace f a) := isCompact_iff_compactSpace.mp hD
  let := manifoldSublevelEuclideanChartedSpace I k b hk hregk
  let := manifoldSublevelEuclidean_isManifold I k b hk hregk
  let : CompactSpace (SublevelSpace k b) := isCompact_iff_compactSpace.mp hK
  intro u v T
  let E₁ := sublevelL2ZeroExtend I f a hf hreg g
  let E₂ := sublevelL2ZeroExtend I k b hk hregk g
  let A₁ := H1ComplDirichletToLp (sublevelMetric I g f a hf hreg)
  let A₂ := H1ComplDirichletToLp (sublevelMetric I g k b hk hregk)
  change inner ℝ (A₂ (T u)) (A₂ (T v)) = inner ℝ (A₁ u) (A₁ v)
  rw [← E₂.inner_map_map]
  have hcompat := sublevelDirichletH1Extension_L2_compat I f a hf hreg g hD
    k b hk hregk hK hsub
  change ∀ w, E₂ (A₂ (T w)) = E₁ (A₁ w) at hcompat
  rw [hcompat u, hcompat v, E₁.inner_map_map]

end DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet

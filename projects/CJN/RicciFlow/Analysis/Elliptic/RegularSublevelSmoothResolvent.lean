/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Sobolev.RegularSublevelSmoothEnergy
import RicciFlow.Analysis.Elliptic.RegularSublevelResolvent
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Green.Identities

/-!
# The actual resolvent equation for smooth compact test functions

Ambient Green's identity and the exact H¹ restriction pairing identify the
unit-parameter Dirichlet resolvent of `F - Δ F` with the restriction of `F`.
Zero extension then gives equality in the actual ambient L² space. The supplied
L² representatives are explicitly tied almost everywhere to these functions.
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
open DifferentialGeometry.Integral.DivergenceTheorem

/-- Smooth restriction solves the actual variational unit-resolvent equation
with ambient forcing `F - Δ F`. -/
theorem sublevelSmoothRestriction_eq_resolvent
    (F : M → ℝ) (hF : ContMDiff I 𝓘(ℝ, ℝ) ∞ F)
    (hFs : tsupport F ⊆ {x | f x < a})
    (Z : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hZ : (Z : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => F x - ΔG g ⟨F, hF⟩ x)) :
    letI := manifoldSublevelEuclideanChartedSpace I f a hf hreg
    letI := manifoldSublevelEuclidean_isManifold I f a hf hreg
    letI : CompactSpace (SublevelSpace f a) := isCompact_iff_compactSpace.mp hD
    let q := sublevelMetric I g f a hf hreg
    smoothToH1ComplDirichlet q (sublevelSmoothRestriction I f a hf hreg g hD F hF hFs) =
      weightedResolventDirichlet q 1 zero_lt_one
        ((sublevelL2ZeroExtend I f a hf hreg g).toContinuousLinearMap.adjoint Z) := by
  let := manifoldSublevelEuclideanChartedSpace I f a hf hreg
  let := manifoldSublevelEuclidean_isManifold I f a hf hreg
  let : CompactSpace (SublevelSpace f a) := isCompact_iff_compactSpace.mp hD
  let q := sublevelMetric I g f a hf hreg
  let E := sublevelL2ZeroExtend I f a hf hreg g
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let u := sublevelSmoothRestriction I f a hf hreg g hD F hF hFs
  have hFc : HasCompactSupport F := hD.of_isClosed_subset (isClosed_tsupport F)
    (fun x hx => show f x ≤ a from (hFs hx).le)
  apply (denseRange_smoothToH1ComplDirichlet q).eq_of_inner_right ℝ
  intro v
  let V := Function.extend (Subtype.val : SublevelSpace f a → M) v.toFun 0
  have hV := sublevel_zeroExtension_properties I f a hf hreg v.toFun v.smooth
    (HasCompactSupport.of_compactSpace _) v.interior_support
  change ContMDiff I 𝓘(ℝ, ℝ) ∞ V ∧ HasCompactSupport V ∧ tsupport V ⊆ {x | f x < a} at hV
  have hv : sublevelSmoothRestriction I f a hf hreg g hD V hV.1 hV.2.2 = v := by
    apply InteriorSmoothScalar.ext
    funext x
    exact Subtype.val_injective.extend_apply v.toFun 0 x
  have hi := sublevel_smoothH1Inner_eq_ambient I f a hf hreg g hD
    V F hV.1 hF hV.2.2 hFs
  dsimp only at hi
  rw [hv] at hi
  have hgreen := green_first_integral_inner_grad_eq_neg_integral_smul_laplacian g hV.1 hF hFc
  change (∫ x, g.inner x (gradFun g V x) (gradFun g F x) ∂μ) =
    -∫ x, V x * ΔG g ⟨F, hF⟩ x ∂μ at hgreen
  have hVF : Integrable (fun x => V x * F x) μ :=
    (hV.1.continuous.mul hF.continuous).integrable_of_hasCompactSupport hV.2.1.mul_right
  have hVD : Integrable (fun x => V x * ΔG g ⟨F, hF⟩ x) μ :=
    (hV.1.continuous.mul (Δ_g_contMDiff g ⟨F, hF⟩).continuous).integrable_of_hasCompactSupport
      hV.2.1.mul_right
  have hpair : inner ℝ (E (smoothToLpDirichlet q v)) Z =
      ∫ x, V x * (F x - ΔG g ⟨F, hF⟩ x) ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [sublevelL2ZeroExtend_smooth I f a hf hreg g hD v, hZ] with x hx hz
    change E (smoothToLpDirichlet q v) x = V x at hx
    rw [hx, hz]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  have hsol := weightedResolventDirichlet_bilin_eq q 1 zero_lt_one
    (E.toContinuousLinearMap.adjoint Z) (smoothToH1ComplDirichlet q v)
  simp only [dirichletResolventBilin_apply, one_mul, sub_self, zero_mul, add_zero,
    H1ComplDirichletToLp_smoothToH1ComplDirichlet] at hsol
  rw [E.toContinuousLinearMap.adjoint_inner_right] at hsol
  change inner ℝ (smoothToH1ComplDirichlet q v) (smoothToH1ComplDirichlet q u) =
    inner ℝ (smoothToH1ComplDirichlet q v)
      (weightedResolventDirichlet q 1 zero_lt_one (E.toContinuousLinearMap.adjoint Z))
  calc
    _ = (∫ x, V x * F x ∂μ) +
        ∫ x, g.inner x (gradFun g V x) (gradFun g F x) ∂μ := hi
    _ = ∫ x, V x * (F x - ΔG g ⟨F, hF⟩ x) ∂μ := by
      rw [hgreen, ← sub_eq_add_neg, ← integral_sub hVF hVD]
      apply integral_congr_ae
      exact Eventually.of_forall (fun x => by ring)
    _ = inner ℝ (E (smoothToLpDirichlet q v)) Z := hpair.symm
    _ = _ := hsol.symm.trans (real_inner_comm _ _)

/-- A domain containing the smooth test support has exact ambient resolvent value `F`. -/
theorem sublevelAmbientResolvent_smooth
    (F : M → ℝ) (hF : ContMDiff I 𝓘(ℝ, ℝ) ∞ F)
    (hFs : tsupport F ⊆ {x | f x < a})
    (U Z : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hU : (U : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g] F)
    (hZ : (Z : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => F x - ΔG g ⟨F, hF⟩ x)) :
    sublevelAmbientResolvent I f a hf hreg g hD 1 zero_lt_one Z = U := by
  let := manifoldSublevelEuclideanChartedSpace I f a hf hreg
  let := manifoldSublevelEuclidean_isManifold I f a hf hreg
  let : CompactSpace (SublevelSpace f a) := isCompact_iff_compactSpace.mp hD
  let q := sublevelMetric I g f a hf hreg
  let E := sublevelL2ZeroExtend I f a hf hreg g
  let u := sublevelSmoothRestriction I f a hf hreg g hD F hF hFs
  have h := sublevelSmoothRestriction_eq_resolvent I f a hf hreg g hD F hF hFs Z hZ
  change smoothToH1ComplDirichlet q u =
    weightedResolventDirichlet q 1 zero_lt_one (E.toContinuousLinearMap.adjoint Z) at h
  change E (H1ComplDirichletToLp q
    (weightedResolventDirichlet q 1 zero_lt_one (E.toContinuousLinearMap.adjoint Z))) = U
  rw [← h, H1ComplDirichletToLp_smoothToH1ComplDirichlet]
  have hext : Function.extend (Subtype.val : SublevelSpace f a → M) u.toFun 0 = F := by
    funext x
    by_cases hx : f x ≤ a
    · exact Subtype.val_injective.extend_apply u.toFun 0 (⟨x, hx⟩ : SublevelSpace f a)
    · have hn : ¬∃ y : SublevelSpace f a, y.1 = x := by rintro ⟨y, rfl⟩; exact hx y.2
      rw [Function.extend_apply' (f := Subtype.val) u.toFun (0 : M → ℝ) x hn]
      apply Eq.symm
      by_contra hh
      exact hx (hFs (subset_tsupport F hh)).le
  apply Lp.ext
  exact (sublevelL2ZeroExtend_smooth I f a hf hreg g hD u).trans
    (hext ▸ hU.symm)

end DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet

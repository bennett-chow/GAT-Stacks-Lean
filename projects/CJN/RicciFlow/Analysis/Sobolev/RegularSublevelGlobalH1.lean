/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Sobolev.RegularSublevelSmoothEnergy
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.TensorH1GradientPairing
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.NoncompactTensorH1Norm
import DifferentialGeometry.Analysis.Integration.L2.SmoothSections.ScalarComposition

/-!
# Isometric zero extension into the global scalar H¹ completion

Actual smooth zero extension from a compact regular sublevel preserves the
canonical H¹ norm. Extension by completion gives a linear isometry into the
ambient rank-zero tensor H¹ space. Its scalar L² component is exactly the
previously constructed ambient zero-extension map.
-/
noncomputable section
open Manifold Set Function TopologicalSpace Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open DifferentialGeometry.Topology.Morse
open _root_.MeasureTheory
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.L2
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Laplacian.WithBoundary
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Tensor0SBundle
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

def sublevelSmoothGlobalH1 :
    letI := manifoldSublevelEuclideanChartedSpace I f a hf hreg
    letI := manifoldSublevelEuclidean_isManifold I f a hf hreg
    letI : CompactSpace (SublevelSpace f a) := isCompact_iff_compactSpace.mp hD
    SmoothScalarDirichlet (sublevelMetric I g f a hf hreg) → SmoothCcTensorH1 g 0 0 := by
  let := manifoldSublevelEuclideanChartedSpace I f a hf hreg
  let := manifoldSublevelEuclidean_isManifold I f a hf hreg
  let : CompactSpace (SublevelSpace f a) := isCompact_iff_compactSpace.mp hD
  intro u
  let F := Function.extend (Subtype.val : SublevelSpace f a → M) u.toFun 0
  have hF := sublevel_zeroExtension_properties I f a hf hreg u.toFun u.smooth
    (HasCompactSupport.of_compactSpace _) u.interior_support
  exact ⟨SmoothCcTensor.ofScalar g ⟨⟨F, hF.1⟩, hF.2.1⟩⟩

omit [SigmaCompactSpace M] in
theorem sublevelSmoothGlobalH1_scalar :
    letI := manifoldSublevelEuclideanChartedSpace I f a hf hreg
    letI := manifoldSublevelEuclidean_isManifold I f a hf hreg
    letI : CompactSpace (SublevelSpace f a) := isCompact_iff_compactSpace.mp hD
    ∀ u : SmoothScalarDirichlet (sublevelMetric I g f a hf hreg),
      TensorRSField.scalar0 (sublevelSmoothGlobalH1 I f a hf hreg g hD u).toCcTensor.toSection =
        Function.extend (Subtype.val : SublevelSpace f a → M) u.toFun 0 := by
  let := manifoldSublevelEuclideanChartedSpace I f a hf hreg
  let := manifoldSublevelEuclidean_isManifold I f a hf hreg
  let : CompactSpace (SublevelSpace f a) := isCompact_iff_compactSpace.mp hD
  intro u
  exact SmoothCcTensor.scalar0_ofScalar g _

theorem sublevelSmoothGlobalH1_norm :
    letI := manifoldSublevelEuclideanChartedSpace I f a hf hreg
    letI := manifoldSublevelEuclidean_isManifold I f a hf hreg
    letI : CompactSpace (SublevelSpace f a) := isCompact_iff_compactSpace.mp hD
    ∀ u : SmoothScalarDirichlet (sublevelMetric I g f a hf hreg),
      ‖sublevelSmoothGlobalH1 I f a hf hreg g hD u‖ = ‖u‖ := by
  let := manifoldSublevelEuclideanChartedSpace I f a hf hreg
  let := manifoldSublevelEuclidean_isManifold I f a hf hreg
  let : CompactSpace (SublevelSpace f a) := isCompact_iff_compactSpace.mp hD
  intro u
  let q := sublevelMetric I g f a hf hreg
  let F := Function.extend (Subtype.val : SublevelSpace f a → M) u.toFun 0
  let S := sublevelSmoothGlobalH1 I f a hf hreg g hD u
  have hF := sublevel_zeroExtension_properties I f a hf hreg u.toFun u.smooth
    (HasCompactSupport.of_compactSpace _) u.interior_support
  have hu : sublevelSmoothRestriction I f a hf hreg g hD F hF.1 hF.2.2 = u := by
    apply InteriorSmoothScalar.ext
    funext x
    exact Subtype.val_injective.extend_apply u.toFun 0 x
  have hp := sublevel_smoothH1Inner_eq_ambient I f a hf hreg g hD
    F F hF.1 hF.1 hF.2.2 hF.2.2
  dsimp only at hp
  rw [hu, real_inner_self_eq_norm_sq] at hp
  change ‖(u : UniformSpace.Completion (SmoothScalarDirichlet q))‖ ^ 2 = _ at hp
  rw [UniformSpace.Completion.norm_coe] at hp
  have hnorm := DifferentialGeometry.Analysis.Spectral.smooth_cc_tensor_h1_norm_sq_eq_covariant_jet
    g 0 0 S.toCcTensor
  change ‖S‖ ^ 2 = _ at hnorm
  rw [← real_inner_self_eq_norm_sq S.toCcTensor,
    ← real_inner_self_eq_norm_sq (covGrad g 0 0 S.toCcTensor),
    SmoothCcTensor.inner_eq_integral_scalar0_mul, scalar_covGrad_inner_eq_gradient_pairing] at hnorm
  have hscalar : TensorRSField.scalar0 S.toCcTensor.toSection = F :=
    sublevelSmoothGlobalH1_scalar I f a hf hreg g hD u
  rw [hscalar] at hnorm
  nlinarith [norm_nonneg S, norm_nonneg u]

def sublevelSmoothGlobalH1Isometry :
    letI := manifoldSublevelEuclideanChartedSpace I f a hf hreg
    letI := manifoldSublevelEuclidean_isManifold I f a hf hreg
    letI : CompactSpace (SublevelSpace f a) := isCompact_iff_compactSpace.mp hD
    SmoothScalarDirichlet (sublevelMetric I g f a hf hreg) →ₗᵢ[ℝ] SmoothCcTensorH1 g 0 0 := by
  let := manifoldSublevelEuclideanChartedSpace I f a hf hreg
  let := manifoldSublevelEuclidean_isManifold I f a hf hreg
  let : CompactSpace (SublevelSpace f a) := isCompact_iff_compactSpace.mp hD
  refine { toFun := sublevelSmoothGlobalH1 I f a hf hreg g hD
           norm_map' := sublevelSmoothGlobalH1_norm I f a hf hreg g hD
           map_add' := ?_
           map_smul' := ?_ }
  · intro u v
    apply SmoothCcTensorH1.ext
    apply SmoothCcTensor.ext_scalar0
    rw [sublevelSmoothGlobalH1_scalar, SmoothCcTensorH1.toCcTensor_add,
      SmoothCcTensor.toSection_add, TensorRSField.scalar0_add,
      sublevelSmoothGlobalH1_scalar, sublevelSmoothGlobalH1_scalar]
    exact (Function.ExtendByZero.linearMap ℝ (Subtype.val : SublevelSpace f a → M)).map_add
      u.toFun v.toFun
  · intro c u
    apply SmoothCcTensorH1.ext
    apply SmoothCcTensor.ext_scalar0
    rw [sublevelSmoothGlobalH1_scalar, SmoothCcTensorH1.toCcTensor_smul,
      SmoothCcTensor.toSection_smul, TensorRSField.scalar0_smul,
      sublevelSmoothGlobalH1_scalar]
    exact (Function.ExtendByZero.linearMap ℝ (Subtype.val : SublevelSpace f a → M)).map_smul
      c u.toFun

def sublevelDirichletGlobalH1 :
    letI := manifoldSublevelEuclideanChartedSpace I f a hf hreg
    letI := manifoldSublevelEuclidean_isManifold I f a hf hreg
    letI : CompactSpace (SublevelSpace f a) := isCompact_iff_compactSpace.mp hD
    H1ComplDirichlet (sublevelMetric I g f a hf hreg) →ₗᵢ[ℝ] TensorH1Compl g 0 0 := by
  let := manifoldSublevelEuclideanChartedSpace I f a hf hreg
  let := manifoldSublevelEuclidean_isManifold I f a hf hreg
  let : CompactSpace (SublevelSpace f a) := isCompact_iff_compactSpace.mp hD
  let q := sublevelMetric I g f a hf hreg
  let L := sublevelSmoothGlobalH1Isometry I f a hf hreg g hD
  let A := (smoothToTensorH1Compl g 0 0).toLinearMap.comp L.toLinearMap
  apply A.extendOfIsometry (e := (smoothToH1ComplDirichlet q).toLinearMap)
    (denseRange_smoothToH1ComplDirichlet q)
  intro u
  change ‖smoothToTensorH1Compl g 0 0 (L u)‖ = ‖smoothToH1ComplDirichlet q u‖
  exact (UniformSpace.Completion.norm_coe (L u)).trans
    ((L.norm_map u).trans (UniformSpace.Completion.norm_coe u).symm)

theorem sublevelDirichletGlobalH1_smooth :
    letI := manifoldSublevelEuclideanChartedSpace I f a hf hreg
    letI := manifoldSublevelEuclidean_isManifold I f a hf hreg
    letI : CompactSpace (SublevelSpace f a) := isCompact_iff_compactSpace.mp hD
    ∀ u : SmoothScalarDirichlet (sublevelMetric I g f a hf hreg),
      sublevelDirichletGlobalH1 I f a hf hreg g hD
        (smoothToH1ComplDirichlet (sublevelMetric I g f a hf hreg) u) =
      smoothToTensorH1Compl g 0 0 (sublevelSmoothGlobalH1 I f a hf hreg g hD u) := by
  let := manifoldSublevelEuclideanChartedSpace I f a hf hreg
  let := manifoldSublevelEuclidean_isManifold I f a hf hreg
  let : CompactSpace (SublevelSpace f a) := isCompact_iff_compactSpace.mp hD
  intro u
  let q := sublevelMetric I g f a hf hreg
  let L := sublevelSmoothGlobalH1Isometry I f a hf hreg g hD
  refine LinearMap.extendOfIsometry_eq
    ((smoothToTensorH1Compl g 0 0).toLinearMap.comp L.toLinearMap)
    (e := (smoothToH1ComplDirichlet q).toLinearMap)
    (denseRange_smoothToH1ComplDirichlet q) ?_ u
  intro v
  change ‖smoothToTensorH1Compl g 0 0 (L v)‖ = ‖smoothToH1ComplDirichlet q v‖
  exact (UniformSpace.Completion.norm_coe (L v)).trans
    ((L.norm_map v).trans (UniformSpace.Completion.norm_coe v).symm)

theorem sublevelDirichletGlobalH1_scalarLp :
    letI := manifoldSublevelEuclideanChartedSpace I f a hf hreg
    letI := manifoldSublevelEuclidean_isManifold I f a hf hreg
    letI : CompactSpace (SublevelSpace f a) := isCompact_iff_compactSpace.mp hD
    ∀ u : H1ComplDirichlet (sublevelMetric I g f a hf hreg),
      tensorH1ScalarLpNoncompact g (sublevelDirichletGlobalH1 I f a hf hreg g hD u) =
      sublevelL2ZeroExtend I f a hf hreg g
        (H1ComplDirichletToLp (sublevelMetric I g f a hf hreg) u) := by
  let := manifoldSublevelEuclideanChartedSpace I f a hf hreg
  let := manifoldSublevelEuclidean_isManifold I f a hf hreg
  let : CompactSpace (SublevelSpace f a) := isCompact_iff_compactSpace.mp hD
  let q := sublevelMetric I g f a hf hreg
  apply isClosed_property (denseRange_smoothToH1ComplDirichlet q)
    (isClosed_eq ((tensorH1ScalarLpNoncompact g).continuous.comp
      (sublevelDirichletGlobalH1 I f a hf hreg g hD).continuous)
      ((sublevelL2ZeroExtend I f a hf hreg g).continuous.comp
        (H1ComplDirichletToLp q).continuous))
  intro u
  dsimp only [Function.comp_apply]
  refine (congrArg (tensorH1ScalarLpNoncompact g)
    (sublevelDirichletGlobalH1_smooth I f a hf hreg g hD u)).trans ?_
  rw [tensorH1ScalarLpNoncompact_smooth]
  have hu : H1ComplDirichletToLp q (smoothToH1ComplDirichlet q u) = smoothToLpDirichlet q u :=
    H1ComplDirichletToLp_smoothToH1ComplDirichlet q u
  rw [hu]
  apply Lp.ext
  filter_upwards [MemLp.coeFn_toLp (SmoothCcTensor.memLp_scalar0 g
    (sublevelSmoothGlobalH1 I f a hf hreg g hD u).toCcTensor 2),
    sublevelL2ZeroExtend_smooth I f a hf hreg g hD u] with x hx hy
  exact hx.trans ((congrFun (sublevelSmoothGlobalH1_scalar I f a hf hreg g hD u) x).trans
    hy.symm)

end DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet

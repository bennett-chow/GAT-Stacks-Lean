/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeExactPairRate
import RicciFlow.Analysis.Sobolev.MovingVectorSecondOrder
import DifferentialGeometry.Analysis.Calculus.CompactSupportSection

/-! # Spatial transfer for differential transport on an open regular manifold -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

open DifferentialGeometry.Integral.DivergenceTheorem

open DifferentialGeometry.Geometry.Connection

/-- The integrated skew rough Laplacian uses only a compact scalar cutoff.
No bound or support condition is imposed on the two fields. -/
def nativeVectorGreenContract (g : SmoothRiemannianMetric I M) : Prop :=
  ∀ (χ : C^∞⟮I, M; ℝ⟯), HasCompactSupport χ →
    ∀ U V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯,
    let μ := riemannianVolumeMeasure I M g
    let L := rawBundleConnLap g (LeviCivita g)
    let F := fun x => χ x * (g.inner x (L U x) (V x) - g.inner x (U x) (L V x)) +
      (ΔG g χ x * g.inner x (U x) (V x) +
        2 * g.inner x ((LeviCivita g).toFun U x (gradFun g χ x)) (V x))
    Integrable F μ ∧ (∫ x, F x ∂μ) = 0

open DifferentialGeometry.TensorMetric CovariantDerivative
open private roughField rough_value rough_support from
  RicciFlow.Analysis.Sobolev.VectorAdjointCompactGenerator
open private vector_rough_reconstruction from RicciFlow.Analysis.Sobolev.MovingVectorSecondOrder

private abbrev Core := compactlySupportedSmoothTangentSections (I := I) (M := M)

omit [SigmaCompactSpace M] in
private lemma field_value (g : SmoothRiemannianMetric I M)
    (U : Core (I := I) (M := M)) (x : M) :
    (roughField g U).val x = -rawBundleConnLap g (LeviCivita g) U.val x := by
  rw [rough_value]
  exact congrArg Neg.neg (vector_rough_reconstruction g U.val x)

private lemma core_symmetry (g : SmoothRiemannianMetric I M)
    (U V : Core (I := I) (M := M)) :
    ⟪compactVectorToL2 g (roughField g U), compactVectorToL2 g V⟫_ℝ =
      ⟪compactVectorToL2 g U, compactVectorToL2 g (roughField g V)⟫_ℝ := by
  obtain ⟨hu, heu⟩ := vectorWeakConnectionLaplacian_core g (compactTangentTensorEquiv g U)
  obtain ⟨hv, hev⟩ := vectorWeakConnectionLaplacian_core g (compactTangentTensorEquiv g V)
  have he := vectorWeakConnectionLaplacian_symmetric g ⟨_, hu⟩ ⟨_, hv⟩
  rw [heu, hev] at he
  rw [roughField, roughField, compactVectorToL2_reconstruct, compactVectorToL2_reconstruct]
  exact he

private lemma core_green (g : SmoothRiemannianMetric I M)
    (U V : Core (I := I) (M := M)) :
    let μ := riemannianVolumeMeasure I M g
    let F := fun x => g.inner x (U.val x) ((roughField g V).val x) -
      g.inner x ((roughField g U).val x) (V.val x)
    Integrable F μ ∧ (∫ x, F x ∂μ) = 0 := by
  intro μ F
  have hi (A B : Core (I := I) (M := M)) :
      Integrable (fun x => g.inner x (A.val x) (B.val x)) μ :=
    integrable_vectorCore_mass g (compactlySupportedSmoothTangentSections I M).subtype
      compactlySupportedSmoothTangentSections_support A B
  refine ⟨(hi U _).sub (hi _ V), ?_⟩
  dsimp only [F, μ]
  rw [integral_sub (hi U _) (hi _ V), ← inner_compactVectorToL2,
    ← inner_compactVectorToL2, core_symmetry, sub_self]

omit [SigmaCompactSpace M] [I.Boundaryless] in
private lemma local_rough (g : SmoothRiemannianMetric I M)
    (U V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (x : M) (h : ∀ᶠ y in 𝓝 x, U y = V y) :
    rawBundleConnLap g (LeviCivita g) U x = rawBundleConnLap g (LeviCivita g) V x := by
  let D := LeviCivita g
  let : ContMDiffCovariantDerivative D ∞ :=
    leviCivitaConnectionOfMetric_contMDiffCovariantDerivative g
  have hd (y : M) (hy : ∀ᶠ z in 𝓝 y, U z = V z) : D U y = D V y :=
    D.isCovariantDerivativeOnUniv.congr_of_eventuallyEq U.mdifferentiableAt
      V.mdifferentiableAt univ_mem hy
  rw [rawBundleConnLap_def, rawBundleConnLap_def]
  apply Finset.sum_congr rfl
  intro i _
  have : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
  let B := smoothOrthoFrame g x i
  have hb : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% B) := smoothOrthoFrame_smooth g x i
  have he : ∀ᶠ y in 𝓝 x, covApply D B U y = covApply D B V y := by
    filter_upwards [eventually_eventually_nhds.mpr h] with y hy
    exact congrArg (fun A => A (B y)) (hd y hy)
  have he' : D (covApply D B U) x = D (covApply D B V) x :=
    D.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (covApply_mdifferentiableAt (cov := D) hb (by simpa using U.contMDiff))
      (covApply_mdifferentiableAt (cov := D) hb (by simpa using V.contMDiff)) univ_mem he
  change D (covApply D B U) x (B x) - D U x (D B x (B x)) =
    D (covApply D B V) x (B x) - D V x (D B x (B x))
  rw [hd x h, he']

private lemma green_one_compact (g : SmoothRiemannianMetric I M)
    (A : Core (I := I) (M := M))
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    let μ := riemannianVolumeMeasure I M g
    let L := rawBundleConnLap g (LeviCivita g)
    let F := fun x => g.inner x (L A.val x) (V x) - g.inner x (A.val x) (L V x)
    Integrable F μ ∧ (∫ x, F x ∂μ) = 0 := by
  intro μ L F
  obtain ⟨B, hb, he⟩ := V.exists_compactly_supported_eq_nhdsSet
    (compactlySupportedSmoothTangentSections_support A)
  let C : Core (I := I) (M := M) := ⟨B, hb⟩
  have hF : F = fun x => g.inner x (A.val x) ((roughField g C).val x) -
      g.inner x ((roughField g A).val x) (C.val x) := by
    funext x
    have hl : L A.val x = -(roughField g A).val x := by
      rw [field_value, neg_neg]
    dsimp only [F]
    rw [hl]
    by_cases hx : x ∈ tsupport (A.val : ∀ y, TangentSpace I y)
    · have hn : ∀ᶠ y in 𝓝 x, C.val y = V y := (nhds_le_nhdsSet hx) he
      rw [field_value g C, local_rough g C.val V x hn, hn.self_of_nhds]
      dsimp only [L]
      simp only [map_neg, neg_apply]
      ring
    · have ha : A.val x = 0 := image_eq_zero_of_notMem_tsupport hx
      have hr : (roughField g A).val x = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hx (rough_support g A h))
      simp only [ha, hr, neg_zero, map_zero, zero_apply]
  rw [hF]
  exact core_green g A C

omit [FiniteDimensional ℝ E] [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] in
private lemma compact_product (χ : C^∞⟮I, M; ℝ⟯) (hχ : HasCompactSupport χ)
    (U : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ∃ A : Core (I := I) (M := M), ∀ x, A.val x = χ x • U x := by
  let X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨fun x => χ x • U x, χ.contMDiff.smul_section U.contMDiff⟩
  have hX : HasCompactSupport (X : ∀ x, TangentSpace I x) := by
    apply hχ.of_isClosed_subset isClosed_closure
    apply closure_mono
    intro x hx hzero
    apply hx
    change χ x • U x = 0
    rw [show χ x = 0 from hzero, zero_smul]
  exact ⟨⟨X, hX⟩, fun _ => rfl⟩

omit [SigmaCompactSpace M] in
private lemma green_point (g : SmoothRiemannianMetric I M)
    (χ : C^∞⟮I, M; ℝ⟯) (U V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (x : M) :
    let L := rawBundleConnLap g (LeviCivita g)
    g.inner x (L (fun y => χ y • U y) x) (V x) - g.inner x (χ x • U x) (L V x) =
      χ x * (g.inner x (L U x) (V x) - g.inner x (U x) (L V x)) +
        (ΔG g χ x * g.inner x (U x) (V x) +
          2 * g.inner x ((LeviCivita g).toFun U x (gradFun g χ x)) (V x)) := by
  have he : laplacian (LeviCivita g) g χ x = ΔG g χ x := laplacian_levi_eq g χ.contMDiff x
  have hg : gradientFun g χ x = gradFun g χ x := rfl
  dsimp only
  rw [tangent_rough_product g χ χ.contMDiff U x, he, hg]
  simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul]
  ring

/-- The second field is replaced only near the compact support of the first test. -/
theorem native_vector_green (g : SmoothRiemannianMetric I M) : nativeVectorGreenContract g := by
  intro χ hχ U V μ L F
  obtain ⟨A, ha⟩ := compact_product χ hχ U
  have he : (fun x => g.inner x (L A.val x) (V x) - g.inner x (A.val x) (L V x)) = F := by
    rw [show (A.val : ∀ x, TangentSpace I x) = fun y => χ y • U y from funext ha]
    exact funext (green_point g χ U V)
  rw [← he]
  exact green_one_compact g A V

end DifferentialGeometry.PDE.RicciFlow
end

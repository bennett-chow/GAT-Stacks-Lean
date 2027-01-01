/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bundle.Section.FiniteDecomposition
import RicciFlow.Geometry.Operator.FiniteRegularity
import DifferentialGeometry.Geometry.Metric.SmoothLipschitz
import DifferentialGeometry.Analysis.Sobolev.Intrinsic.Lipschitz.Basic
import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification

/-! # Divergence and Green identities at finite regularity

On a compact boundaryless manifold the actual divergence of a C1 vector field
integrates to zero. A finite decomposition into smooth fields with C1 scalar
coefficients reduces this to the pinned Lipschitz integration-by-parts theorem.
The actual first Green identity needs C1 and C2 inputs, respectively; the
symmetric second identity needs C2 inputs. No mixed or higher derivatives occur.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory
open scoped Manifold ContDiff Topology BigOperators
namespace DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [T2Space M] [CompactSpace M] [I.Boundaryless] in
private theorem divergence_sum_c1 {ι : Type*} (g : SmoothRiemannianMetric I M)
    (Z : ι → Cₛ^1⟮I; E, (TangentSpace I : M → Type _)⟯) (S : Finset ι) (x : M) :
    divergence (LeviCivita g) (fun y => ∑ i ∈ S, Z i y) x =
      ∑ i ∈ S, divergence (LeviCivita g) (Z i) x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact divergence_zero _ _
  | @insert i S hi ih =>
    have hsum : ContMDiff I I.tangent 1
        (fun y => (⟨y, ∑ j ∈ S, Z j y⟩ : TangentBundle I M)) :=
      ContMDiff.sum_section (fun j _ => (Z j).contMDiff)
    simp only [Finset.sum_insert hi]
    change divergence (LeviCivita g) ((Z i : ∀ y, TangentSpace I y) +
      fun y => ∑ j ∈ S, Z j y) x = _
    rw [divergence_add _ inferInstance
      ((Z i).contMDiff.mdifferentiable one_ne_zero x)
      (hsum.mdifferentiable one_ne_zero x), ih]

theorem integrable_and_integral_divergence_eq_zero_of_contMDiff_one
    (g : SmoothRiemannianMetric I M) {X : ∀ x, TangentSpace I x}
    (hX : ContMDiff I I.tangent 1 (fun x => (⟨x, X x⟩ : TangentBundle I M))) :
    Integrable (divergence (LeviCivita g) X) (riemannianVolumeMeasure (I := I) (M := M) g) ∧
      ∫ x, divergence (LeviCivita g) X x ∂riemannianVolumeMeasure (I := I) (M := M) g = 0 := by
  classical
  let : IsLocallyFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
    riemannianVolumeMeasure_isLocallyFiniteMeasure (I := I) (M := M) g
  obtain ⟨n, a, Y, heq⟩ :=
    DifferentialGeometry.VectorBundle.exists_smooth_section_decomposition_of_contMDiff_one
      (⟨X, hX⟩ : Cₛ^1⟮I; E, (TangentSpace I : M → Type _)⟯)
  let Z : Fin n → Cₛ^1⟮I; E, (TangentSpace I : M → Type _)⟯ := fun i =>
    ⟨fun x => a i x • Y i x,
      (a i).contMDiff.smul_section ((Y i).contMDiff.of_le (by decide))⟩
  have hdecomp : divergence (LeviCivita g) X =
      fun x => ∑ i, divergence (LeviCivita g) (Z i) x := by
    have heq' : X = fun x => ∑ i, Z i x := funext heq
    rw [heq']
    exact funext (divergence_sum_c1 g Z Finset.univ)
  have hZi (i : Fin n) :
      Integrable (divergence (LeviCivita g) (Z i)) (riemannianVolumeMeasure (I := I) (M := M) g) ∧
      ∫ x, divergence (LeviCivita g) (Z i) x ∂riemannianVolumeMeasure (I := I) (M := M) g = 0 := by
    obtain ⟨L, -, hL⟩ := DifferentialGeometry.Geometry.exists_riemannian_lipschitz_of_contMDiff
      g (a i).contMDiff
    obtain ⟨hact, hibp⟩ :=
      integrable_tangentSectionAction_and_integral_eq_neg_integral_smul_divergence_of_lipschitz
        g (Y i) (HasCompactSupport.of_compactSpace _) hL
    have hprod : Integrable (fun x => a i x * divergenceG g (Y i) x)
        (riemannianVolumeMeasure (I := I) (M := M) g) :=
      Continuous.integrable_of_hasCompactSupport
        ((a i).contMDiff.continuous.mul (divergence_g_contMDiff g (Y i)).continuous)
        (HasCompactSupport.of_compactSpace _)
    have hz : divergence (LeviCivita g) (Z i) = fun x =>
        a i x * divergenceG g (Y i) x + tangentSectionAction (Y i) (a i) x := by
      funext x
      change divergence (LeviCivita g) ((a i : M → ℝ) • (Y i : ∀ y, TangentSpace I y)) x = _
      rw [divergence_smul _ inferInstance ((a i).contMDiff.mdifferentiable one_ne_zero x)
        ((Y i).contMDiff.mdifferentiable (by decide) x)]
      have hd : divergence (LeviCivita g) (Y i) x = divergenceG g (Y i) x :=
        divergence_levi_eq g (Y i) x
      rw [hd]
      rfl
    rw [hz]
    refine ⟨hprod.add hact, ?_⟩
    rw [integral_add hprod hact, hibp, add_neg_cancel]
  rw [hdecomp]
  refine ⟨integrable_finsetSum _ (fun i _ => (hZi i).1), ?_⟩
  rw [integral_finsetSum _ (fun i _ => (hZi i).1)]
  exact Finset.sum_eq_zero (fun i _ => (hZi i).2)
end DifferentialGeometry.Integral.DivergenceTheorem

namespace DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem green_first_of_contMDiff_one_two
    (g : SmoothRiemannianMetric I M) {f h : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 1 f) (hh : ContMDiff I 𝓘(ℝ) 2 h) :
    Integrable (fun x => g.inner x (gradientFun g f x) (gradientFun g h x))
        (riemannianVolumeMeasure (I := I) (M := M) g) ∧
      ∫ x, g.inner x (gradientFun g f x) (gradientFun g h x)
          ∂riemannianVolumeMeasure (I := I) (M := M) g =
        -∫ x, f x * laplacian (LeviCivita g) g h x
          ∂riemannianVolumeMeasure (I := I) (M := M) g := by
  let : IsLocallyFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
    riemannianVolumeMeasure_isLocallyFiniteMeasure (I := I) (M := M) g
  have hgrad : ContMDiff I I.tangent 1
      (fun x => (⟨x, gradientFun g h x⟩ : TangentBundle I M)) :=
    fun x => gradientFun_contMDiffAt_one g (hh x)
  obtain ⟨hD, hzero⟩ := integrable_and_integral_divergence_eq_zero_of_contMDiff_one g
    (hf.smul_section hgrad)
  have hP : Integrable (fun x => f x * laplacian (LeviCivita g) g h x)
      (riemannianVolumeMeasure (I := I) (M := M) g) :=
    (hf.continuous.mul (laplacian_continuous_of_contMDiff_two g hh)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have heq (x : M) : divergence (LeviCivita g) (f • gradientFun g h) x =
      f x * laplacian (LeviCivita g) g h x +
      g.inner x (gradientFun g f x) (gradientFun g h x) :=
    divergence_smul_gradientFun_pair _ g (hf.mdifferentiable one_ne_zero x)
      (hgrad.mdifferentiable one_ne_zero x)
  have heq' : (fun x => g.inner x (gradientFun g f x) (gradientFun g h x)) =
      fun x => divergence (LeviCivita g) (f • gradientFun g h) x -
        f x * laplacian (LeviCivita g) g h x := by
    funext x; rw [heq x]; ring
  rw [heq']
  refine ⟨hD.sub hP, ?_⟩
  rw [integral_sub hD hP, hzero, zero_sub]

theorem green_second_of_contMDiff_two
    (g : SmoothRiemannianMetric I M) {f h : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hh : ContMDiff I 𝓘(ℝ) 2 h) :
    ∫ x, f x * laplacian (LeviCivita g) g h x
        ∂riemannianVolumeMeasure (I := I) (M := M) g =
      ∫ x, h x * laplacian (LeviCivita g) g f x
        ∂riemannianVolumeMeasure (I := I) (M := M) g := by
  have h₁ := (green_first_of_contMDiff_one_two g (hf.of_le (by decide)) hh).2
  have h₂ := (green_first_of_contMDiff_one_two g (hh.of_le (by decide)) hf).2
  have hs : (fun x => g.inner x (gradientFun g f x) (gradientFun g h x)) =
      (fun x => g.inner x (gradientFun g h x) (gradientFun g f x)) :=
    funext (fun x => g.symm x _ _)
  rw [hs] at h₁
  exact neg_injective (h₁.symm.trans h₂)

theorem integral_laplacian_eq_zero_of_contMDiff_two
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 2 f) :
    ∫ x, laplacian (LeviCivita g) g f x
      ∂riemannianVolumeMeasure (I := I) (M := M) g = 0 :=
  (integrable_and_integral_divergence_eq_zero_of_contMDiff_one g
    (fun x => gradientFun_contMDiffAt_one g (hf x))).2
end DifferentialGeometry.Integral.DivergenceTheorem

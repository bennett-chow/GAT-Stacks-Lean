/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Integration.GreenCompactTest
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Manifold.SmoothLocalExtension
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import DifferentialGeometry.Geometry.Operator.LaplacianRegularity

/-! Compact-test Green identities for functions smooth only on the working open
set. A smooth germ extension is constructed near the actual compact test support.
Both original integrands are proved integrable; no global extension is assumed. -/

noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Elliptic
open DifferentialGeometry Geometry.Operator Geometry.Connection Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Compact-test Green identity for a function smooth only on an open domain.
The original gradient pairing and forcing product are genuinely integrable;
a global smooth representative is constructed near the test support. -/
theorem local_green_identity (g : SmoothRiemannianMetric I M)
    {U : Set M} (hU : IsOpen U) {u ψ : M → ℝ}
    (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u U)
    (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ U) :
    Integrable (fun x => g.inner x (gradFun g u x) (gradFun g ψ x))
      (riemannianVolumeMeasure I M g) ∧
    Integrable (fun x => ψ x * laplacian (LeviCivita g) g u x)
      (riemannianVolumeMeasure I M g) ∧
    (∫ x, g.inner x (gradFun g u x) (gradFun g ψ x) ∂riemannianVolumeMeasure I M g) =
      -∫ x, ψ x * laplacian (LeviCivita g) g u x ∂riemannianVolumeMeasure I M g := by
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  obtain ⟨F, hF, hFu⟩ := exists_contMDiff_eq_near_closed_of_contMDiffOn
    (isClosed_tsupport ψ) hU hs hu
  have hFgrad (x : M) (hx : x ∈ tsupport ψ) : gradFun g F x = gradFun g u x := by
    simp only [gradFun_def]
    rw [(hFu x hx).mfderiv_eq]
    rfl
  have hFlap (x : M) (hx : x ∈ tsupport ψ) :
      laplacian (LeviCivita g) g F x = laplacian (LeviCivita g) g u x :=
    laplacian_congr_of_eventuallyEq (LeviCivita g) g hF.contMDiffAt
      (hu.contMDiffAt (hU.mem_nhds (hs hx))) (hFu x hx)
  have hzero (x : M) (hx : x ∉ tsupport ψ) : gradFun g ψ x = 0 := by
    by_contra hne
    exact hx (support_gradFun_subset g ψ hne)
  have hpair : (fun x => g.inner x (gradFun g F x) (gradFun g ψ x)) =
      fun x => g.inner x (gradFun g u x) (gradFun g ψ x) := by
    funext x
    by_cases hx : x ∈ tsupport ψ
    · rw [hFgrad x hx]
    · simp only [hzero x hx, map_zero]
  have hforcing : (fun x => ψ x * laplacian (LeviCivita g) g F x) =
      fun x => ψ x * laplacian (LeviCivita g) g u x := by
    funext x
    by_cases hx : x ∈ tsupport ψ
    · rw [hFlap x hx]
    · simp only [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  have hpairc : HasCompactSupport
      (fun x => g.inner x (gradFun g F x) (gradFun g ψ x)) := by
    apply HasCompactSupport.of_support_subset_isCompact hc
    intro x hx
    by_contra hnot
    exact hx (by simp only [hzero x hnot, map_zero])
  have hpaircont : Continuous (fun x => g.inner x (gradFun g F x) (gradFun g ψ x)) :=
    (contMDiff_g_inner_of_smooth_sections g (gradG g ⟨F, hF⟩) (gradG g ⟨ψ, hψ⟩)).continuous
  have hi : Integrable (fun x => g.inner x (gradFun g F x) (gradFun g ψ x)) μ :=
    hpaircont.integrable_of_hasCompactSupport hpairc
  have hj : Integrable (fun x => ψ x * laplacian (LeviCivita g) g F x) μ :=
    (hψ.continuous.mul (contMDiff_laplacian_leviCivita g hF).continuous)
      |>.integrable_of_hasCompactSupport hc.mul_right
  refine ⟨by simpa only [hpair] using hi, by simpa only [hforcing] using hj, ?_⟩
  rw [← hpair, ← hforcing]
  simpa only [laplacian_levi_eq g hF] using
    integral_inner_gradFun_eq_neg_integral_test_laplacian g hF hψ hc

/-- The actual local constant-Poisson equation determines every compact-test
gradient pairing, without assuming global smoothness of the Poisson solution. -/
theorem local_poisson_test_identity (g : SmoothRiemannianMetric I M)
    {U : Set M} (hU : IsOpen U) {u ψ : M → ℝ}
    (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u U)
    (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ U) {c : ℝ}
    (hΔ : ∀ x ∈ U, laplacian (LeviCivita g) g u x = c) :
    Integrable (fun x => g.inner x (gradFun g u x) (gradFun g ψ x))
      (riemannianVolumeMeasure I M g) ∧
    (∫ x, g.inner x (gradFun g u x) (gradFun g ψ x) ∂riemannianVolumeMeasure I M g) =
      -c * ∫ x, ψ x ∂riemannianVolumeMeasure I M g := by
  obtain ⟨hi, _, hid⟩ := local_green_identity g hU hu hψ hc hs
  have hforcing : (fun x => ψ x * laplacian (LeviCivita g) g u x) = fun x => ψ x * c := by
    funext x
    by_cases hx : x ∈ tsupport ψ
    · rw [hΔ x (hs hx)]
    · simp only [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  rw [hforcing, integral_mul_const] at hid
  refine ⟨hi, ?_⟩
  simpa only [neg_mul, mul_comm] using hid

end RicciFlow.Analysis.Elliptic

/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.PoissonComposition
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.SpecialFunctions.Plateau
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.LogHarmonic
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Manifold.SmoothLocalExtension

/-! Actual smooth cutoffs from a continuous Poisson profile with buffered transition levels. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Geometry.Riemannian Geometry.Riemannian.VolumeComparison Analysis
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M]

/-- A continuous original Poisson profile and geometric buffers around its
transition levels construct an actual smooth compact cutoff with uniform bounds.
Annular solvability and the required barriers are separate input obligations. -/
theorem exists_smooth_cutoff_of_buffered_poisson
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    {U K S : Set M} (hU : IsOpen U) (hK : IsCompact K)
    {k : M → ℝ} (hkc : Continuous k) (hk : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ k U)
    {a b R q δ : ℝ} (hab : a < b) (hR : 0 < R) (hq : 0 ≤ q) (hδ : 0 ≤ δ)
    (hbound : ∀ x ∈ U, k x ∈ Icc (0 : ℝ) 1)
    (hPoisson : ∀ x ∈ U, laplacian (LeviCivita g) g k x = δ)
    (hRic : ricciBoundedBelowOn g U
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    (hbuffer : ∀ x, a ≤ k x → k x ≤ b → riemannianBallOf g x (4 * R) ⊆ U)
    (houter : ∀ x ∉ K, k x ≤ a) (hinner : ∀ x ∈ S, b ≤ k x) :
    let D := CutoffProfile.derivBound
    let G := 4 * chengYauEnergyConstant (Module.finrank ℝ E) * (R⁻¹ ^ 2 + q ^ 2)
    ∃ η : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ η ∧
      tsupport η ⊆ K ∧ (∀ x, η x ∈ Icc (0 : ℝ) 1) ∧ EqOn η (fun _ => 1) S ∧
      (∀ x, normGradSqFun g η x ≤ (D / (b - a)) ^ 2 * G) ∧
      (∀ x, |laplacian (LeviCivita g) g η x| ≤
        (D / (b - a)) * δ + (D / (b - a) ^ 2) * G) := by
  obtain ⟨ψ, hψ, hψ01, hψzero, hψone, hψd, hψdd⟩ :=
    exists_smooth_plateau_with_derivative_bounds hab
  let η := fun x => ψ (k x)
  have hzero {x : M} (hx : k x < a) : η =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    filter_upwards [(isOpen_lt hkc continuous_const).mem_nhds hx] with z hz
    exact hψzero (k z) hz.le
  have hone {x : M} (hx : b < k x) : η =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
    filter_upwards [(isOpen_lt continuous_const hkc).mem_nhds hx] with z hz
    exact hψone (k z) hz.le
  have hcenter (x : M) : x ∈ riemannianBallOf g x (4 * R) := by
    change riemannianEDistOf g x x < ENNReal.ofReal (4 * R)
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  have hη : ContMDiff I 𝓘(ℝ, ℝ) ∞ η := by
    intro x
    by_cases hx0 : k x < a
    · exact contMDiffAt_const.congr_of_eventuallyEq (hzero hx0)
    by_cases hx1 : b < k x
    · exact contMDiffAt_const.congr_of_eventuallyEq (hone hx1)
    have hxU := hbuffer x (not_lt.mp hx0) (not_lt.mp hx1) (hcenter x)
    exact hψ.contMDiff.contMDiffAt.comp x (hk.contMDiffAt (hU.mem_nhds hxU))
  have hsupp : tsupport η ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra hxK
    exact hx (hψzero (k x) (houter x hxK))
  let D := CutoffProfile.derivBound
  let G := 4 * chengYauEnergyConstant (Module.finrank ℝ E) * (R⁻¹ ^ 2 + q ^ 2)
  have hD : 0 ≤ D := CutoffProfile.derivBound_nonneg
  have hd : 0 < b - a := sub_pos.mpr hab
  have hG : 0 ≤ G := by
    have hc := (chengYauEnergyConstant_pos (NeZero.pos (Module.finrank ℝ E))).le
    dsimp only [G]
    positivity
  have hconstant (x : M) (c : ℝ) (heq : η =ᶠ[𝓝 x] (fun _ => c)) :
      normGradSqFun g η x = 0 ∧ laplacian (LeviCivita g) g η x = 0 := by
    have hgrad : gradFun g η x = 0 := by
      rw [← gradient_eq_gradFun]
      apply gradientFun_eq_zero_of_mfderiv_eq_zero
      rw [heq.mfderiv_eq, mfderiv_const]
      simp
    refine ⟨?_, ?_⟩
    · rw [normGradSqFun_def, hgrad, map_zero]
    · rw [laplacian_congr_of_eventuallyEq (LeviCivita g) g hη.contMDiffAt
        contMDiffAt_const heq, laplacian_const]
  have hest (x : M) : normGradSqFun g η x ≤ (D / (b - a)) ^ 2 * G ∧
      |laplacian (LeviCivita g) g η x| ≤ (D / (b - a)) * δ + (D / (b - a) ^ 2) * G := by
    by_cases hx0 : k x < a
    · obtain ⟨h1, h2⟩ := hconstant x 0 (hzero hx0)
      rw [h1, h2, abs_zero]
      constructor <;> positivity
    by_cases hx1 : b < k x
    · obtain ⟨h1, h2⟩ := hconstant x 1 (hone hx1)
      rw [h1, h2, abs_zero]
      constructor <;> positivity
    have hsub := hbuffer x (not_lt.mp hx0) (not_lt.mp hx1)
    have hxball : x ∈ riemannianClosedBallOf g x R := by
      change riemannianEDistOf g x x ≤ ENNReal.ofReal R
      rw [riemannianEDistOf_self]
      exact bot_le
    exact gradient_laplacian_comp_bounds_of_bounded_poisson g hg x hR hq hδ
      (hk.mono hsub) (fun z hz => hbound z (hsub hz))
      (fun z hz => hPoisson z (hsub hz)) (fun z hz => hRic z (hsub hz)) hxball hψ
      (hψd (k x)) (hψdd (k x))
  exact ⟨η, hη, hsupp, fun x => hψ01 (k x), fun x hx => hψone (k x) (hinner x hx),
    fun x => (hest x).1, fun x => (hest x).2⟩

end DifferentialGeometry

/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Operator.CorrectedBochner
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.LocalGradientKato

/-! Regularized gradient subsolutions for locally constant Poisson forcing. -/

noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Elliptic
open DifferentialGeometry Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Geometry.Riemannian.VolumeComparison
open RicciFlow.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- The Kato bound uses constancy of the Laplacian, including the nonzero
forcing in the sharp Poisson construction. Critical points are regularized. -/
theorem laplacian_regularized_gradient_norm_ge_of_constant_laplacian
    (g : SmoothRiemannianMetric I M) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) {U : Set M} (hU : IsOpen U) (c : ℝ)
    (hΔu : ∀ x ∈ U, laplacian (LeviCivita g) g u x = c)
    {κ ε : ℝ} (hκ : 0 ≤ κ) (hε : 0 < ε)
    (hRic : ricciBoundedBelowOn g U (-κ)) {x : M} (hx : x ∈ U) :
    -κ * Real.sqrt (ε + normGradSqFun g u x) ≤
      laplacian (LeviCivita g) g (fun y => Real.sqrt (ε + normGradSqFun g u y)) x := by
  let e := normGradSqFun g u
  let H := normSq0S g x 2 (hessTensorAt g u x)
  have he := normGradSqFun_contMDiff g hu
  have hH : 0 ≤ H := normSq0S_nonneg g x 2 (hessTensorAt g u x)
  have he0 (y : M) : 0 ≤ e y := normGradSqFun_nonneg g u y
  have hgrad := sqrt_inner_gradFun_pairing_le_of_contMDiffOn g isOpen_univ (mem_univ x)
    hu.contMDiffOn hu.contMDiffOn
  change Real.sqrt (normGradSqFun g e x) ≤
    Real.sqrt H * Real.sqrt (e x) + Real.sqrt H * Real.sqrt (e x) at hgrad
  have hgradSq : normGradSqFun g e x ≤ 4 * H * e x := by
    have hh := mul_self_le_mul_self (Real.sqrt_nonneg _) hgrad
    rw [← pow_two, Real.sq_sqrt (normGradSqFun_nonneg g e x)] at hh
    have hright : (Real.sqrt H * Real.sqrt (e x) + Real.sqrt H * Real.sqrt (e x)) *
        (Real.sqrt H * Real.sqrt (e x) + Real.sqrt H * Real.sqrt (e x)) = 4 * H * e x := by
      calc
        _ = 4 * (Real.sqrt H) ^ 2 * (Real.sqrt (e x)) ^ 2 := by ring
        _ = _ := by rw [Real.sq_sqrt hH, Real.sq_sqrt (he0 x)]
    exact hh.trans_eq hright
  have hΔ : 2 * H - 2 * κ * e x ≤ laplacian (LeviCivita g) g e x := by
    have hev : laplacian (LeviCivita g) g u =ᶠ[𝓝 x] fun _ => c := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact hΔu y hy
    have hzero : gradFun g (laplacian (LeviCivita g) g u) x = 0 := by
      have heq : gradFun g (laplacian (LeviCivita g) g u) x =
          gradFun g (fun _ => c) x := by
        simp only [gradFun_def]
        rw [hev.mfderiv_eq]
        rfl
      rw [heq]
      simpa only [gradient_eq_gradFun] using gradientFun_const g c x
    have hb := laplacian_normGradSq_eq_correctedJetEnergy g hu 0 x
    rw [hzero, map_zero, mul_zero] at hb
    simp only [correctedJetEnergy, correctedRicciQuadratic, mul_zero, zero_mul,
      add_zero, sub_zero] at hb
    have hr := hRic x hx (gradFun g u x)
    change -κ * e x ≤ _ at hr
    change laplacian (LeviCivita g) g e x = 2 * (H + _) at hb
    linarith only [hb, hr]
  exact laplacian_sqrt_pos_add_ge_of_energy_bounds g he he0 hH hκ hε hΔ hgradSq

/-- Local smoothness and the actual constant-Laplacian equation suffice for
the regularized gradient subsolution on the same open domain. -/
theorem laplacian_regularized_gradient_norm_ge_of_contMDiffOn_constant_laplacian
    (g : SmoothRiemannianMetric I M) {u : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u U) (c : ℝ)
    (hΔu : ∀ x ∈ U, laplacian (LeviCivita g) g u x = c)
    {κ ε : ℝ} (hκ : 0 ≤ κ) (hε : 0 < ε) (hRic : ricciBoundedBelowOn g U (-κ))
    {x : M} (hx : x ∈ U) :
    -κ * Real.sqrt (ε + normGradSqFun g u x) ≤
      laplacian (LeviCivita g) g (fun y => Real.sqrt (ε + normGradSqFun g u y)) x := by
  obtain ⟨F, hF, hFeq⟩ := exists_smooth_germ hU hx hu
  let V := U ∩ interior {y | F y = u y}
  have hV : IsOpen V := hU.inter isOpen_interior
  have hxV : x ∈ V := ⟨hx, mem_interior_iff_mem_nhds.mpr hFeq⟩
  have hΔF (y : M) (hy : y ∈ V) : laplacian (LeviCivita g) g F y = c := by
    have he : F =ᶠ[𝓝 y] u := mem_interior_iff_mem_nhds.mp hy.2
    rw [laplacian_congr_of_eventuallyEq (LeviCivita g) g hF.contMDiffAt
      (hu.contMDiffAt (hU.mem_nhds hy.1)) he]
    exact hΔu y hy.1
  have hqF := contMDiff_sqrt_pos_add (normGradSqFun g F) (normGradSqFun_contMDiff g hF)
    (normGradSqFun_nonneg g F) hε
  have hqu := contMDiffOn_regularized_gradient_norm g hU hu hε
  have hqeq : (fun y => Real.sqrt (ε + normGradSqFun g F y)) =ᶠ[𝓝 x]
      fun y => Real.sqrt (ε + normGradSqFun g u y) := by
    filter_upwards [hFeq.eventuallyEq_nhds] with y hy
    have hgrad : gradFun g F y = gradFun g u y := by
      simp only [gradFun_def]
      rw [hy.mfderiv_eq]
      rfl
    simp only [normGradSqFun_def, hgrad]
  have hb := laplacian_regularized_gradient_norm_ge_of_constant_laplacian g hF hV c hΔF
    hκ hε (fun y hy => hRic y hy.1) hxV
  have hvalue : Real.sqrt (ε + normGradSqFun g F x) =
      Real.sqrt (ε + normGradSqFun g u x) := hqeq.self_of_nhds
  rw [laplacian_congr_of_eventuallyEq (LeviCivita g) g hqF.contMDiffAt
    (hqu.contMDiffAt (hU.mem_nhds hx)) hqeq, hvalue] at hb
  exact hb

end RicciFlow.Analysis.Elliptic

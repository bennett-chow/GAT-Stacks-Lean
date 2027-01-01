/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.RegularizedImprovedKato
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.GradientNormDistribution
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Integration.GreenCentered
import DifferentialGeometry.Topology.Manifold.CompactCutoff

/-!
# Hessian energy on the critical set of a harmonic function

Multiply the regularized Bochner inequality by the square root of the
regularization parameter. On the critical locus this cancels the singular
denominator. After integration against a compact smooth test the right side
tends to zero. This accounts for the value of the weighted Hessian in (1.27)
at every critical point up to a set of Riemannian volume zero.
-/

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry

open Geometry.Operator Geometry.Connection Tensor0SBundle Integral.Measure
  Integral.DivergenceTheorem Geometry.Riemannian.VolumeComparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Each smooth nonnegative compact test in a harmonic domain assigns zero
Hessian energy to the critical locus. -/
theorem integral_critical_hessian_mul_test_eq_zero
    (g : SmoothRiemannianMetric I M) {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u)
    {U : Set M} (hU : IsOpen U)
    (hharm : ∀ x ∈ U, laplacian (LeviCivita g) g u x = 0)
    {κ : ℝ} (hκ : 0 ≤ κ) (hRic : ricciBoundedBelowOn g U (-κ))
    (φ : C^∞⟮I, M; ℝ⟯) (hc : HasCompactSupport (φ : M → ℝ))
    (hs : tsupport (φ : M → ℝ) ⊆ U) (hφ : ∀ x, 0 ≤ φ x) :
    (∫ x in {y | normGradSqFun g u y = 0}, φ x * normSq0S g x 2 (hessTensorAt g u x)
      ∂riemannianVolumeMeasure I M g) = 0 := by
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  let e := normGradSqFun g u
  let H := fun x => normSq0S g x 2 (hessTensorAt g u x)
  let Z := {x | e x = 0}
  let d : ℝ := Module.finrank ℝ E
  have hd : 0 < d := by
    dsimp [d]
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Module.finrank ℝ E))
  let ε := fun i : ℕ => ((i : ℝ) + 1)⁻¹
  have hε (i : ℕ) : 0 < ε i := by dsimp [ε]; positivity
  have hε1 (i : ℕ) : ε i ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) i])
  have hε0 : Tendsto ε atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  let q := fun i x => Real.sqrt (ε i + e x)
  have he := normGradSqFun_contMDiff g hu
  have hq (i) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (q i) := contMDiff_sqrt_pos_add e he
    (normGradSqFun_nonneg g u) (hε i)
  have hZ : MeasurableSet Z := (isClosed_eq he.continuous continuous_const).measurableSet
  have hH : Continuous H := continuous_iff_continuousAt.mpr fun x =>
    continuousAt_normSq_hessTensorAt_of_contMDiffOn g isOpen_univ hu.contMDiffOn (mem_univ x)
  have hJ : Integrable (fun x => φ x * H x) μ :=
    (φ.contMDiff.continuous.mul hH).integrable_of_hasCompactSupport hc.mul_right
  have htest (i) :
      (∫ x in Z, φ x * H x ∂μ) ≤ d * Real.sqrt (ε i) *
        ((∫ x, q i x * ΔG g φ x ∂μ) + κ * ∫ x, q i x * φ x ∂μ) := by
    let Q : C^∞⟮I, M; ℝ⟯ := ⟨q i, hq i⟩
    have hpoint (x : M) : Z.indicator (fun y => φ y * H y) x ≤
        d * Real.sqrt (ε i) * (φ x * ΔG g Q x + κ * (q i x * φ x)) := by
      by_cases hx : x ∈ U
      · have hb := laplacian_regularized_gradient_norm_ge_hessian_of_harmonic
          g hu hU hharm hκ (hε i) hRic hx
        rw [laplacian_levi_eq g (hq i) x] at hb
        change H x / (d * q i x) - κ * q i x ≤ ΔG g Q x at hb
        have hpos : 0 < d * q i x := mul_pos hd
          (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (hε i) (normGradSqFun_nonneg g u x)))
        have hb' := (div_le_iff₀ hpos).mp (sub_le_iff_le_add.mp hb)
        by_cases hz : x ∈ Z
        · rw [indicator_of_mem hz]
          have hx0 : e x = 0 := hz
          have hq0 : q i x = Real.sqrt (ε i) := by simp [q, hx0]
          rw [hq0] at hb' ⊢
          nlinarith only [mul_le_mul_of_nonneg_left hb' (hφ x)]
        · rw [indicator_of_notMem hz]
          have hn := (div_nonneg (normSq0S_nonneg g x _ _) hpos.le).trans
            (sub_le_iff_le_add.mp hb)
          have h := mul_nonneg (mul_nonneg hd.le (Real.sqrt_nonneg (ε i))) (mul_nonneg (hφ x) hn)
          nlinarith only [h]
      · have hz := image_eq_zero_of_notMem_tsupport (fun t => hx (hs t))
        by_cases hzx : x ∈ Z <;> simp [hz, hzx]
    have hi1 : Integrable (fun x => φ x * ΔG g Q x) μ :=
      (φ.contMDiff.continuous.mul (Δ_g_contMDiff g Q).continuous).integrable_of_hasCompactSupport
        hc.mul_right
    have hi2 : Integrable (fun x => q i x * φ x) μ :=
      ((hq i).continuous.mul φ.contMDiff.continuous).integrable_of_hasCompactSupport hc.mul_left
    have hh := integral_mono (hJ.indicator hZ) ((hi1.add (hi2.const_mul κ)).const_mul _) hpoint
    simp only [Pi.add_apply] at hh
    rw [integral_indicator hZ, integral_const_mul, integral_add hi1 (hi2.const_mul κ),
      integral_const_mul] at hh
    have hg := integral_test_laplacian_eq_integral_laplacian_test_sub_const
      g (hq i) φ.contMDiff hc 0
    have hg' : (∫ x, φ x * ΔG g Q x ∂μ) = ∫ x, q i x * ΔG g φ x ∂μ := by
      simpa only [sub_zero, mul_comm (ΔG g ⟨_, φ.contMDiff⟩ _)] using! hg
    rwa [hg'] at hh
  have h1 := tendsto_integral_sqrt_add_mul (μ := μ) he.continuous (Δ_g_contMDiff g φ).continuous
    (hasCompactSupport_divergence_g g (hasCompactSupport_grad_g g φ hc)) hε1 hε0
  have h2 := tendsto_integral_sqrt_add_mul (μ := μ) he.continuous φ.contMDiff.continuous hc hε1 hε0
  have hlim := ((hε0.sqrt).const_mul d).mul (h1.add (h2.const_mul κ))
  have hz := le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall htest)
  change (∫ x in Z, φ x * H x ∂μ) = 0
  refine le_antisymm (by simpa only [Real.sqrt_zero, mul_zero, zero_mul] using hz)
    (setIntegral_nonneg hZ (fun x _ =>
    mul_nonneg (hφ x) (normSq0S_nonneg g x _ _)))

/-- On every compact subset of the harmonic domain the squared Hessian vanishes
almost everywhere on the zero-gradient set. This also covers locally constant
harmonic functions, whose critical sets may have positive volume. -/
theorem hessian_eq_zero_ae_on_critical_of_harmonic_compact
    (g : SmoothRiemannianMetric I M) {u : M → ℝ} {U K : Set M}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u U)
    (hharm : ∀ x ∈ U, laplacian (LeviCivita g) g u x = 0)
    {κ : ℝ} (hκ : 0 ≤ κ) (hRic : ricciBoundedBelowOn g U (-κ)) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g, x ∈ K → normGradSqFun g u x = 0 →
      normSq0S g x 2 (hessTensorAt g u x) = 0 := by
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  obtain ⟨φ, hφ, hφc, hφU, hφrange, hφone⟩ :=
    Topology.exists_contMDiff_cutoff_of_isCompact (I := I) hK hU hKU
  obtain ⟨F, hF, hFu⟩ := exists_contMDiff_eq_near_closed_of_contMDiffOn
    (isClosed_tsupport φ) hU hφU hu
  let V := U ∩ interior {x | F x = u x}
  have hV : IsOpen V := hU.inter isOpen_interior
  have hsV : tsupport φ ⊆ V := fun x hx =>
    ⟨hφU hx, mem_interior_iff_mem_nhds.mpr (hFu x hx)⟩
  have heq {x : M} (hx : x ∈ V) : F =ᶠ[𝓝 x] u := mem_interior_iff_mem_nhds.mp hx.2
  have hFharm (x : M) (hx : x ∈ V) : laplacian (LeviCivita g) g F x = 0 := by
    rw [laplacian_congr_of_eventuallyEq (LeviCivita g) g hF.contMDiffAt
      (hu.contMDiffAt (hU.mem_nhds hx.1)) (heq hx)]
    exact hharm x hx.1
  let H := fun x => normSq0S g x 2 (hessTensorAt g F x)
  let Z := {x | normGradSqFun g F x = 0}
  have hZ : MeasurableSet Z :=
    (isClosed_eq (normGradSqFun_contMDiff g hF).continuous continuous_const).measurableSet
  have hH : Continuous H := continuous_iff_continuousAt.mpr fun x =>
    continuousAt_normSq_hessTensorAt_of_contMDiffOn g isOpen_univ hF.contMDiffOn (mem_univ x)
  have hJ : Integrable (fun x => φ x * H x) μ :=
    (hφ.continuous.mul hH).integrable_of_hasCompactSupport hφc.mul_right
  have hJ0 : ∀ x, 0 ≤ φ x * H x := fun x => mul_nonneg (hφrange x).1 (normSq0S_nonneg g x _ _)
  have hz : (∫ x in Z, φ x * H x ∂μ) = 0 :=
    integral_critical_hessian_mul_test_eq_zero g hF hV hFharm hκ
      (fun x hx => hRic x hx.1) ⟨φ, hφ⟩ hφc hsV (fun x => (hφrange x).1)
  have hae := (setIntegral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall hJ0) hJ.integrableOn).mp hz
  filter_upwards [(ae_restrict_iff' hZ).mp hae] with x hx
  intro hxK hcrit
  have h1 : φ x = 1 := hφone.self_of_nhdsSet hxK
  have hxs : x ∈ tsupport φ := subset_tsupport _
    (by simpa only [Function.mem_support, h1] using one_ne_zero)
  have hgrad : gradFun g F x = gradFun g u x := by
    rw [gradFun_def, gradFun_def, (hFu x hxs).mfderiv_eq]
    rfl
  have hxZ : x ∈ Z := by
    change normGradSqFun g F x = 0
    simpa only [normGradSqFun_def, hgrad] using! hcrit
  have hhess : hessTensorAt g F x = hessTensorAt g u x := by
    ext v
    have hv : v = Geometry.Curvature.vec2 (I := I) (v 0) (v 1) := by
      funext a
      fin_cases a <;> rfl
    rw [hv, hessTensorAt_apply, hessTensorAt_apply, hessFun_congr g (hFu x hxs)]
  have hx0 : φ x * H x = 0 := hx hxZ
  simpa only [h1, one_mul, H, hhess] using hx0

end DifferentialGeometry

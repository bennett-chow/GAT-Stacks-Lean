/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.PowerWeightedHessian
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Curvature.RicciNorm
import DifferentialGeometry.Geometry.Metric.Tensor.CompactBounds

/-! Weighted integrability of actual harmonic-gradient energy derivatives. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Integral.Measure Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [SigmaCompactSpace M] in
private theorem hessian_norm_eq (g : SmoothRiemannianMetric I M)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (x : M) :
    normSq0S g x 2 (hessTensorAt g u x) = chartHessFrobeniusSq g u x := by
  have hh : hessTensorAt g u x = hessianSec (leviCivitaConnectionOfMetric g)
      (leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally g) u hu x := by
    ext v
    have hv : v = vec2 (I := I) (v 0) (v 1) := by
      ext a
      fin_cases a <;> rfl
    rw [hv, hessTensorAt_apply, hessSec_inner_cov _ _ g
      (leviCivitaConnectionOfMetric_isLeviCivita g).1, hessFun_eq_cov_grad g hu]
    rfl
  rw [hh]
  exact hessSec_normSq g hu x

/-- The original harmonic function derives both weighted-energy integrability
conditions used to remove the critical-set charge of its gradient-length measure. -/
theorem integrableOn_weighted_gradient_energy_derivatives_of_harmonic
    [NeZero (Module.finrank ℝ E)] (g : SmoothRiemannianMetric I M)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u)
    (hharm : ∀ x, laplacian (LeviCivita g) g u x = 0)
    {κ : ℝ} (hκ : 0 ≤ κ) (hRic : ricciBoundedBelowOn g univ (-κ))
    {K : Set M} (hK : IsCompact K) :
    IntegrableOn (fun x => |laplacian (LeviCivita g) g (normGradSqFun g u) x| /
      Real.sqrt (normGradSqFun g u x)) K (riemannianVolumeMeasure I M g) ∧
    IntegrableOn (fun x => normGradSqFun g (normGradSqFun g u) x /
      Real.sqrt (normGradSqFun g u x) ^ 3) K (riemannianVolumeMeasure I M g) := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let e := normGradSqFun g u
  let q := fun x => Real.sqrt (e x)
  let H := fun x => normSq0S g x 2 (hessTensorAt g u x)
  have he := normGradSqFun_contMDiff g hu
  have hq : Continuous q := he.continuous.sqrt
  have hq0 (x : M) : 0 ≤ q x := Real.sqrt_nonneg _
  have hq2 (x : M) : q x ^ 2 = e x := Real.sq_sqrt (normGradSqFun_nonneg g u x)
  have hH (x : M) : 0 ≤ H x := normSq0S_nonneg g x 2 _
  have hW : IntegrableOn (fun x => H x / q x) K μ := by
    have h := integrableOn_power_weighted_hessian_of_harmonic g hu hharm hκ
      (β := 1) (by norm_num) le_rfl (by norm_num) hRic hK
    simpa only [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one, div_eq_mul_inv] using h
  have hqint : IntegrableOn q K μ := hq.continuousOn.integrableOn_compact hK
  obtain ⟨C, hC, hCRic⟩ := Geometry.Tensor.exists_pos_bound_norm_on_compact g (metricRicci g) hK
  have hRicabs (x : M) (hx : x ∈ K) :
      |ricciTensor g x (gradFun g u x) (gradFun g u x)| ≤ C * e x := by
    have h := abs_apply_le_norm0S g x 2 (metricRicciAt g x)
      (vec2 (gradFun g u x) (gradFun g u x))
    have hprod : (∏ a : Fin 2, Real.sqrt (g.inner x
        ((vec2 (gradFun g u x) (gradFun g u x)) a)
        ((vec2 (gradFun g u x) (gradFun g u x)) a))) = e x := by
      simp only [Fin.prod_univ_two, vec2]
      exact Real.mul_self_sqrt (normGradSqFun_nonneg g u x)
    rw [hprod, metricRicciAt_apply_eq_ricciTensor] at h
    exact h.trans (mul_le_mul_of_nonneg_right (hCRic x hx) (normGradSqFun_nonneg g u x))
  have hΔ (x : M) : laplacian (LeviCivita g) g e x =
      2 * H x + 2 * ricciTensor g x (gradFun g u x) (gradFun g u x) := by
    have hb := bochner_pointwise_concrete_metric g hu x
    have hz : (ΔG g ⟨u, hu⟩) = fun _ => (0 : ℝ) := by
      funext z
      rw [← laplacian_levi_eq g hu z, hharm z]
    rw [hz, Geometry.Operator.gradFun_const, map_zero, mul_zero, add_zero] at hb
    rw [laplacian_levi_eq g he x]
    dsimp only [H]
    rw [hessian_norm_eq g hu x]
    exact hb
  have hLbound (x : M) (hx : x ∈ K) :
      |laplacian (LeviCivita g) g e x| / q x ≤ 2 * (H x / q x) + 2 * C * q x := by
    have hb : |laplacian (LeviCivita g) g e x| ≤ 2 * H x + 2 * C * e x := by
      rw [hΔ]
      have ht := abs_add_le (2 * H x)
        (2 * ricciTensor g x (gradFun g u x) (gradFun g u x))
      rw [abs_mul, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num),
        abs_of_nonneg (hH x)] at ht
      nlinarith only [ht, hRicabs x hx]
    by_cases hz : q x = 0
    · simp only [hz, div_zero, mul_zero, zero_add, le_refl]
    have hp : 0 < q x := lt_of_le_of_ne (hq0 x) (Ne.symm hz)
    have h := div_le_div_of_nonneg_right hb hp.le
    have heq : (2 * H x + 2 * C * e x) / q x =
        2 * (H x / q x) + 2 * C * q x := by
      rw [← hq2 x]
      field_simp
    exact h.trans_eq heq
  have hEbound (x : M) : normGradSqFun g e x / q x ^ 3 ≤ 4 * (H x / q x) := by
    have hi := finrank_mul_normGradSq_gradient_energy_le_of_laplacian_eq_zero g hu (hharm x)
    have hn : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast NeZero.pos (Module.finrank ℝ E)
    have he0 := normGradSqFun_nonneg g u x
    have hgrad : normGradSqFun g e x ≤ 4 * H x * e x := by
      apply (mul_le_mul_iff_of_pos_left hn).mp
      change (Module.finrank ℝ E : ℝ) * normGradSqFun g e x ≤
        4 * ((Module.finrank ℝ E : ℝ) - 1) * H x * e x at hi
      nlinarith [mul_nonneg (hH x) he0]
    by_cases hz : q x = 0
    · simp only [hz, zero_pow (by decide : 3 ≠ 0), div_zero, mul_zero, le_refl]
    have hp : 0 < q x := lt_of_le_of_ne (hq0 x) (Ne.symm hz)
    have h := div_le_div_of_nonneg_right hgrad (pow_pos hp 3).le
    have heq : (4 * H x * e x) / q x ^ 3 = 4 * (H x / q x) := by
      rw [← hq2 x]
      field_simp
    exact h.trans_eq heq
  have hlapcont : Continuous (fun x => laplacian (LeviCivita g) g e x) := by
    have hf : (fun x => laplacian (LeviCivita g) g e x) = ΔG g ⟨e, he⟩ :=
      funext (laplacian_levi_eq g he)
    rw [hf]
    exact (Δ_g_contMDiff g ⟨e, he⟩).continuous
  constructor
  · apply ((hW.const_mul 2).add (hqint.const_mul (2 * C))).mono'
      (hlapcont.abs.measurable.div hq.measurable).aestronglyMeasurable
    apply ae_restrict_of_forall_mem hK.measurableSet
    intro x hx
    simp only [Pi.div_apply, Pi.add_apply] at *
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (abs_nonneg _) (hq0 x))]
    exact hLbound x hx
  · apply (hW.const_mul 4).mono'
      ((normGradSqFun_contMDiff g he).continuous.measurable.div
        (hq.measurable.pow_const 3)).aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      simp only [Pi.div_apply]
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (normGradSqFun_nonneg g e x)
        (pow_nonneg (hq0 x) 3))]
      exact hEbound x

end DifferentialGeometry

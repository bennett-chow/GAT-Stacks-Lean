/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.WeakAdjointPairing

/-! # A negative region controls the same earlier cutoff pairing -/
set_option autoImplicit false
noncomputable section
open Filter Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold Topology
namespace RicciFlow.Analysis.Parabolic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Negation commutes with the actual heat adjoint when the spatial slice is
smooth. The time derivative identity is valid even at nondifferentiable times. -/
theorem heatAdjoint_neg_of_slice_smooth (g : ℝ → SmoothRiemannianMetric I M)
    {v : ℝ → M → ℝ} {t : ℝ} (hv : ContMDiff I 𝓘(ℝ, ℝ) ∞ (v t)) (x : M) :
    heatAdjoint g (fun r y => -v r y) t x = -heatAdjoint g v t x := by
  have hl := laplacian_const_smul (LeviCivita (g t)) (g t) (-1 : ℝ)
    (hv.mdifferentiable (by simp)) (gradientFun_mdiffAt (g t) hv x)
  have he : (-1 : ℝ) • v t = fun y => -v t y := by
    funext y
    simp only [Pi.smul_apply, smul_eq_mul, neg_one_mul]
  rw [he, neg_one_mul] at hl
  unfold heatAdjoint
  dsimp only
  rw [deriv.fun_neg, hl]
  ring

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A negative adjoint subsolution on a region where the cutoff is one gives
an exponentially weighted negative pairing at the earlier time. The sign on
the rest of the manifold is retained; no unrelated cutoff is substituted. -/
theorem integral_mul_le_neg_exp_of_weak_heat_subsolution
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    (hg : MetricFamilySmoothOn D g) {a b c β : ℝ} (hab : a < b)
    (hcarrier : Icc a b ⊆ D.carrier) (hregular : Ioo a b ⊆ D.regular)
    {h v : ℝ → M → ℝ}
    (hh : ContinuousOn (Function.uncurry h) (Icc a b ×ˢ univ))
    (hvc : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ))
    (hvs : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry v) (Ioo a b ×ˢ univ))
    (hh0 : ∀ t ∈ Icc a b, ∀ x, 0 ≤ h t x)
    (hv0 : ∀ t ∈ Icc a b, ∀ x, v t x ≤ 0)
    {K : Set M} (hK : IsCompact K) (hz : ∀ t ∈ Icc a b, ∀ x ∉ K, h t x = 0)
    (hweak : ∀ ζ : ℝ → M → ℝ,
      ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry ζ) →
      HasCompactSupport (Function.uncurry ζ) →
      tsupport (Function.uncurry ζ) ⊆ Ioo a b ×ˢ univ →
      (∀ t x, 0 ≤ ζ t x) →
      (∫ t, ∫ x, h t x * (heatAdjoint g ζ t x - c * ζ t x)
        ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) ≤ 0)
    (hadjoint : ∀ t ∈ Ioo a b, ∀ x, heatAdjoint g v t x ≤ 0)
    {A : Set M} (hA : MeasurableSet A) (hAone : ∀ x ∈ A, h b x = 1)
    (hgap : (∫ x in A, v b x ∂riemannianVolumeMeasure (I := I) (M := M) (g b)) ≤ -β) :
    (∫ x, h a x * v a x ∂riemannianVolumeMeasure (I := I) (M := M) (g a)) ≤
      -β * Real.exp (-c * (b - a)) := by
  let μ := fun t => riemannianVolumeMeasure (I := I) (M := M) (g t)
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hbs : Continuous (fun x => h b x * (-v b x)) :=
    (hh.mul hvc.neg).comp_continuous (continuous_const.prodMk continuous_id)
      (fun x => ⟨hb, mem_univ x⟩)
  have hbc : HasCompactSupport (fun x => h b x * (-v b x)) :=
    hK.of_isClosed_subset (isClosed_tsupport _) (closure_minimal
      (fun x hx => by by_contra hn; exact hx (by simp only [hz b hb x hn, zero_mul])) hK.isClosed)
  let : IsFiniteMeasureOnCompacts (μ b) := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (g b)
  have hbi : Integrable (fun x => h b x * (-v b x)) (μ b) :=
    hbs.integrable_of_hasCompactSupport (μ := μ b) hbc
  have hregion : β ≤ ∫ x, h b x * (-v b x) ∂μ b := by
    have he : (∫ x in A, h b x * (-v b x) ∂μ b) = -(∫ x in A, v b x ∂μ b) := by
      calc
        _ = ∫ x in A, -v b x ∂μ b := setIntegral_congr_fun hA
          (fun x hx => by rw [hAone x hx, one_mul])
        _ = _ := integral_neg _
    have hsub := setIntegral_le_integral hbi
      (Eventually.of_forall (fun x => mul_nonneg (hh0 b hb x) (neg_nonneg.mpr (hv0 b hb x))))
      (s := A)
    rw [he] at hsub
    linarith
  have hcomp := integral_mul_le_exp_of_weak_heat_subsolution hg hab hcarrier hregular
    hh hvc.neg hvs.neg
    (fun t ht => hh0 t (Ioo_subset_Icc_self ht))
    (fun t ht x => neg_nonneg.mpr (hv0 t (Ioo_subset_Icc_self ht) x)) hK hz hweak
    (fun t ht x => by
      have hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (v t) :=
        hvs.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
          (fun y => ⟨ht, mem_univ y⟩)
      rw [heatAdjoint_neg_of_slice_smooth g hs x]
      exact neg_nonneg.mpr (hadjoint t ht x)) ha hb hab.le
  have hneg : (∫ x, h a x * (-v a x) ∂μ a) = -(∫ x, h a x * v a x ∂μ a) := by
    simp only [mul_neg, integral_neg]
  have hle := hregion.trans hcomp
  rw [hneg] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-c * (b - a))).le
  have he : Real.exp (-c * (b - a)) * Real.exp (c * (b - a)) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  rw [← mul_assoc, he, one_mul] at hmul
  linarith

end RicciFlow.Analysis.Parabolic

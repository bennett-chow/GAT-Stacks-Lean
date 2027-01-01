/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ClosedRowWeightedPushforwardGreen

/-! # The adjugate integration-by-parts estimate

Bamler III (arXiv:2009.03243v2), Proposition 17.3; good-fiber note. For smooth
`u, v` on a closed four-manifold, the field `X = (1 + S)⁻² (G_vv ∇u - G_uv ∇v)`
satisfies, for every smooth `h` with `|h| ≤ 1`,
`|∫ ⟨∇h, X⟩ dν| ≤ 16 ∫ (1 + |∇² u| + |∇² v| + |∇ f|) dν`,
where `ν` is the actual conjugate kernel measure with potential `f`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Geometry.Operator
open scoped Manifold ContDiff ENNReal NNReal
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [CompactSpace M] in
/-- In dimension four, `|Δ u| ≤ 2 |∇² u|`. -/
theorem abs_laplacian_le_two_hessNorm (hdim : Module.finrank ℝ E = 4)
    (g : SmoothRiemannianMetric I M) {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (x : M) :
    |laplacian (LeviCivita g) g u x| ≤ 2 * hessNorm g u x := by
  have h := laplacian_sq_le_dim_mul_normSq_hessTensorAt g hu x
  rw [hdim] at h
  have h4 := Real.abs_le_sqrt h
  rw [Real.sqrt_mul (by norm_num), show Real.sqrt ((4 : ℕ) : ℝ) = 2 by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h4
  exact h4

omit [CompactSpace M] in
/-- The pointwise remainder of one adjugate term. -/
theorem abs_gramCoeff_remainder_le (hdim : Module.finrank ℝ E = 4)
    (g : SmoothRiemannianMetric I M) {u v a b c f : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hv : ContMDiff I 𝓘(ℝ) ∞ v)
    (ha : ContMDiff I 𝓘(ℝ) ∞ a) (hb : ContMDiff I 𝓘(ℝ) ∞ b) (hc : ContMDiff I 𝓘(ℝ) ∞ c)
    (x : M)
    (haa : gramPair g a a x ≤ gramPair g u u x + gramPair g v v x)
    (hbb : gramPair g b b x ≤ gramPair g u u x + gramPair g v v x)
    (hcc : gramPair g c c x ≤ gramPair g u u x + gramPair g v v x)
    (hHa : hessNorm g a x ≤ hessNorm g u x + hessNorm g v x)
    (hHb : hessNorm g b x ≤ hessNorm g u x + hessNorm g v x)
    (hHc : hessNorm g c x ≤ hessNorm g u x + hessNorm g v x) :
    |gramCoeff g u v a b x * (gramPair g f c x - laplacian (LeviCivita g) g c x) -
        gramPair g (gramCoeff g u v a b) c x| ≤
      Real.sqrt (normGradSqFun g f x) + 8 * (hessNorm g u x + hessNorm g v x) := by
  set S := gramPair g u u x + gramPair g v v x
  have hS0 : 0 ≤ S := add_nonneg (gramPair_self_nonneg g u x) (gramPair_self_nonneg g v x)
  have hF : 0 ≤ Real.sqrt (normGradSqFun g f x) := Real.sqrt_nonneg _
  have hD : |gramPair g f c x| ≤ Real.sqrt (normGradSqFun g f x) * Real.sqrt S := by
    have h := _root_.DifferentialGeometry.Geometry.Riemannian.abs_inner_le_sqrt_mul_sqrt g x
      (gradientFun g f x) (gradientFun g c x)
    exact h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hcc) hF)
  have h1 := abs_gramCoeff_drift_le hS0 hF (abs_gramPair_le g a b x hS0 haa hbb) hD
    (abs_laplacian_le_two_hessNorm hdim g hc x)
  have h2 := abs_inner_gradient_gramCoeff_le g hu hv ha hb x (gradientFun g c x) haa hbb hcc
    hHa hHb
  have h1' : |gramCoeff g u v a b x * (gramPair g f c x - laplacian (LeviCivita g) g c x)| ≤
      Real.sqrt (normGradSqFun g f x) + 2 * hessNorm g c x := h1
  calc _ ≤ _ := abs_sub _ _
    _ ≤ (Real.sqrt (normGradSqFun g f x) + 2 * hessNorm g c x) +
        6 * (hessNorm g u x + hessNorm g v x) := add_le_add h1' h2
    _ ≤ _ := by linarith

/-- The adjugate integration-by-parts estimate against the conjugate kernel. -/
theorem ofReal_abs_integral_adjugate_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hsT : s < T) (hTb : T ≤ b)
    (p : M) (hdim : Module.finrank ℝ E = 4) {h u v : M → ℝ}
    (hh : ContMDiff I 𝓘(ℝ) ∞ h) (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hv : ContMDiff I 𝓘(ℝ) ∞ v)
    (hh1 : ∀ x, |h x| ≤ 1) :
    ENNReal.ofReal |∫ x, (gramCoeff (g s) u v v v x * gramPair (g s) h u x -
        gramCoeff (g s) u v u v x * gramPair (g s) h v x) ∂conjugateKernelMeasure g K T p s| ≤
      16 * ∫⁻ x, (1 + ENNReal.ofReal (hessNorm (g s) u x) +
        ENNReal.ofReal (hessNorm (g s) v x) +
        ENNReal.ofReal (Real.sqrt (normGradSqFun (g s) (kernelPotential g K s T p) x)))
        ∂conjugateKernelMeasure g K T p s := by
  set ν := conjugateKernelMeasure g K T p s
  set f := kernelPotential g K s T p
  have : IsProbabilityMeasure ν := hK.isProbabilityMeasure_conjugate has hsT.le hTb p
  have hf : ContMDiff I 𝓘(ℝ) ∞ f := kernelPotential_contMDiff hK has hsT hTb p
  have hφ1 := gramCoeff_contMDiff (g s) hu hv hv hv
  have hφ2 := gramCoeff_contMDiff (g s) hu hv hu hv
  have hint (q : M → ℝ) (hq : Continuous q) : Integrable q ν :=
    hq.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hG {q r : M → ℝ} (hq : ContMDiff I 𝓘(ℝ) ∞ q) (hr : ContMDiff I 𝓘(ℝ) ∞ r) :
      Continuous (gramPair (g s) q r) := (gramPair_contMDiff (g s) hq hr).continuous
  have hL {q : M → ℝ} (hq : ContMDiff I 𝓘(ℝ) ∞ q) :
      Continuous (laplacian (LeviCivita (g s)) (g s) q) :=
    laplacian_continuous_of_contMDiff_two (g s) (hq.of_le (by decide))
  set R1 := fun x => gramCoeff (g s) u v v v x * (gramPair (g s) f u x -
    laplacian (LeviCivita (g s)) (g s) u x) - gramPair (g s) (gramCoeff (g s) u v v v) u x
  set R2 := fun x => gramCoeff (g s) u v u v x * (gramPair (g s) f v x -
    laplacian (LeviCivita (g s)) (g s) v x) - gramPair (g s) (gramCoeff (g s) u v u v) v x
  have e1 := integral_mul_inner_gradient_conjugateKernel hK has hsT hTb p hφ1 hh hu
  have e2 := integral_mul_inner_gradient_conjugateKernel hK has hsT hTb p hφ2 hh hv
  have c1 : Continuous fun x => h x * R1 x :=
    hh.continuous.mul ((hφ1.continuous.mul ((hG hf hu).sub (hL hu))).sub (hG hφ1 hu))
  have c2 : Continuous fun x => h x * R2 x :=
    hh.continuous.mul ((hφ2.continuous.mul ((hG hf hv).sub (hL hv))).sub (hG hφ2 hv))
  have i1 : Integrable (fun x => gramCoeff (g s) u v v v x * gramPair (g s) h u x) ν :=
    hint _ (hφ1.continuous.mul (hG hh hu))
  have i2 : Integrable (fun x => gramCoeff (g s) u v u v x * gramPair (g s) h v x) ν :=
    hint _ (hφ2.continuous.mul (hG hh hv))
  have key : (∫ x, (gramCoeff (g s) u v v v x * gramPair (g s) h u x -
      gramCoeff (g s) u v u v x * gramPair (g s) h v x) ∂ν) =
      ∫ x, (h x * R1 x - h x * R2 x) ∂ν := by
    rw [integral_sub i1 i2, integral_sub (hint _ c1) (hint _ c2), e1, e2]
  rw [key, ← Real.enorm_eq_ofReal_abs]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  rw [← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_mono fun x => ?_
  have hS : ∀ q ∈ ({u, v} : Set (M → ℝ)), gramPair (g s) q q x ≤
      gramPair (g s) u u x + gramPair (g s) v v x ∧
      hessNorm (g s) q x ≤ hessNorm (g s) u x + hessNorm (g s) v x := by
    rintro q (rfl | rfl)
    · exact ⟨le_add_of_nonneg_right (gramPair_self_nonneg _ _ _),
        le_add_of_nonneg_right (hessNorm_nonneg _ _ _)⟩
    · exact ⟨le_add_of_nonneg_left (gramPair_self_nonneg _ _ _),
        le_add_of_nonneg_left (hessNorm_nonneg _ _ _)⟩
  have hu' := hS u (by simp)
  have hv' := hS v (by simp)
  have b1 : |R1 x| ≤ _ := abs_gramCoeff_remainder_le hdim (g s) (f := f) hu hv hv hv hu x
    hv'.1 hv'.1 hu'.1 hv'.2 hv'.2 hu'.2
  have b2 : |R2 x| ≤ _ := abs_gramCoeff_remainder_le hdim (g s) (f := f) hu hv hu hv hv x
    hu'.1 hv'.1 hv'.1 hu'.2 hv'.2 hv'.2
  set Hu := hessNorm (g s) u x
  set Hv := hessNorm (g s) v x
  set F := Real.sqrt (normGradSqFun (g s) f x)
  have hHu : 0 ≤ Hu := hessNorm_nonneg _ _ _
  have hHv : 0 ≤ Hv := hessNorm_nonneg _ _ _
  have hF : 0 ≤ F := Real.sqrt_nonneg _
  have hb : |h x * R1 x - h x * R2 x| ≤ 16 * (1 + Hu + Hv + F) := by
    rw [← mul_sub, abs_mul]
    calc |h x| * |R1 x - R2 x| ≤ 1 * (|R1 x| + |R2 x|) :=
          mul_le_mul (hh1 x) (abs_sub _ _) (abs_nonneg _) zero_le_one
      _ ≤ _ := by linarith
  rw [Real.enorm_eq_ofReal_abs]
  calc ENNReal.ofReal |h x * R1 x - h x * R2 x| ≤ ENNReal.ofReal (16 * (1 + Hu + Hv + F)) :=
        ENNReal.ofReal_le_ofReal hb
    _ = 16 * (1 + ENNReal.ofReal Hu + ENNReal.ofReal Hv + ENNReal.ofReal F) := by
        have h1 : (0 : ℝ) ≤ 1 + Hu := by linarith
        have h2 : (0 : ℝ) ≤ 1 + Hu + Hv := by linarith
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add h2 hF,
          ENNReal.ofReal_add h1 hHv, ENNReal.ofReal_add zero_le_one hHu, ENNReal.ofReal_one,
          ENNReal.ofReal_ofNat]

end RicciFlow.Bamler.Structure

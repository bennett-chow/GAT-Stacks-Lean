import IndexTheory.Geometry.CollarColumnBound34
import IndexTheory.Geometry.CollarKernelMinus

/-!
# Column integrals of the `Ω⁻` collar kernel

The `Ω⁻` copy of `CollarColumnSlab` and `CollarColumnBound34`: the adjoint half-line kernels obey
the same Gaussian bounds as the `D*D` ones, so the column integrals of `K̃⁻_t`, cut off to the
collar, are `O(t^{-γ/2})` under a boundary heat-diagonal bound, and `O(t^{-3/4})` unconditionally.
-/
noncomputable section
open Set Manifold DifferentialGeometry MeasureTheory TopologicalSpace
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology BigOperators

namespace IndexTheory

namespace Collar

section CollarColumnInnerMinus

open SpectralEta

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y)

private local instance : MeasurableSpace Y := borel Y
private local instance : BorelSpace Y := ⟨rfl⟩

private theorem ppm_coef_sq_le (lam : ℝ) {t : ℝ} (ht : 0 < t) :
    ((2 / Real.sqrt (4 * Real.pi * t) + 2 * |lam|) * Real.exp (-(lam ^ 2) * t)) ^ 2 ≤
      11 / t * Real.exp (-(lam ^ 2) * t) := by
  have hs : Real.sqrt (4 * Real.pi * t) ^ 2 = 4 * Real.pi * t := Real.sq_sqrt (by positivity)
  have hsp : 0 < Real.sqrt (4 * Real.pi * t) := Real.sqrt_pos.mpr (by positivity)
  have he : Real.exp (-(lam ^ 2) * t) ^ 2 = Real.exp (-(lam ^ 2) * t) * Real.exp (-(lam ^ 2) * t) :=
    sq _
  have hE := Real.exp_pos (-(lam ^ 2) * t)
  have hE1 : Real.exp (-(lam ^ 2) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg lam])
  have hlamE : lam ^ 2 * Real.exp (-(lam ^ 2) * t) ≤ 1 / t := by
    have := mul_exp_neg_mul_le (x := lam ^ 2) ht
    rwa [show -(lam ^ 2 * t) = -(lam ^ 2) * t by ring] at this
  have hpi : 3 < Real.pi := Real.pi_gt_three
  -- (a + b)² ≤ 2a² + 2b²
  have hab : (2 / Real.sqrt (4 * Real.pi * t) + 2 * |lam|) ^ 2 ≤
      2 * (4 / (4 * Real.pi * t)) + 8 * lam ^ 2 := by
    have h1 : (2 / Real.sqrt (4 * Real.pi * t)) ^ 2 = 4 / (4 * Real.pi * t) := by
      rw [div_pow, hs]; norm_num
    have h2 : (2 * |lam|) ^ 2 = 4 * lam ^ 2 := by rw [mul_pow, sq_abs]; norm_num
    nlinarith [sq_nonneg (2 / Real.sqrt (4 * Real.pi * t) - 2 * |lam|)]
  have h4 : 2 * (4 / (4 * Real.pi * t)) ≤ 3 / t := by
    have : 2 * (4 / (4 * Real.pi * t)) = (2 / Real.pi) / t := by field_simp
    rw [this]
    refine div_le_div_of_nonneg_right ?_ ht.le
    rw [div_le_iff₀ Real.pi_pos]
    linarith
  calc ((2 / Real.sqrt (4 * Real.pi * t) + 2 * |lam|) * Real.exp (-(lam ^ 2) * t)) ^ 2
      = (2 / Real.sqrt (4 * Real.pi * t) + 2 * |lam|) ^ 2 * Real.exp (-(lam ^ 2) * t) ^ 2 := by
        ring
    _ ≤ (2 * (4 / (4 * Real.pi * t)) + 8 * lam ^ 2) * Real.exp (-(lam ^ 2) * t) ^ 2 :=
        mul_le_mul_of_nonneg_right hab (sq_nonneg _)
    _ ≤ (3 / t + 8 * lam ^ 2) * Real.exp (-(lam ^ 2) * t) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ = 3 / t * Real.exp (-(lam ^ 2) * t) * Real.exp (-(lam ^ 2) * t) +
          8 * (lam ^ 2 * Real.exp (-(lam ^ 2) * t)) * Real.exp (-(lam ^ 2) * t) := by ring
    _ ≤ 3 / t * Real.exp (-(lam ^ 2) * t) * 1 + 8 * (1 / t) * Real.exp (-(lam ^ 2) * t) := by
        gcongr
    _ = 11 / t * Real.exp (-(lam ^ 2) * t) := by ring

/-- Pointwise (in `u'`) form of the column bound. -/
theorem exists_int_apsCylKernelAdj_inner_le {D γ : ℝ} (hD : 0 ≤ D)
    (hdiag : HeatDiagonalBound h oY D γ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ u : ℝ, 0 ≤ u → ∀ y : Y, ∀ u' : ℝ, 0 ≤ u' →
      ∫ y', ‖apsCylinderKernelAdj WY h oY t (u, y) (u', y')‖
          ∂riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h ≤
        A * (Real.exp (-(u - u') ^ 2 / (4 * t)) * Real.sqrt (11 / t * (D * t ^ (-γ)))) := by
  obtain ⟨A₀, hA₀, hser⟩ := exists_integral_norm_modeKernelSeries_le h oY WY
  obtain ⟨Cc, hCc, hcov⟩ := WY.exists_norm_pairCovec_le h
  obtain ⟨Cv, hCv, hvec⟩ := WY.exists_norm_pairVec_le h
  obtain ⟨K, N, -, hunif⟩ := exists_apsCylinder_offDiag_uniform_bound h oY
  refine ⟨A₀, hA₀, fun t ht ht1 u hu y => ?_⟩
  obtain ⟨Mb, hMb, -, hMb0, hMbb⟩ := hunif t ht ht1
  obtain ⟨hsum, hbound⟩ := hdiag t ht ht1 y
  set lam := evenSigEigenvalue h oY
  set φ := evenSigForm h oY
  set g : ℝ → ℝ := fun u' => Real.exp (-(u - u') ^ 2 / (4 * t)) with hg
  set Q : ℝ := 11 / t * (D * t ^ (-γ)) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hinner : ∀ u' : ℝ, 0 ≤ u' →
      ∫ y', ‖apsCylinderKernelAdj WY h oY t (u, y) (u', y')‖
          ∂riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h ≤ A₀ * (g u' * Real.sqrt Q) := by
    intro u' hu'
    have hk : ∀ i, |apsHeatKernelAdj (lam i) t u u'| ≤
        (2 / Real.sqrt (4 * Real.pi * t) + 2 * |lam i|) * Real.exp (-(lam i ^ 2) * t) * g u' :=
      fun i => abs_apsHeatKernelAdj_le (lam i) ht hu hu'
    have hg1 : g u' ≤ 1 := Real.exp_le_one_iff.mpr (by
      have : 0 ≤ (u - u') ^ 2 / (4 * t) := by positivity
      linarith [neg_div (4 * t) ((u - u') ^ 2)])
    have hg0 : 0 ≤ g u' := (Real.exp_pos _).le
    have hk2 : ∀ i, apsHeatKernelAdj (lam i) t u u' ^ 2 * pairDensity h (φ i) y ≤
        g u' ^ 2 * (11 / t * (Real.exp (-(lam i ^ 2) * t) * pairDensity h (φ i) y)) := fun i => by
      have h1 : apsHeatKernelAdj (lam i) t u u' ^ 2 ≤
          ((2 / Real.sqrt (4 * Real.pi * t) + 2 * |lam i|) * Real.exp (-(lam i ^ 2) * t)) ^ 2 *
            g u' ^ 2 := by
        rw [← sq_abs, ← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hk i) 2
      have h2 := ppm_coef_sq_le (lam i) ht
      have hρ := pairDensity_nonneg h (φ i) y
      calc apsHeatKernelAdj (lam i) t u u' ^ 2 * pairDensity h (φ i) y
          ≤ ((2 / Real.sqrt (4 * Real.pi * t) + 2 * |lam i|) * Real.exp (-(lam i ^ 2) * t)) ^ 2 *
              g u' ^ 2 * pairDensity h (φ i) y := mul_le_mul_of_nonneg_right h1 hρ
        _ ≤ 11 / t * Real.exp (-(lam i ^ 2) * t) * g u' ^ 2 * pairDensity h (φ i) y := by
            gcongr
        _ = _ := by ring
    have hsum2 : Summable fun i => apsHeatKernelAdj (lam i) t u u' ^ 2 * pairDensity h (φ i) y :=
      Summable.of_nonneg_of_le (fun i => mul_nonneg (sq_nonneg _) (pairDensity_nonneg h _ y)) hk2
        ((hsum.mul_left _).mul_left _)
    have hdom : ∀ i y', |apsHeatKernelAdj (lam i) t u u'| *
        (‖WY.pairCovec h (φ i) y'‖ * ‖WY.pairVec (φ i) y‖) ≤ Cc * Cv * Mb i := fun i y' => by
      have hb := (hMbb i u u' y y' hu hu').2
      have he1 : Real.exp (-(u - u') ^ 2 / (4 * t)) ≤ 1 := hg1
      have hpc := hcov (φ i) y'
      have hpv := hvec (φ i) y
      have hs : Real.sqrt (pairDensity h (φ i) y') * Real.sqrt (pairDensity h (φ i) y) =
          Real.sqrt (evenModeDensity h oY i y * evenModeDensity h oY i y') := by
        rw [mul_comm, ← Real.sqrt_mul (pairDensity_nonneg h _ y)]
        rfl
      calc |apsHeatKernelAdj (lam i) t u u'| * (‖WY.pairCovec h (φ i) y'‖ * ‖WY.pairVec (φ i) y‖)
          ≤ |apsHeatKernelAdj (lam i) t u u'| * ((Cc * Real.sqrt (pairDensity h (φ i) y')) *
              (Cv * Real.sqrt (pairDensity h (φ i) y))) := by
            gcongr
            · exact hpc
            · exact hpv
        _ = Cc * Cv * (|apsHeatKernelAdj (lam i) t u u'| *
              Real.sqrt (evenModeDensity h oY i y * evenModeDensity h oY i y')) := by
            rw [← hs]; ring
        _ ≤ Cc * Cv * (Mb i * 1) :=
            mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left he1 (hMb0 i)))
              (by positivity)
        _ = Cc * Cv * Mb i := by ring
    have hS := hser (fun i => apsHeatKernelAdj (lam i) t u u') (fun i => Cc * Cv * Mb i)
      (hMb.mul_left _) y hdom hsum2
    have htsum : ∑' i, apsHeatKernelAdj (lam i) t u u' ^ 2 * pairDensity h (φ i) y ≤ g u' ^ 2 * Q := by
      calc ∑' i, apsHeatKernelAdj (lam i) t u u' ^ 2 * pairDensity h (φ i) y
          ≤ ∑' i, g u' ^ 2 * (11 / t * (Real.exp (-(lam i ^ 2) * t) * pairDensity h (φ i) y)) :=
            hsum2.tsum_le_tsum hk2 ((hsum.mul_left _).mul_left _)
        _ = g u' ^ 2 * (11 / t * ∑' i, Real.exp (-(lam i ^ 2) * t) * pairDensity h (φ i) y) := by
            rw [tsum_mul_left, tsum_mul_left]
        _ ≤ g u' ^ 2 * Q := by
            rw [hQ]
            gcongr
    refine hS.trans (mul_le_mul_of_nonneg_left ?_ hA₀)
    calc Real.sqrt (∑' i, apsHeatKernelAdj (lam i) t u u' ^ 2 * pairDensity h (φ i) y)
        ≤ Real.sqrt (g u' ^ 2 * Q) := Real.sqrt_le_sqrt htsum
      _ = g u' * Real.sqrt Q := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hg0]
  exact hinner

/-- Pointwise (in `u'`) form of the column bound. -/
theorem exists_int_apsCylKernelOddAdj_inner_le {D γ : ℝ} (hD : 0 ≤ D)
    (hdiag : HeatDiagonalBound h oY D γ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ u : ℝ, 0 ≤ u → ∀ y : Y, ∀ u' : ℝ, 0 ≤ u' →
      ∫ y', ‖apsCylinderKernelOddAdj WY h oY t (u, y) (u', y')‖
          ∂riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h ≤
        A * (Real.exp (-(u - u') ^ 2 / (4 * t)) * Real.sqrt (11 / t * (D * t ^ (-γ)))) := by
  obtain ⟨A₀, hA₀, hser⟩ := exists_integral_norm_oddModeKernelSeries_le h oY WY
  obtain ⟨Cc, hCc, hcov⟩ := WY.exists_norm_oddPairCovec_le h
  obtain ⟨Cv, hCv, hvec⟩ := WY.exists_norm_oddPairVec_le h
  obtain ⟨K, N, -, hunif⟩ := exists_apsCylinder_offDiag_uniform_bound h oY
  refine ⟨A₀, hA₀, fun t ht ht1 u hu y => ?_⟩
  obtain ⟨Mb, hMb, -, hMb0, hMbb⟩ := hunif t ht ht1
  obtain ⟨hsum, hbound⟩ := hdiag t ht ht1 y
  set lam := evenSigEigenvalue h oY
  set φ := fun i => Collar.evenOddStar h oY (evenSigForm h oY i) with hφdef
  have hSd : ∀ i y, oddPairDensity h (φ i) y = pairDensity h (evenSigForm h oY i) y :=
    fun i y => oddPairDensity_evenOddStar _ _ _ _
  have hsum' : Summable fun i => Real.exp (-(lam i ^ 2) * t) * oddPairDensity h (φ i) y := by
    simp only [hSd]
    exact hsum
  have hbound' : ∑' i, Real.exp (-(lam i ^ 2) * t) * oddPairDensity h (φ i) y ≤ D * t ^ (-γ) := by
    simp only [hSd]
    exact hbound
  set g : ℝ → ℝ := fun u' => Real.exp (-(u - u') ^ 2 / (4 * t)) with hg
  set Q : ℝ := 11 / t * (D * t ^ (-γ)) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hinner : ∀ u' : ℝ, 0 ≤ u' →
      ∫ y', ‖apsCylinderKernelOddAdj WY h oY t (u, y) (u', y')‖
          ∂riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h ≤ A₀ * (g u' * Real.sqrt Q) := by
    intro u' hu'
    have hk : ∀ i, |apsHeatKernelAdj (lam i) t u u'| ≤
        (2 / Real.sqrt (4 * Real.pi * t) + 2 * |lam i|) * Real.exp (-(lam i ^ 2) * t) * g u' :=
      fun i => abs_apsHeatKernelAdj_le (lam i) ht hu hu'
    have hg1 : g u' ≤ 1 := Real.exp_le_one_iff.mpr (by
      have : 0 ≤ (u - u') ^ 2 / (4 * t) := by positivity
      linarith [neg_div (4 * t) ((u - u') ^ 2)])
    have hg0 : 0 ≤ g u' := (Real.exp_pos _).le
    have hk2 : ∀ i, apsHeatKernelAdj (lam i) t u u' ^ 2 * oddPairDensity h (φ i) y ≤
        g u' ^ 2 * (11 / t * (Real.exp (-(lam i ^ 2) * t) * oddPairDensity h (φ i) y)) := fun i => by
      have h1 : apsHeatKernelAdj (lam i) t u u' ^ 2 ≤
          ((2 / Real.sqrt (4 * Real.pi * t) + 2 * |lam i|) * Real.exp (-(lam i ^ 2) * t)) ^ 2 *
            g u' ^ 2 := by
        rw [← sq_abs, ← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hk i) 2
      have h2 := ppm_coef_sq_le (lam i) ht
      have hρ := oddPairDensity_nonneg h (φ i) y
      calc apsHeatKernelAdj (lam i) t u u' ^ 2 * oddPairDensity h (φ i) y
          ≤ ((2 / Real.sqrt (4 * Real.pi * t) + 2 * |lam i|) * Real.exp (-(lam i ^ 2) * t)) ^ 2 *
              g u' ^ 2 * oddPairDensity h (φ i) y := mul_le_mul_of_nonneg_right h1 hρ
        _ ≤ 11 / t * Real.exp (-(lam i ^ 2) * t) * g u' ^ 2 * oddPairDensity h (φ i) y := by
            gcongr
        _ = _ := by ring
    have hsum2 : Summable fun i => apsHeatKernelAdj (lam i) t u u' ^ 2 * oddPairDensity h (φ i) y :=
      Summable.of_nonneg_of_le (fun i => mul_nonneg (sq_nonneg _) (oddPairDensity_nonneg h _ y)) hk2
        ((hsum'.mul_left _).mul_left _)
    have hdom : ∀ i y', |apsHeatKernelAdj (lam i) t u u'| *
        (‖WY.oddPairCovec h (φ i) y'‖ * ‖WY.oddPairVec (φ i) y‖) ≤ Cc * Cv * Mb i := fun i y' => by
      have hb := (hMbb i u u' y y' hu hu').2
      have he1 : Real.exp (-(u - u') ^ 2 / (4 * t)) ≤ 1 := hg1
      have hpc := hcov (φ i) y'
      have hpv := hvec (φ i) y
      have hs : Real.sqrt (oddPairDensity h (φ i) y') * Real.sqrt (oddPairDensity h (φ i) y) =
          Real.sqrt (evenModeDensity h oY i y * evenModeDensity h oY i y') := by
        rw [hSd, hSd, mul_comm, ← Real.sqrt_mul (pairDensity_nonneg h _ y)]
        rfl
      calc |apsHeatKernelAdj (lam i) t u u'| * (‖WY.oddPairCovec h (φ i) y'‖ * ‖WY.oddPairVec (φ i) y‖)
          ≤ |apsHeatKernelAdj (lam i) t u u'| * ((Cc * Real.sqrt (oddPairDensity h (φ i) y')) *
              (Cv * Real.sqrt (oddPairDensity h (φ i) y))) := by
            gcongr
            · exact hpc
            · exact hpv
        _ = Cc * Cv * (|apsHeatKernelAdj (lam i) t u u'| *
              Real.sqrt (evenModeDensity h oY i y * evenModeDensity h oY i y')) := by
            rw [← hs]; ring
        _ ≤ Cc * Cv * (Mb i * 1) :=
            mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left he1 (hMb0 i)))
              (by positivity)
        _ = Cc * Cv * Mb i := by ring
    have hS := hser (fun i => apsHeatKernelAdj (lam i) t u u') (fun i => Cc * Cv * Mb i)
      (hMb.mul_left _) y hdom hsum2
    have htsum : ∑' i, apsHeatKernelAdj (lam i) t u u' ^ 2 * oddPairDensity h (φ i) y ≤ g u' ^ 2 * Q := by
      calc ∑' i, apsHeatKernelAdj (lam i) t u u' ^ 2 * oddPairDensity h (φ i) y
          ≤ ∑' i, g u' ^ 2 * (11 / t * (Real.exp (-(lam i ^ 2) * t) * oddPairDensity h (φ i) y)) :=
            hsum2.tsum_le_tsum hk2 ((hsum'.mul_left _).mul_left _)
        _ = g u' ^ 2 * (11 / t * ∑' i, Real.exp (-(lam i ^ 2) * t) * oddPairDensity h (φ i) y) := by
            rw [tsum_mul_left, tsum_mul_left]
        _ ≤ g u' ^ 2 * Q := by
            rw [hQ]
            gcongr
    refine hS.trans (mul_le_mul_of_nonneg_left ?_ hA₀)
    calc Real.sqrt (∑' i, apsHeatKernelAdj (lam i) t u u' ^ 2 * oddPairDensity h (φ i) y)
        ≤ Real.sqrt (g u' ^ 2 * Q) := Real.sqrt_le_sqrt htsum
      _ = g u' * Real.sqrt Q := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hg0]
  exact hinner

end CollarColumnInnerMinus

end Collar

namespace Collar

section CylBlockSlabMinus

open SpectralEta

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y)

private local instance : MeasurableSpace Y := borel Y
private local instance : BorelSpace Y := ⟨rfl⟩
private local instance : MeasurableSpace (Y × ℝ) := borel (Y × ℝ)
private local instance : BorelSpace (Y × ℝ) := ⟨rfl⟩

omit [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] in
private theorem cbm_cast {X : Type*} {m₁ m₂ : MeasurableSpace X}
    (hm : m₁ = m₂) (μ : @Measure X m₁) (s : Set X) (f : X → ℝ) :
    ∫ x in s, f x ∂(cast (congrArg (fun m : MeasurableSpace X => @Measure X m) hm) μ) =
      @integral X ℝ _ _ m₁ (@Measure.restrict X m₁ μ s) f := by
  cases hm
  rfl


private theorem cbm_gauss_le {t : ℝ} (ht : 0 < t) (u : ℝ) (S : Set ℝ) :
    ∫ s in S, Real.exp (-(u + s) ^ 2 / (4 * t)) ≤ Real.sqrt (4 * Real.pi * t) := by
  have hb : 0 < 1 / (4 * t) := by positivity
  have hint : Integrable fun s : ℝ => Real.exp (-(u + s) ^ 2 / (4 * t)) := by
    have := (integrable_exp_neg_mul_sq hb).comp_sub_left (-u)
    refine this.congr (Filter.Eventually.of_forall fun v => ?_)
    simp only
    congr 1
    ring
  refine (setIntegral_le_integral hint (Filter.Eventually.of_forall fun v =>
    (Real.exp_pos _).le)).trans (le_of_eq ?_)
  have h1 : ∫ v : ℝ, Real.exp (-(u + v) ^ 2 / (4 * t)) =
      ∫ w : ℝ, Real.exp (-(1 / (4 * t)) * w ^ 2) := by
    rw [← integral_sub_left_eq_self (fun w : ℝ => Real.exp (-(1 / (4 * t)) * w ^ 2))
      (μ := volume) (-u)]
    congr 1
    funext v
    congr 1
    ring
  rw [h1, integral_gaussian]
  congr 1
  field_simp

/-- Fubini on a slab `Y × [-b, 0]` for a function continuous there. -/
private theorem cbm_slab_le (F : Y × ℝ → ℝ) (b : ℝ)
    (hF : ContinuousOn F ((univ : Set Y) ×ˢ Icc (-b) 0)) (B : ℝ → ℝ)
    (hB : IntegrableOn B (Icc (-b) 0))
    (hFB : ∀ s ∈ Icc (-b) 0, ∫ y, F (y, s) ∂riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h ≤ B s) :
    ∫ p in (univ : Set Y) ×ˢ Icc (-b) 0, F p
        ∂riemannianVolumeMeasure (I := (𝓡 3).prod 𝓘(ℝ, ℝ)) (M := Y × ℝ) (productMetric h) ≤
      ∫ s in Icc (-b) 0, B s := by
  have hprod :=
    DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions.riemannianVolumeMeasure_product_real_of_inner_eq
    h (productMetric h) (fun y s v' w' a c => productMetric_inner h (y, s) (v', a) (w', c))
  have hPB : (Prod.instMeasurableSpace : MeasurableSpace (Y × ℝ)) = borel (Y × ℝ) :=
    Prod.borelSpace.measurable_eq
  rw [hprod, cbm_cast hPB]
  have : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts h
  rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hint : Integrable F ((riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h).prod
      (volume.restrict (Icc (-b) 0))) := by
    let _ : MeasurableSpace (Y × ℝ) := Prod.instMeasurableSpace
    have : OpensMeasurableSpace (Y × ℝ) := Prod.opensMeasurableSpace
    have h1 := hF.integrableOn_compact (μ := (riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h).prod
      volume) (isCompact_univ.prod isCompact_Icc)
    rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at h1
    exact h1
  rw [integral_prod_symm F hint]
  exact setIntegral_mono_on hint.integral_prod_right hB measurableSet_Icc hFB

/-- **Column bound of the block cylinder kernel on a slab of the half cylinder**, in product
coordinates: `∫_{Y × [-b, 0]} ‖K_t((u, y), (-s', y'))‖ ≤ A √(t^{-γ})`. -/
theorem exists_setIntegral_cylBlockAdj_le {D γ : ℝ} (hD : 0 ≤ D)
    (hdiag : HeatDiagonalBound h oY D γ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ u : ℝ, 0 ≤ u → ∀ y : Y, ∀ b : ℝ,
      ∫ p in (univ : Set Y) ×ˢ Icc (-b) 0, ‖cylBlockAdj WY h oY t (u, y) (-p.2, p.1)‖
          ∂riemannianVolumeMeasure (I := (𝓡 3).prod 𝓘(ℝ, ℝ)) (M := Y × ℝ) (productMetric h) ≤
        A * Real.sqrt (t ^ (-γ)) := by
  obtain ⟨Ae, hAe, he⟩ := exists_int_apsCylKernelAdj_inner_le h oY WY hD hdiag
  obtain ⟨Ao, hAo, ho⟩ := exists_int_apsCylKernelOddAdj_inner_le h oY WY hD hdiag
  refine ⟨(Ae + Ao) * Real.sqrt (44 * Real.pi * D), by positivity,
    fun t ht ht1 u hu y b => ?_⟩
  set Q : ℝ := 11 / t * (D * t ^ (-γ)) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set A := (univ : Set Y) ×ˢ Icc (-b) 0
  have hmap : MapsTo (fun p : Y × ℝ => (((u, y) : ℝ × Y), ((-p.2, p.1) : ℝ × Y))) A
      {pq : (ℝ × Y) × (ℝ × Y) | 0 ≤ pq.1.1 ∧ 0 ≤ pq.2.1} := fun p hp => by
    refine ⟨hu, ?_⟩
    show (0 : ℝ) ≤ -p.2
    linarith [hp.2.2]
  have hcp : Continuous (fun p : Y × ℝ => (((u, y) : ℝ × Y), ((-p.2, p.1) : ℝ × Y))) := by
    fun_prop
  have hFe : ContinuousOn (fun p : Y × ℝ => ‖apsCylinderKernelAdj WY h oY t (u, y) (-p.2, p.1)‖) A :=
    (((continuousOn_apsCylinderKernel WY h oY ht ht1).2.1.comp hcp.continuousOn hmap).norm).congr
      fun _ _ => rfl
  have hFo : ContinuousOn (fun p : Y × ℝ => ‖apsCylinderKernelOddAdj WY h oY t (u, y) (-p.2, p.1)‖) A :=
    (((continuousOn_apsCylinderKernelOdd WY h oY ht ht1).2.1.comp hcp.continuousOn hmap).norm).congr
      fun _ _ => rfl
  have hB : IntegrableOn (fun s : ℝ => Real.exp (-(u + s) ^ 2 / (4 * t))) (Icc (-b) 0) := by
    refine Continuous.integrableOn_Icc ?_
    fun_prop
  have hle : ∀ (Aₖ : ℝ) (F : Y × ℝ → ℝ), ContinuousOn F A →
      (∀ s ∈ Icc (-b) 0, ∫ y', F (y', s) ∂riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h ≤
        Aₖ * (Real.exp (-(u + s) ^ 2 / (4 * t)) * Real.sqrt Q)) → 0 ≤ Aₖ →
      ∫ p in A, F p ∂riemannianVolumeMeasure (I := (𝓡 3).prod 𝓘(ℝ, ℝ)) (M := Y × ℝ)
        (productMetric h) ≤ Aₖ * Real.sqrt Q * Real.sqrt (4 * Real.pi * t) := by
    intro Aₖ F hF hFs hAk
    refine (cbm_slab_le h F b hF _ ((hB.mul_const (Real.sqrt Q)).const_mul Aₖ) hFs).trans ?_
    calc ∫ s in Icc (-b) 0, Aₖ * (Real.exp (-(u + s) ^ 2 / (4 * t)) * Real.sqrt Q)
        = Aₖ * Real.sqrt Q * ∫ s in Icc (-b) 0, Real.exp (-(u + s) ^ 2 / (4 * t)) := by
          rw [← integral_const_mul]
          congr 1
          funext s
          ring
      _ ≤ Aₖ * Real.sqrt Q * Real.sqrt (4 * Real.pi * t) :=
          mul_le_mul_of_nonneg_left (cbm_gauss_le ht u _) (by positivity)
  have hes : ∀ s ∈ Icc (-b) 0, ∫ y', ‖apsCylinderKernelAdj WY h oY t (u, y) (-(y', s).2, (y', s).1)‖
      ∂riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h ≤
        Ae * (Real.exp (-(u + s) ^ 2 / (4 * t)) * Real.sqrt Q) := fun s hs => by
    have := he t ht ht1 u hu y (-s) (by linarith [hs.2])
    simpa only [sub_neg_eq_add] using this
  have hos : ∀ s ∈ Icc (-b) 0, ∫ y', ‖apsCylinderKernelOddAdj WY h oY t (u, y) (-(y', s).2, (y', s).1)‖
      ∂riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h ≤
        Ao * (Real.exp (-(u + s) ^ 2 / (4 * t)) * Real.sqrt Q) := fun s hs => by
    have := ho t ht ht1 u hu y (-s) (by linarith [hs.2])
    simpa only [sub_neg_eq_add] using this
  have hIe := hle Ae _ hFe hes hAe
  have hIo := hle Ao _ hFo hos hAo
  have hAc : IsCompact A := isCompact_univ.prod isCompact_Icc
  have : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure (I := (𝓡 3).prod 𝓘(ℝ, ℝ))
      (M := Y × ℝ) (productMetric h)) := riemannianVolumeMeasure_isFiniteMeasureOnCompacts _
  calc ∫ p in A, ‖cylBlockAdj WY h oY t (u, y) (-p.2, p.1)‖
          ∂riemannianVolumeMeasure (I := (𝓡 3).prod 𝓘(ℝ, ℝ)) (M := Y × ℝ) (productMetric h)
      ≤ ∫ p in A, (‖apsCylinderKernelAdj WY h oY t (u, y) (-p.2, p.1)‖ +
          ‖apsCylinderKernelOddAdj WY h oY t (u, y) (-p.2, p.1)‖)
          ∂riemannianVolumeMeasure (I := (𝓡 3).prod 𝓘(ℝ, ℝ)) (M := Y × ℝ) (productMetric h) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          ((hFe.integrableOn_compact hAc).add (hFo.integrableOn_compact hAc))
          (Filter.Eventually.of_forall fun p => ContinuousLinearMap.norm_prodMap_le' _ _)
    _ = ∫ p in A, ‖apsCylinderKernelAdj WY h oY t (u, y) (-p.2, p.1)‖
          ∂riemannianVolumeMeasure (I := (𝓡 3).prod 𝓘(ℝ, ℝ)) (M := Y × ℝ) (productMetric h) +
        ∫ p in A, ‖apsCylinderKernelOddAdj WY h oY t (u, y) (-p.2, p.1)‖
          ∂riemannianVolumeMeasure (I := (𝓡 3).prod 𝓘(ℝ, ℝ)) (M := Y × ℝ) (productMetric h) :=
        integral_add (hFe.integrableOn_compact hAc) (hFo.integrableOn_compact hAc)
    _ ≤ Ae * Real.sqrt Q * Real.sqrt (4 * Real.pi * t) +
        Ao * Real.sqrt Q * Real.sqrt (4 * Real.pi * t) := add_le_add hIe hIo
    _ = (Ae + Ao) * Real.sqrt (44 * Real.pi * D) * Real.sqrt (t ^ (-γ)) := by
        have hrw : Real.sqrt Q * Real.sqrt (4 * Real.pi * t) =
            Real.sqrt (44 * Real.pi * D) * Real.sqrt (t ^ (-γ)) := by
          rw [← Real.sqrt_mul hQ0, ← Real.sqrt_mul (by positivity)]
          congr 1
          rw [hQ]
          field_simp
          ring
        calc Ae * Real.sqrt Q * Real.sqrt (4 * Real.pi * t) +
              Ao * Real.sqrt Q * Real.sqrt (4 * Real.pi * t)
            = (Ae + Ao) * (Real.sqrt Q * Real.sqrt (4 * Real.pi * t)) := by ring
          _ = _ := by rw [hrw]; ring

end CylBlockSlabMinus

end Collar

namespace Collar

section CollarColumnKMinus

open SpectralEta

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M] [T2Space M]
  [SigmaCompactSpace M]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (WM : Whitney.Data EM M)
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
  (g : SmoothRiemannianMetric 𝓘(ℝ, EM) M)
  (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) (Y × ℝ) M ∞)

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace (Y × ℝ) := borel (Y × ℝ)
private local instance : BorelSpace (Y × ℝ) := ⟨rfl⟩

/-- **The `Ω⁻` collar column bound `(P2w)` on `M`.** Let the neck be an isometry from `h + dt²` on an
open `V ⊇ Y × [-b, 0]` inside its source, and let `Φ` be a weight with `|Φ| ≤ 1` supported in
`c(Y × [-b, 0])`. Under the heat-diagonal bound, for collar points `x ∈ c(Y × [-b, 0])`,
`∫_M |Φ(x')| ‖K̃⁻_t(x, x')‖ dx' ≤ A √(t^{-γ})`, `0 < t ≤ 1`. -/
theorem exists_integral_cylKernel4Minus_le {D γ : ℝ} (hD : 0 ≤ D) (hdiag : HeatDiagonalBound h oY D γ)
    (V : TopologicalSpace.Opens (Y × ℝ)) (hV : (V : Set (Y × ℝ)) ⊆ c.source)
    (hiso : ∀ p ∈ (V : Set (Y × ℝ)), ∀ v w : TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) p,
      g.inner (c p) (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) c p v)
        (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) c p w) = (productMetric h).inner p v w)
    {b : ℝ} (hb : (univ : Set Y) ×ˢ Icc (-b) 0 ⊆ V) (Φ : M → ℝ) (hΦ1 : ∀ x, |Φ x| ≤ 1)
    (hΦs : ∀ x, Φ x ≠ 0 → x ∈ c '' ((univ : Set Y) ×ˢ Icc (-b) 0)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x ∈ c '' ((univ : Set Y) ×ˢ Icc (-b) 0),
      ∫ x', |Φ x'| * ‖cylKernel4Minus WY WM h oY c c.symm t x x'‖
          ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g ≤ A * Real.sqrt (t ^ (-γ)) := by
  set A := (univ : Set Y) ×ˢ Icc (-b) 0 with hAdef
  have hAc : IsCompact A := isCompact_univ.prod isCompact_Icc
  have hAS : A ⊆ c.source := hb.trans hV
  have hcA : IsCompact (c '' A) :=
    hAc.image_of_continuousOn (c.toOpenPartialHomeomorph.continuousOn.mono hAS)
  have hcAT : c '' A ⊆ c.target := by
    rintro _ ⟨p, hp, rfl⟩
    exact c.toPartialEquiv.map_source (hAS hp)
  -- bounds on Emb⁺ and Extr⁺
  have hEc := continuousOn_embPlus WY WM h oY.opposite (c.symm) c.open_target c.symm.contMDiffOn
  obtain ⟨E, hE⟩ := hcA.exists_bound_of_continuousOn (hEc.mono hcAT)
  have hXc : ContinuousOn (fun p => (extrEven WY WM c p).prod (extrOdd WY WM c p)) c.source :=
    ContinuousOn.clm_prod' (continuousOn_extrEven WY WM c c.open_source c.contMDiffOn)
      (continuousOn_extrOdd WY WM c c.open_source c.contMDiffOn)
  obtain ⟨X, hX⟩ := hAc.exists_bound_of_continuousOn (hXc.mono hAS)
  obtain ⟨A₁, hA₁, hslab⟩ := exists_setIntegral_cylBlockAdj_le h oY WY hD hdiag
  have hE0 : 0 ≤ max E 0 := le_max_right _ _
  have hX0 : 0 ≤ max X 0 := le_max_right _ _
  refine ⟨max E 0 * max X 0 * A₁, by positivity, fun t ht ht1 x hx => ?_⟩
  obtain ⟨px, hpx, rfl⟩ := hx
  have hσx : c.symm (c px) = px := c.toPartialEquiv.left_inv (hAS hpx)
  have hu : (0 : ℝ) ≤ (cylPoint c.symm (c px)).1 := by
    simp only [cylPoint, hσx]
    linarith [hpx.2.2]
  -- the integrand vanishes off c(A)
  set F : M → ℝ := fun x' => |Φ x'| * ‖cylKernel4Minus WY WM h oY c c.symm t (c px) x'‖ with hF
  have hFz : ∀ x' ∉ c '' A, F x' = 0 := fun x' hx' => by
    have : Φ x' = 0 := by
      by_contra hne
      exact hx' (hΦs x' hne)
    simp only [hF, this, abs_zero, zero_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hFz,
    setIntegral_neck_image c h g V hV hiso hb F]
  -- pointwise bound on A
  set G : Y × ℝ → ℝ := fun p => ‖cylBlockAdj WY h oY t (cylPoint c.symm (c px)) (-p.2, p.1)‖ with hG
  have hpt : ∀ p ∈ A, F (c p) ≤ max E 0 * max X 0 * G p := fun p hp => by
    have hσp : c.symm (c p) = p := c.toPartialEquiv.left_inv (hAS hp)
    have hcp : cylPoint c.symm (c p) = (-p.2, p.1) := by simp only [cylPoint, hσp]
    simp only [hF, hG]
    have hK : ‖cylKernel4Minus WY WM h oY c c.symm t (c px) (c p)‖ ≤
        max E 0 * ‖cylBlockAdj WY h oY t (cylPoint c.symm (c px)) (-p.2, p.1)‖ * max X 0 := by
      unfold cylKernel4Minus
      rw [hcp, hσp]
      calc _ ≤ ‖embPlus WY WM h oY.opposite c.symm (c px)‖ *
            (‖cylBlockAdj WY h oY t (cylPoint c.symm (c px)) (-p.2, p.1)‖ *
              ‖(extrEven WY WM c p).prod (extrOdd WY WM c p)‖) :=
            (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
        _ ≤ max E 0 * (‖cylBlockAdj WY h oY t (cylPoint c.symm (c px)) (-p.2, p.1)‖ * max X 0) :=
            mul_le_mul ((hE _ ⟨px, hpx, rfl⟩).trans (le_max_left _ _))
              (mul_le_mul_of_nonneg_left ((hX p hp).trans (le_max_left _ _)) (norm_nonneg _))
              (by positivity) hE0
        _ = _ := by ring
    calc |Φ (c p)| * ‖cylKernel4Minus WY WM h oY c c.symm t (c px) (c p)‖
        ≤ 1 * (max E 0 * ‖cylBlockAdj WY h oY t (cylPoint c.symm (c px)) (-p.2, p.1)‖ * max X 0) :=
          mul_le_mul (hΦ1 _) hK (norm_nonneg _) zero_le_one
      _ = max E 0 * max X 0 * ‖cylBlockAdj WY h oY t (cylPoint c.symm (c px)) (-p.2, p.1)‖ := by ring
  -- integrability of the bound on A
  have hmap : MapsTo (fun p : Y × ℝ => (cylPoint c.symm (c px), ((-p.2, p.1) : ℝ × Y))) A
      {pq : (ℝ × Y) × (ℝ × Y) | 0 ≤ pq.1.1 ∧ 0 ≤ pq.2.1} := fun p hp => by
    refine ⟨hu, ?_⟩
    show (0 : ℝ) ≤ -p.2
    linarith [hp.2.2]
  have hcp : Continuous (fun p : Y × ℝ => (cylPoint c.symm (c px), ((-p.2, p.1) : ℝ × Y))) := by
    fun_prop
  have hGc : ContinuousOn G A := by
    have he := ((continuousOn_apsCylinderKernel WY h oY ht ht1).2.1.comp hcp.continuousOn hmap)
    have ho := ((continuousOn_apsCylinderKernelOdd WY h oY ht ht1).2.1.comp hcp.continuousOn hmap)
    exact ((ContinuousLinearMap.prodMapL ℝ (Whitney.Data.EvenFibre WY.n)
      (Whitney.Data.EvenFibre WY.n) (Whitney.Data.OddFibre WY.n)
      (Whitney.Data.OddFibre WY.n)).continuous.comp_continuousOn (he.prodMk ho)).norm.congr
      fun _ _ => rfl
  have : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure (I := (𝓡 3).prod 𝓘(ℝ, ℝ))
      (M := Y × ℝ) (productMetric h)) := riemannianVolumeMeasure_isFiniteMeasureOnCompacts _
  have hmeasA : MeasurableSet A := hAc.isClosed.measurableSet
  calc ∫ p in A, F (c p) ∂riemannianVolumeMeasure (I := (𝓡 3).prod 𝓘(ℝ, ℝ)) (M := Y × ℝ)
          (productMetric h)
      ≤ ∫ p in A, max E 0 * max X 0 * G p ∂riemannianVolumeMeasure (I := (𝓡 3).prod 𝓘(ℝ, ℝ))
          (M := Y × ℝ) (productMetric h) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun p =>
          mul_nonneg (abs_nonneg _) (norm_nonneg _)) ((hGc.integrableOn_compact hAc).const_mul _) ?_
        filter_upwards [ae_restrict_mem hmeasA] with p hp
        exact hpt p hp
    _ = max E 0 * max X 0 * ∫ p in A, G p ∂riemannianVolumeMeasure
          (I := (𝓡 3).prod 𝓘(ℝ, ℝ)) (M := Y × ℝ) (productMetric h) := integral_const_mul _ _
    _ ≤ max E 0 * max X 0 * (A₁ * Real.sqrt (t ^ (-γ))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have := hslab t ht ht1 _ hu (cylPoint c.symm (c px)).2 b
        simpa only [hG] using this
    _ = max E 0 * max X 0 * A₁ * Real.sqrt (t ^ (-γ)) := by ring

end CollarColumnKMinus

end Collar


namespace Collar

section ColumnUnconditionalMinus

open SpectralEta

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M] [T2Space M]
  [SigmaCompactSpace M]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (WM : Whitney.Data EM M)
  (g : SmoothRiemannianMetric 𝓘(ℝ, EM) M)
  (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) (Y × ℝ) M ∞)

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- **The `Ω⁻` collar column bound `(P2w)` with `β = 3/4`, unconditionally.** For the neck isometric on
an open `V ⊇ Y × [-b, 0]` inside its source and a weight `|Φ| ≤ 1` supported in `c(Y × [-b, 0])`,
`∫_M |Φ(x′)| ‖K̃⁻_t(x, x′)‖ dx′ ≤ A t^{-3/4}` for collar points `x` and `0 < t ≤ 1`. -/
theorem exists_integral_cylKernel4Minus_le_34
    (V : TopologicalSpace.Opens (Y × ℝ)) (hV : (V : Set (Y × ℝ)) ⊆ c.source)
    (hiso : ∀ p ∈ (V : Set (Y × ℝ)), ∀ v w : TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) p,
      g.inner (c p) (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) c p v)
        (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) c p w) = (productMetric h).inner p v w)
    {b : ℝ} (hb : (univ : Set Y) ×ˢ Icc (-b) 0 ⊆ V) (Φ : M → ℝ) (hΦ1 : ∀ x, |Φ x| ≤ 1)
    (hΦs : ∀ x, Φ x ≠ 0 → x ∈ c '' ((univ : Set Y) ×ˢ Icc (-b) 0)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x ∈ c '' ((univ : Set Y) ×ˢ Icc (-b) 0),
      ∫ x', |Φ x'| * ‖cylKernel4Minus WY WM h oY c c.symm t x x'‖
          ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g ≤ A * t ^ (-(3 / 4 : ℝ)) := by
  obtain ⟨D, hD, hdiag⟩ := exists_heatDiagonalBound_three_halves h oY
  obtain ⟨A, hA, hcol⟩ := exists_integral_cylKernel4Minus_le WY WM h oY g c hD hdiag V hV hiso hb Φ hΦ1 hΦs
  refine ⟨A, hA, fun t ht ht1 x hx => (hcol t ht ht1 x hx).trans_eq ?_⟩
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le]
  norm_num

end ColumnUnconditionalMinus

end Collar

end IndexTheory

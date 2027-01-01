import IndexTheory.Analysis.APSKernelHigherDerivContinuity
import IndexTheory.Geometry.CollarCommutatorD2Kernel
import IndexTheory.Geometry.CollarAdjCommutatorD2Kernel

/-! # Joint continuity of the squared cutoff residual profiles -/
noncomputable section
open Set Filter
open Bundle Manifold DifferentialGeometry
open scoped Topology ContDiff Manifold
namespace IndexTheory.SpectralEta

/-- The squared mode cutoff residual is jointly smooth in positive time and both normal coordinates. -/
theorem contDiffOn_modeCommutatorD2_tuv {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (lam : ℝ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × ℝ => modeCommutatorD2 ψ lam z.2.2 z.1 (-z.2.1))
      {z | 0 < z.1} := by
  have hd (j : ℕ) : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × ℝ => deriv^[j] ψ z.2.1)
      {z | 0 < z.1} :=
    ((hψ.iterate_deriv j).comp (contDiff_fst.comp contDiff_snd)).contDiffOn
  have h0 := contDiffOn_apsHeatKernel_tuv lam
  have h1 := contDiffOn_apsK1_tuv lam
  have h2 := contDiffOn_apsK2_tuv lam
  have h3 := contDiffOn_apsK3_tuv lam
  have hc := ((((hd 4).mul h0).add (((contDiffOn_const (c := (4 : ℝ))).mul (hd 3)).mul h1)).add
    (((contDiffOn_const (c := (5 : ℝ))).mul (hd 2)).mul h2)).add (((contDiffOn_const (c := (2 : ℝ))).mul (hd 1)).mul h3)
  have hc' := hc.neg.add ((contDiffOn_const (c := lam ^ 2)).mul
    (((hd 2).mul h0).add (((contDiffOn_const (c := (2 : ℝ))).mul (hd 1)).mul h1)))
  refine hc'.congr fun z hz => ?_
  unfold modeCommutatorD2
  rw [modeCommutator_D2_eq hψ lam z.2.2 hz (-z.2.1), neg_neg]

/-- The squared adj cutoff residual is jointly smooth in positive time and both normal coordinates. -/
theorem contDiffOn_adjCommutatorD2_tuv {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (lam : ℝ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × ℝ => adjCommutatorD2 ψ lam z.2.2 z.1 (-z.2.1))
      {z | 0 < z.1} := by
  have hd (j : ℕ) : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × ℝ => deriv^[j] ψ z.2.1)
      {z | 0 < z.1} :=
    ((hψ.iterate_deriv j).comp (contDiff_fst.comp contDiff_snd)).contDiffOn
  have h0 := contDiffOn_apsHeatKernelAdj_tuv lam
  have h1 := contDiffOn_apsHeatKernelAdjDu_tuv lam
  have h2 := contDiffOn_apsHeatKernelAdjD2_tuv lam
  have h3 := contDiffOn_apsHeatKernelAdjD3_tuv lam
  have hc := ((((hd 4).mul h0).add (((contDiffOn_const (c := (4 : ℝ))).mul (hd 3)).mul h1)).add
    (((contDiffOn_const (c := (5 : ℝ))).mul (hd 2)).mul h2)).add (((contDiffOn_const (c := (2 : ℝ))).mul (hd 1)).mul h3)
  have hc' := hc.neg.add ((contDiffOn_const (c := lam ^ 2)).mul
    (((hd 2).mul h0).add (((contDiffOn_const (c := (2 : ℝ))).mul (hd 1)).mul h1)))
  refine hc'.congr fun z hz => ?_
  unfold adjCommutatorD2
  rw [adjCommutator_D2_eq hψ lam z.2.2 hz (-z.2.1), neg_neg]

end IndexTheory.SpectralEta

namespace IndexTheory.Collar
open SpectralEta
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y)
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)

private theorem exists_profile_mode_dom {t₀ : ℝ} (ht₀ : 0 < t₀)
    {k : ℝ → ℝ → ℝ → ℝ → ℝ} {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ t, 0 < t → t ≤ 1 → ∀ lam u v, 0 ≤ u → 0 ≤ v →
      |k lam t u v| ≤ C * (|lam| + 1) ^ 4 * (1 / t) ^ 4 * Real.exp (-lam ^ 2 * t)) :
    ∃ m : evenSigIdx h oY → ℝ, Summable m ∧ ∀ i t, t₀ ≤ t → t ≤ 1 → ∀ u v y y',
      0 ≤ u → 0 ≤ v → |k (evenSigEigenvalue h oY i) t u v| *
        Real.sqrt (evenModeDensity h oY i y * evenModeDensity h oY i y') ≤ m i := by
  obtain ⟨q, B, hB, hρ⟩ := exists_evenModeDensity_le_poly h oY
  refine ⟨fun i => C * B * (1 / t₀) ^ 4 * ((evenSigEigenvalue h oY i ^ 2 + 2) ^ (q + 4) *
      Real.exp (-evenSigEigenvalue h oY i ^ 2 * t₀)),
    (summable_modePoly_heat h oY ht₀ (q + 4)).mul_left _, ?_⟩
  intro i t ht ht1 u v y y' hu hv
  set l := evenSigEigenvalue h oY i
  set X := l ^ 2 + 2
  have htpos : 0 < t := lt_of_lt_of_le ht₀ ht
  have hsq : Real.sqrt (evenModeDensity h oY i y * evenModeDensity h oY i y') ≤ B * X ^ q := by
    calc Real.sqrt (evenModeDensity h oY i y * evenModeDensity h oY i y')
        ≤ Real.sqrt ((B * X ^ q) * (B * X ^ q)) :=
          Real.sqrt_le_sqrt (mul_le_mul (hρ i y) (hρ i y') (evenModeDensity_nonneg h oY i y') (by positivity))
      _ = B * X ^ q := Real.sqrt_mul_self (by positivity)
  have hL : (|l| + 1) ^ 4 ≤ X ^ 4 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 4
    nlinarith [sq_abs l, abs_nonneg l]
  have htinv : 1 / t ≤ 1 / t₀ := one_div_le_one_div_of_le ht₀ ht
  have he : Real.exp (-l ^ 2 * t) ≤ Real.exp (-l ^ 2 * t₀) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg l])
  calc |k l t u v| * Real.sqrt (evenModeDensity h oY i y * evenModeDensity h oY i y')
      ≤ (C * (|l| + 1) ^ 4 * (1 / t) ^ 4 * Real.exp (-l ^ 2 * t)) * (B * X ^ q) :=
        mul_le_mul (hC t htpos ht1 l u v hu hv) hsq (Real.sqrt_nonneg _) (by positivity)
    _ ≤ (C * X ^ 4 * (1 / t₀) ^ 4 * Real.exp (-l ^ 2 * t₀)) * (B * X ^ q) := by gcongr
    _ = _ := by dsimp; rw [pow_add]; ring

/-- Joint continuity of the mode squared residual block, uniformly away from time zero. -/
theorem continuousOn_cylCommutatorD2Block_time {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {B : ℝ}
    (hB : ∀ j ∈ Finset.Icc 1 4, ∀ x, |deriv^[j] ψ x| ≤ B) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ContinuousOn (fun w : ℝ × (ℝ × Y) × (ℝ × Y) => cylCommutatorD2Block WY h oY ψ w.1 w.2.1 w.2.2)
      {w | w.1 ∈ Icc t₀ 1 ∧ w.2.1.1 ∈ Ici 0 ∧ w.2.2.1 ∈ Ici 0} := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_modeCommutator_D2_le hψ hB
  have hkbound : ∀ t, 0 < t → t ≤ 1 → ∀ lam u v, 0 ≤ u → 0 ≤ v →
      |modeCommutatorD2 ψ lam v t (-u)| ≤
        C * (|lam| + 1) ^ 4 * (1 / t) ^ 4 * Real.exp (-lam ^ 2 * t) := by
    intro t ht ht1 lam u v hu hv
    have hb := hC t ht ht1 lam v (-u) (by simpa only [neg_neg] using hu) hv
    refine hb.trans ?_
    apply mul_le_of_le_one_right (by positivity)
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  obtain ⟨m, hm, hdom⟩ := exists_profile_mode_dom h oY ht₀ hC0 hkbound
  obtain ⟨Ce, hCe0, hCe⟩ := WY.exists_norm_pairKernel_le h
  obtain ⟨Co, hCo0, hCo⟩ := WY.exists_norm_oddPairKernel_le h
  have hk (i) := ((contDiffOn_modeCommutatorD2_tuv hψ (evenSigEigenvalue h oY i)).continuousOn).mono
    (t := {z : ℝ × ℝ × ℝ | z.1 ∈ Icc t₀ 1}) fun z hz => lt_of_lt_of_le ht₀ hz.1
  have he := WY.continuousOn_modeKernelSeries_time h hCe0 hCe hm
    (S := Icc t₀ 1) (U := Ici 0) (φ := evenSigForm h oY) hk
    (fun i t ht u v y y' hu hv => hdom i t ht.1 ht.2 u v y y' hu hv)
  have ho := WY.continuousOn_oddModeKernelSeries_time h hCo0 hCo hm
    (S := Icc t₀ 1) (U := Ici 0) hk
    (φ := fun i => evenOddStar h oY (evenSigForm h oY i))
    (fun i t ht u v y y' hu hv => by
      rw [oddPairDensity_evenOddStar, oddPairDensity_evenOddStar]
      exact hdom i t ht.1 ht.2 u v y y' hu hv)
  exact (ContinuousLinearMap.prodMapL ℝ (Whitney.Data.EvenFibre WY.n)
    (Whitney.Data.EvenFibre WY.n) (Whitney.Data.OddFibre WY.n) (Whitney.Data.OddFibre WY.n)).continuous.comp_continuousOn
      (he.prodMk ho)

/-- Joint continuity of the adj squared residual block, uniformly away from time zero. -/
theorem continuousOn_cylAdjCommutatorD2Block_time {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {B : ℝ}
    (hB : ∀ j ∈ Finset.Icc 1 4, ∀ x, |deriv^[j] ψ x| ≤ B) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ContinuousOn (fun w : ℝ × (ℝ × Y) × (ℝ × Y) => cylAdjCommutatorD2Block WY h oY ψ w.1 w.2.1 w.2.2)
      {w | w.1 ∈ Icc t₀ 1 ∧ w.2.1.1 ∈ Ici 0 ∧ w.2.2.1 ∈ Ici 0} := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_adjCommutator_D2_le hψ hB
  have hkbound : ∀ t, 0 < t → t ≤ 1 → ∀ lam u v, 0 ≤ u → 0 ≤ v →
      |adjCommutatorD2 ψ lam v t (-u)| ≤
        C * (|lam| + 1) ^ 4 * (1 / t) ^ 4 * Real.exp (-lam ^ 2 * t) := by
    intro t ht ht1 lam u v hu hv
    have hb := hC t ht ht1 lam v (-u) (by simpa only [neg_neg] using hu) hv
    refine hb.trans ?_
    apply mul_le_of_le_one_right (by positivity)
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  obtain ⟨m, hm, hdom⟩ := exists_profile_mode_dom h oY ht₀ hC0 hkbound
  obtain ⟨Ce, hCe0, hCe⟩ := WY.exists_norm_pairKernel_le h
  obtain ⟨Co, hCo0, hCo⟩ := WY.exists_norm_oddPairKernel_le h
  have hk (i) := ((contDiffOn_adjCommutatorD2_tuv hψ (evenSigEigenvalue h oY i)).continuousOn).mono
    (t := {z : ℝ × ℝ × ℝ | z.1 ∈ Icc t₀ 1}) fun z hz => lt_of_lt_of_le ht₀ hz.1
  have he := WY.continuousOn_modeKernelSeries_time h hCe0 hCe hm
    (S := Icc t₀ 1) (U := Ici 0) (φ := evenSigForm h oY) hk
    (fun i t ht u v y y' hu hv => hdom i t ht.1 ht.2 u v y y' hu hv)
  have ho := WY.continuousOn_oddModeKernelSeries_time h hCo0 hCo hm
    (S := Icc t₀ 1) (U := Ici 0) hk
    (φ := fun i => evenOddStar h oY (evenSigForm h oY i))
    (fun i t ht u v y y' hu hv => by
      rw [oddPairDensity_evenOddStar, oddPairDensity_evenOddStar]
      exact hdom i t ht.1 ht.2 u v y y' hu hv)
  exact (ContinuousLinearMap.prodMapL ℝ (Whitney.Data.EvenFibre WY.n)
    (Whitney.Data.EvenFibre WY.n) (Whitney.Data.OddFibre WY.n) (Whitney.Data.OddFibre WY.n)).continuous.comp_continuousOn
      (he.prodMk ho)

end IndexTheory.Collar

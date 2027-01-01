/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoConeSliceLimit
import RicciFlow.Bamler.Structure.CodimTwoAlmostStaticGeneric
import RicciFlow.Bamler.Structure.StrongSplittingGradientMoments
import RicciFlow.Bamler.Structure.StrongSplittingCoordinateLp
import RicciFlow.Bamler.Entropy.KernelPotentialGradientEnergy

/-! # The slice gradient bounds in the proof of Prop 16.1

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Prop_eps_reg_codim_2`, lines 5950–5954: for bad rows with strong splitting maps
there is a uniform `C` with `∫ |∇yʲ|^{4n} dνᵢ_t ≤ C` and `∫ |∇qᵢ|² dνᵢ_t ≤ C` at every
`t = Tᵢ - a`, `a ∈ (1, 2)`, for all late rows.

Route, at every such time:

* `Prop_properties_splitting_map` (a), in the form
  `IsStrongSplittingMap.gradient_energy_moment_le_on_epsilon_band` (`∫ |∇y|^{2m} ≤ (1+δ)^m`)
  and `IsStrongSplittingMap.even_moment_le_on_epsilon_band` (`∫ y⁴ ≤ (6τ(1+δ))²`);
* the potential energy `∫ |∇f|² dν_t ≤ n/(2τ) - R_min`
  (`kernelPotential_gradient_energy_le`) with `R ≥ -n/(2(t - t_start))`
  (`scalar_lower_bound_from_finite_past`);
* `∇q = 4τ ∇f - Σ 2yʲ ∇yʲ`, so `|∇q|² ≤ 32τ² |∇f|² + 4(n-1) Σ (y⁴ + |∇y|⁴)`.

Main results: `codimTwoSliceGradientBoundGen` and `codimTwoSliceGradientBound`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## Pointwise algebra of the metric -/

section Pointwise
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
theorem metric_inner_sub_self_le (g : SmoothRiemannianMetric I M) (x : M)
    (u w : TangentSpace I x) :
    g.inner x (u - w) (u - w) ≤ 2 * g.inner x u u + 2 * g.inner x w w := by
  have h := metric_inner_self_nonneg g x (u + w)
  have hs := g.symm x u w
  simp only [map_add, map_sub, add_apply,
    sub_apply] at h ⊢
  linarith

omit [FiniteDimensional ℝ E] in
theorem metric_two_mul_inner_le (g : SmoothRiemannianMetric I M) (x : M)
    (u w : TangentSpace I x) :
    2 * g.inner x u w ≤ g.inner x u u + g.inner x w w := by
  have h := metric_inner_self_nonneg g x (u - w)
  have hs := g.symm x u w
  simp only [map_sub, sub_apply] at h
  linarith

omit [FiniteDimensional ℝ E] in
theorem metric_inner_sum_self_le {ι : Type*} (g : SmoothRiemannianMetric I M) (x : M)
    (s : Finset ι) (v : ι → TangentSpace I x) :
    g.inner x (∑ i ∈ s, v i) (∑ i ∈ s, v i) ≤
      (s.card : ℝ) * ∑ i ∈ s, g.inner x (v i) (v i) := by
  have hexp : g.inner x (∑ i ∈ s, v i) (∑ i ∈ s, v i) =
      ∑ i ∈ s, ∑ j ∈ s, g.inner x (v i) (v j) := by
    simp only [map_sum, sum_apply]
    try exact Finset.sum_comm
  rw [hexp]
  have hrow (i : ι) (_ : i ∈ s) :
      ∑ j ∈ s, (g.inner x (v i) (v i) + g.inner x (v j) (v j)) / 2 =
        (s.card : ℝ) * g.inner x (v i) (v i) / 2 +
          (∑ j ∈ s, g.inner x (v j) (v j)) / 2 := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  calc ∑ i ∈ s, ∑ j ∈ s, g.inner x (v i) (v j)
      ≤ ∑ i ∈ s, ∑ j ∈ s, (g.inner x (v i) (v i) + g.inner x (v j) (v j)) / 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
          linarith [metric_two_mul_inner_le g x (v i) (v j)]
    _ = (s.card : ℝ) * ∑ i ∈ s, g.inner x (v i) (v i) := by
        rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          ← Finset.sum_div, ← Finset.mul_sum]
        ring

omit [FiniteDimensional ℝ E] in
theorem metric_inner_smul_self (g : SmoothRiemannianMetric I M) (x : M) (c : ℝ)
    (v : TangentSpace I x) : g.inner x (c • v) (c • v) = c ^ 2 * g.inner x v v := by
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring

omit [FiniteDimensional ℝ E] in
/-- The pointwise bound behind `|∇q|² ≤ 2c²|∇f|² + 4k Σ (y⁴ + |∇y|⁴)`. -/
theorem metric_radial_gradient_le (g : SmoothRiemannianMetric I M) (x : M) {k : ℕ}
    (c : ℝ) (u : TangentSpace I x) (b : Fin k → ℝ)
    (v : Fin k → TangentSpace I x) :
    g.inner x (c • u - ∑ j, (2 * b j) • v j) (c • u - ∑ j, (2 * b j) • v j) ≤
      2 * c ^ 2 * g.inner x u u +
        4 * k * ∑ j, (b j ^ 4 + g.inner x (v j) (v j) ^ 2) := by
  have h1 := metric_inner_sub_self_le g x (c • u) (∑ j, (2 * b j) • v j)
  have h2 := metric_inner_sum_self_le g x Finset.univ (fun j => (2 * b j) • v j)
  rw [metric_inner_smul_self] at h1
  simp only [metric_inner_smul_self, Finset.card_univ, Fintype.card_fin] at h2
  have h3 : ∑ j, (2 * b j) ^ 2 * g.inner x (v j) (v j) ≤
      ∑ j, 2 * (b j ^ 4 + g.inner x (v j) (v j) ^ 2) :=
    Finset.sum_le_sum fun j _ => by
      nlinarith [sq_nonneg (b j ^ 2 - g.inner x (v j) (v j))]
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h4 := mul_le_mul_of_nonneg_left h3 hk
  rw [← Finset.mul_sum] at h4
  nlinarith [h1, h2, h4]

/-- The gradient of `c (f - W) - Σ (yʲ)²`. -/
theorem gradientFun_radial_form (g : SmoothRiemannianMetric I M) {k : ℕ} (c W : ℝ)
    {f : M → ℝ} {y : Fin k → M → ℝ} (x : M)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hy : ∀ j, ContMDiff I 𝓘(ℝ, ℝ) ∞ (y j)) :
    gradientFun g (fun z => c * (f z - W) - ∑ j, y j z ^ 2) x =
      c • gradientFun g f x - ∑ j, (2 * y j x) • gradientFun g (y j) x := by
  have hf' : MDifferentiableAt I 𝓘(ℝ, ℝ) f x := hf.mdifferentiableAt (by simp)
  have hy' (j : Fin k) : MDifferentiableAt I 𝓘(ℝ, ℝ) (y j) x :=
    (hy j).mdifferentiableAt (by simp)
  have hφ : HasDerivAt (fun s : ℝ => c * (s - W)) c (f x) := by
    simpa using ((hasDerivAt_id (f x)).sub_const W).const_mul c
  have hA : gradientFun g (fun z => c * (f z - W)) x = c • gradientFun g f x :=
    (gradientFun_comp g hφ.differentiableAt hf').trans (by rw [hφ.deriv])
  have hsq (j : Fin k) :
      gradientFun g (fun z => y j z ^ 2) x = (2 * y j x) • gradientFun g (y j) x := by
    have hd : HasDerivAt (fun s : ℝ => s ^ 2) (2 * y j x) (y j x) := by
      simpa using hasDerivAt_pow 2 (y j x)
    exact (gradientFun_comp g hd.differentiableAt (hy' j)).trans (by rw [hd.deriv])
  have hfun : (∑ j, fun z => y j z ^ 2) = fun z => ∑ j, y j z ^ 2 := by
    funext z
    simp only [Finset.sum_apply]
  have hsum := gradientFun_sum g Finset.univ (f := fun j z => y j z ^ 2) (x := x)
    (fun j _ => (hy' j).pow 2)
  rw [hfun] at hsum
  have hB : gradientFun g (fun z => ∑ j, y j z ^ 2) x =
      ∑ j, (2 * y j x) • gradientFun g (y j) x :=
    hsum.trans (Finset.sum_congr rfl fun j _ => hsq j)
  have h1 : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun z => c * (f z - W)) x :=
    ((contMDiff_const.mul (hf.sub contMDiff_const)) : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun z => c * (f z - W))).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun z => ∑ j, y j z ^ 2) x := by
    have := mdifferentiableAt_finset_sum Finset.univ (fun j z => y j z ^ 2)
      (x := x) (fun j _ => (hy' j).pow 2)
    rwa [hfun] at this
  exact (gradientFun_sub g h1 h2).trans (by rw [hA, hB])

end Pointwise

/-! ## Integrability on a compact space -/

theorem integrable_of_continuous_of_compactSpace {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {f : X → ℝ} (hf : Continuous f) : Integrable f μ := by
  have : IsFiniteMeasureOnCompacts μ :=
    isFiniteMeasure_iff_isFiniteMeasureOnCompacts_of_compactSpace.mp inferInstance
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-! ## One generic row -/

section Gen
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    MeasurableSpace X.M := borel _
private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    BorelSpace X.M := ⟨rfl⟩

/-- The band `ε = 1/(4n+4)` of `Prop_properties_splitting_map` used at ages in `(1, 2)`. -/
def sliceGradientBand (n : ℕ) : ℝ := ((4 * n + 4 : ℕ) : ℝ)⁻¹

/-- The tolerance below which the band estimates apply. -/
def sliceGradientTolerance (n : ℕ) : ℝ := sliceGradientBand n ^ 2 / 2

/-- The constant of the `L²` bound on `∇q`. -/
def sliceGradientConstant (n : ℕ) : ℝ :=
  256 * n + 4 * (codimTwoSplitDim n : ℝ) * ((codimTwoSplitDim n : ℝ) * 580)

theorem sliceGradientTolerance_pos (n : ℕ) : 0 < sliceGradientTolerance n := by
  unfold sliceGradientTolerance sliceGradientBand
  positivity

/-- **The slice gradient bounds on one row** with tolerance below
`sliceGradientTolerance n`, at every age in `(1, 2)`. -/
theorem CodimTwoBadRowGen.sliceGradient_le {n : ℕ} {Y : ℝ} (hdim : Module.finrank ℝ E = n)
    (Z : CodimTwoBadRowGen.{u} E n Y) (y : Fin (codimTwoSplitDim n) → ℝ → Z.M → ℝ)
    (hy : IsStrongSplittingMap Z.S.base.metric Z.K Z.T Z.tolerance 1 Z.p y)
    (hsmall : Z.tolerance ≤ sliceGradientTolerance n) {a : ℝ} (ha : a ∈ Ioo (1 : ℝ) 2) :
    (∀ j, ∫⁻ x, ENNReal.ofReal (Z.gradSq (Z.T - a) (y j (Z.T - a)) x ^ (2 * n))
        ∂Z.sliceMeasure (Z.T - a) ≤ ENNReal.ofReal (2 ^ (2 * n))) ∧
      ∫⁻ x, ENNReal.ofReal (Z.gradSq (Z.T - a) (Z.radial y (Z.T - a)) x)
        ∂Z.sliceMeasure (Z.T - a) ≤ ENNReal.ofReal (sliceGradientConstant n) := by
  have hn : 2 ≤ n := by
    by_contra h
    exact Z.not_finrank_le_one hdim (by omega)
  let : Nonempty Z.M := ⟨Z.p⟩
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  set δ := Z.tolerance with hδdef
  set ε := sliceGradientBand n with hεdef
  set t := Z.T - a with htdef
  have hδ := Z.tolerance_mem
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hεinv : ε⁻¹ = 4 * n + 4 := by
    simp only [hεdef, sliceGradientBand, inv_inv]
    push_cast
    ring
  have hεpos : 0 < ε := by
    simp only [hεdef, sliceGradientBand]
    positivity
  have hεle : ε ≤ 1 / 12 := by
    simp only [hεdef, sliceGradientBand]
    rw [one_div]
    apply inv_anti₀ (by norm_num)
    push_cast
    linarith
  have hεmem : ε ∈ Ioo (0 : ℝ) 1 := ⟨hεpos, by linarith⟩
  have hsmall' : δ ≤ ε ^ 2 / 2 := hsmall
  have hδle : δ ≤ 1 / 3 := by nlinarith
  have hδinv : 3 ≤ δ⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hδ.1]
    linarith
  -- Time bookkeeping.
  have hstart_le : splittingStart Z.T δ 1 ≤ t := by
    simp only [splittingStart, one_pow, mul_one, htdef]
    linarith [ha.2]
  have htT : t < Z.T := by simp only [htdef]; linarith [ha.1]
  have htδ : t ∈ Icc (splittingStart Z.T δ 1) (splittingEnd Z.T δ 1) := by
    refine ⟨hstart_le, ?_⟩
    simp only [splittingEnd, one_pow, mul_one, htdef]
    linarith [ha.1, hδ.2]
  have htε : t ∈ Icc (splittingStart Z.T ε 1) (splittingEnd Z.T ε 1) := by
    simp only [splittingStart, splittingEnd, one_pow, mul_one, htdef, hεinv]
    constructor <;> linarith [ha.1, ha.2]
  have hcarrier : Icc (splittingStart Z.T δ 1) (splittingEnd Z.T δ 1) ⊆ Z.D.carrier :=
    (Icc_subset_Icc le_rfl (splitting_time_order hδ.1 hδ.2 one_pos).2.le).trans Z.window
  have hprob : IsProbabilityMeasure (Z.sliceMeasure t) :=
    Z.heatKernel.isProbabilityMeasure_conjugate hstart_le htT.le le_rfl Z.p
  have hyc (j : Fin (codimTwoSplitDim n)) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (y j t) :=
    splitting_component_contMDiff (hy.smooth j) htδ
  have hfc : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (Z.potential t) :=
    kernelPotential_contMDiff Z.heatKernel hstart_le htT le_rfl Z.p
  have hgradc (j : Fin (codimTwoSplitDim n)) :
      Continuous (normGradSqFun (Z.S.base.metric t) (y j t)) :=
    normGradSqFun_continuous (Z.S.base.metric t) (hyc j)
  have hfgc : Continuous (normGradSqFun (Z.S.base.metric t) (Z.potential t)) :=
    normGradSqFun_continuous (Z.S.base.metric t) hfc
  have hint {f : Z.M → ℝ} (hf : Continuous f) : Integrable f (Z.sliceMeasure t) :=
    integrable_of_continuous_of_compactSpace _ hf
  have hnn (u : Z.M → ℝ) (m : ℕ) :
      0 ≤ᵐ[Z.sliceMeasure t] fun x => normGradSqFun (Z.S.base.metric t) u x ^ m :=
    Filter.Eventually.of_forall fun x => pow_nonneg (metric_inner_self_nonneg _ _ _) m
  -- The source bounds.
  have hgradMoment (m : ℕ) (hm : 1 ≤ m) (hmp : (2 * m : ℝ) ≤ ε⁻¹) (j : Fin (codimTwoSplitDim n)) :
      (∫ x, normGradSqFun (Z.S.base.metric t) (y j t) x ^ m ∂Z.sliceMeasure t) ≤ (1 + δ) ^ m :=
    hy.gradient_energy_moment_le_on_epsilon_band Z.isSolutionOn Z.heatKernel Z.locallySmooth
      le_rfl le_rfl Z.regularSlab hcarrier hδ.1 hεmem hsmall' one_pos htε hm hmp j
  have hyMoment (j : Fin (codimTwoSplitDim n)) : (∫ x, y j t x ^ 4 ∂Z.sliceMeasure t) ≤ 576 := by
    have h := hy.even_moment_le_on_epsilon_band (m := 2) Z.isSolutionOn Z.heatKernel
      Z.locallySmooth le_rfl le_rfl Z.regularSlab hcarrier hδ.1 hεmem hsmall' one_pos htε
      (by norm_num) (by rw [hεinv]; push_cast; linarith) j
    have hTt : Z.T - t = a := by simp only [htdef]; ring
    rw [hTt] at h
    norm_num at h
    refine h.trans ?_
    have hb0 : 0 ≤ 2 * 3 * a * (1 + δ) := by nlinarith [ha.1, hδ.1]
    have hb1 : 2 * 3 * a * (1 + δ) ≤ 24 := by nlinarith [ha.2, hδ.2, ha.1, hδ.1]
    nlinarith
  have hpotential :
      (∫ x, normGradSqFun (Z.S.base.metric t) (Z.potential t) x ∂Z.sliceMeasure t) ≤ 2 * n := by
    have hR (x : Z.M) : -(n : ℝ) ≤ metricScalarAt (Z.S.base.metric t) x := by
      have hαt : splittingStart Z.T δ 1 < t := by
        simp only [splittingStart, one_pow, mul_one, htdef]
        linarith [ha.2]
      have hh := scalar_lower_bound_from_finite_past Z.S Z.isSolutionOn hαt
        (fun _ hz => Z.slab ⟨hz.1, hz.2.trans htT.le⟩)
        (fun _ hz => Z.regularSlab ⟨hz.1, hz.2.trans htT⟩) x
      rw [hdim, neg_div] at hh
      have hd : 1 ≤ 2 * (t - splittingStart Z.T δ 1) := by
        simp only [splittingStart, one_pow, mul_one, htdef]
        linarith [ha.2]
      have hq : (n : ℝ) / (2 * (t - splittingStart Z.T δ 1)) ≤ n :=
        div_le_self (Nat.cast_nonneg n) hd
      exact le_trans (by linarith) hh
    have h := kernelPotential_gradient_energy_le Z.S Z.isSolutionOn Z.heatKernel Z.locallySmooth
      hstart_le htT le_rfl Z.regularSlab Z.window Z.p hR
    rw [hdim] at h
    have hTt : Z.T - t = a := by simp only [htdef]; ring
    rw [hTt] at h
    refine h.trans ?_
    have : (n : ℝ) / (2 * a) ≤ n := div_le_self (Nat.cast_nonneg n) (by linarith [ha.1])
    linarith
  -- Part 1: the `L^{4n}` bound on `∇yʲ`.
  refine ⟨fun j => ?_, ?_⟩
  · have hm : 1 ≤ 2 * n := by omega
    have hmp : (2 * (2 * n : ℕ) : ℝ) ≤ ε⁻¹ := by rw [hεinv]; push_cast; linarith
    have h := hgradMoment (2 * n) hm hmp j
    change ∫⁻ x, ENNReal.ofReal (normGradSqFun (Z.S.base.metric t) (y j t) x ^ (2 * n))
      ∂Z.sliceMeasure t ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal
      (hint (f := fun x => normGradSqFun (Z.S.base.metric t) (y j t) x ^ (2 * n))
        ((hgradc j).pow _)) (hnn _ _)]
    apply ENNReal.ofReal_le_ofReal
    refine h.trans ?_
    exact pow_le_pow_left₀ (by linarith [hδ.1]) (by linarith [hδ.2]) _
  -- Part 2: the `L²` bound on `∇q`.
  · set F : Z.M → ℝ := normGradSqFun (Z.S.base.metric t) (Z.potential t) with hF
    set P : Fin (codimTwoSplitDim n) → Z.M → ℝ := fun j x => y j t x ^ 4 with hP
    set Q : Fin (codimTwoSplitDim n) → Z.M → ℝ :=
      fun j x => normGradSqFun (Z.S.base.metric t) (y j t) x ^ 2 with hQ
    set G : Z.M → ℝ :=
      fun x => 128 * F x + 4 * (codimTwoSplitDim n : ℝ) * ∑ j, (P j x + Q j x) with hG
    have hpt (x : Z.M) : Z.gradSq t (Z.radial y t) x ≤ G x := by
      have hgrad : gradientFun (Z.S.base.metric t) (Z.radial y t) x =
          (4 * (Z.T - t)) • gradientFun (Z.S.base.metric t) (Z.potential t) x -
            ∑ j, (2 * y j t x) • gradientFun (Z.S.base.metric t) (y j t) x :=
        gradientFun_radial_form (Z.S.base.metric t) (4 * (Z.T - t)) Z.unitEntropy x hfc hyc
      have h := metric_radial_gradient_le (Z.S.base.metric t) x (4 * (Z.T - t))
        (gradientFun (Z.S.base.metric t) (Z.potential t) x) (fun j => y j t x)
        (fun j => gradientFun (Z.S.base.metric t) (y j t) x)
      have hF0 : 0 ≤ F x := metric_inner_self_nonneg _ _ _
      have hTt : Z.T - t = a := by simp only [htdef]; ring
      change (Z.S.base.metric t).inner x (gradientFun (Z.S.base.metric t) (Z.radial y t) x)
        (gradientFun (Z.S.base.metric t) (Z.radial y t) x) ≤ G x
      rw [hgrad]
      refine h.trans ?_
      simp only [hG, hF, hP, hQ, hTt]
      have hc : 2 * (4 * a) ^ 2 ≤ 128 := by nlinarith [ha.1, ha.2]
      have hF' : (Z.S.base.metric t).inner x (gradientFun (Z.S.base.metric t) (Z.potential t) x)
          (gradientFun (Z.S.base.metric t) (Z.potential t) x) =
            normGradSqFun (Z.S.base.metric t) (Z.potential t) x := rfl
      have hQ' (j : Fin (codimTwoSplitDim n)) :
          (Z.S.base.metric t).inner x (gradientFun (Z.S.base.metric t) (y j t) x)
            (gradientFun (Z.S.base.metric t) (y j t) x) =
              normGradSqFun (Z.S.base.metric t) (y j t) x := rfl
      simp only [hF', hQ']
      have hF0' : 0 ≤ normGradSqFun (Z.S.base.metric t) (Z.potential t) x := hF0
      nlinarith
    have hFi : Integrable F (Z.sliceMeasure t) := hint hfgc
    have hPi (j : Fin (codimTwoSplitDim n)) : Integrable (P j) (Z.sliceMeasure t) :=
      hint (((hyc j).continuous).pow 4)
    have hQi (j : Fin (codimTwoSplitDim n)) : Integrable (Q j) (Z.sliceMeasure t) :=
      hint ((hgradc j).pow 2)
    have hPQi (j : Fin (codimTwoSplitDim n)) :
        Integrable (fun x => P j x + Q j x) (Z.sliceMeasure t) :=
      (hPi j).add (hQi j)
    have hSi : Integrable (fun x => ∑ j, (P j x + Q j x)) (Z.sliceMeasure t) :=
      integrable_finsetSum _ fun j _ => hPQi j
    have hGi : Integrable G (Z.sliceMeasure t) :=
      (hFi.const_mul 128).add (hSi.const_mul _)
    have hG0 : 0 ≤ᵐ[Z.sliceMeasure t] G :=
      Filter.Eventually.of_forall fun x =>
        (metric_inner_self_nonneg _ _ _).trans (hpt x)
    have hGint : ∫ x, G x ∂Z.sliceMeasure t =
        128 * ∫ x, F x ∂Z.sliceMeasure t + 4 * (codimTwoSplitDim n : ℝ) * ∑ j,
          ((∫ x, P j x ∂Z.sliceMeasure t) + ∫ x, Q j x ∂Z.sliceMeasure t) := by
      simp only [hG]
      rw [integral_add (hFi.const_mul 128) (hSi.const_mul _), integral_const_mul,
        integral_const_mul, integral_finsetSum _ fun j _ => hPQi j]
      congr 2
      exact Finset.sum_congr rfl fun j _ => integral_add (hPi j) (hQi j)
    calc ∫⁻ x, ENNReal.ofReal (Z.gradSq t (Z.radial y t) x) ∂Z.sliceMeasure t
        ≤ ∫⁻ x, ENNReal.ofReal (G x) ∂Z.sliceMeasure t :=
          lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hpt x)
      _ = ENNReal.ofReal (∫ x, G x ∂Z.sliceMeasure t) :=
          (ofReal_integral_eq_lintegral_ofReal hGi hG0).symm
      _ ≤ ENNReal.ofReal (sliceGradientConstant n) := by
          apply ENNReal.ofReal_le_ofReal
          rw [hGint, sliceGradientConstant]
          have hsum : ∑ j : Fin (codimTwoSplitDim n),
              ((∫ x, P j x ∂Z.sliceMeasure t) + ∫ x, Q j x ∂Z.sliceMeasure t) ≤
                (codimTwoSplitDim n : ℝ) * 580 := by
            calc ∑ j : Fin (codimTwoSplitDim n),
                  ((∫ x, P j x ∂Z.sliceMeasure t) + ∫ x, Q j x ∂Z.sliceMeasure t)
                ≤ ∑ _j : Fin (codimTwoSplitDim n), (576 + 4 : ℝ) := by
                  refine Finset.sum_le_sum fun j _ => add_le_add (hyMoment j) ?_
                  have h := hgradMoment 2 (by norm_num)
                    (by rw [hεinv]; push_cast; linarith) j
                  refine h.trans ?_
                  nlinarith [hδ.1, hδ.2]
              _ = (codimTwoSplitDim n : ℝ) * 580 := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                  norm_num
          have hk : (0 : ℝ) ≤ 4 * (codimTwoSplitDim n : ℝ) := by positivity
          have h1 := mul_le_mul_of_nonneg_left hsum hk
          have h2 : 128 * (∫ x, F x ∂Z.sliceMeasure t) ≤ 128 * (2 * n) := by
            linarith [hpotential]
          linarith

end Gen

/-! ## The statements -/

/-- **`CodimTwoSliceGradientBoundStatementGen` (lines 5950–5954)**, proved. -/
theorem codimTwoSliceGradientBoundGen {E : Type uE} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) :
    CodimTwoSliceGradientBoundStatementGen.{u} E n := by
  intro hdim Y X y htol hy
  refine ⟨max (2 ^ (2 * n)) (sliceGradientConstant n), ?_⟩
  filter_upwards [htol.eventually (eventually_le_nhds (sliceGradientTolerance_pos n))]
    with i hi a ha
  obtain ⟨h1, h2⟩ := (X i).sliceGradient_le hdim (y i) (hy i) hi ha
  exact ⟨fun j => (h1 j).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)),
    h2.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))⟩

/-- **`CodimTwoSliceGradientBoundStatement` (lines 5950–5954)**, proved. -/
theorem codimTwoSliceGradientBound (n : ℕ) : CodimTwoSliceGradientBoundStatement.{u} n := by
  intro Y X y htol hy
  exact codimTwoSliceGradientBoundGen (E := EuclideanSpace ℝ (Fin n)) n
    finrank_euclideanSpace_fin Y (fun i => (X i).toGen) y htol hy

end RicciFlow.Bamler.Structure

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenGramStepChildren
import RicciFlow.Bamler.Structure.OriginalPairGramImprovementProof

/-! # The unit-scale core of the prefix Gram step

Bamler III, arXiv:2009.03243v2, `Lem_transformation_estimates`, induction step
`l → l + 1` at unit scale (dimension four, `l = 1`: `pairUnitCore`). The first `l` rows are
an arbitrary matrix image of a `κ`-strong map; the `l`-row recalibration child
`SplitPrefixCalibrationStatementGen` makes them a strong prefix on a wider band with small
Gram errors on the `η`-band. The checked clipped heat comparison and Gram interpolation
(`transformation_original_clipped_band_bounds`, `transformation_actual_gram_interpolation`,
any dimension and any `m`) give the mixed and last diagonal entries.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Matrix RicciFlow.Bamler.Entropy
open RicciFlow.Geometry.Operator DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology Matrix
open private transformation_actual_gram_interpolation
  transformation_original_clipped_band_bounds from
  RicciFlow.Bamler.Structure.TransformationEstimates
universe u uE
namespace RicciFlow.Bamler.Structure

private local instance {M : Type*} [TopologicalSpace M] : MeasurableSpace M := borel M
private local instance {M : Type*} [TopologicalSpace M] : BorelSpace M := ⟨rfl⟩

/-- Kernel evolution commutes with subtracting a constant. -/
theorem gramStep_evolution_sub_constant {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b)
    {φ : M → ℝ} (hφ : Continuous φ) (c : ℝ) (x : M) :
    kernelEvolution g K s (fun z => φ z - c) t x = kernelEvolution g K s φ t x - c := by
  let : IsProbabilityMeasure (conjugateKernelMeasure g K t x s) :=
    hK.isProbabilityMeasure_conjugate has hst htb x
  have hi : Integrable φ (conjugateKernelMeasure g K t x s) :=
    hφ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [hK.kernelEvolution_eq_integral has hst htb x,
    hK.kernelEvolution_eq_integral has hst htb x, integral_sub hi (integrable_const c)]
  simp only [integral_const, probReal_univ, one_smul]

/-- A band integral of slice integrals is additive over a finite sum. -/
theorem gramStep_band_integral_finset_sum {M : Type*} [MeasurableSpace M]
    {ν : ℝ → Measure M} {s d : ℝ} (hsd : s ≤ d) {ι : Type*} (S : Finset ι)
    (f : ι → ℝ → M → ℝ)
    (hf : ∀ i ∈ S, ∀ t ∈ Icc s d, Integrable (f i t) (ν t))
    (hfi : ∀ i ∈ S, IntervalIntegrable (fun t => ∫ x, f i t x ∂ν t) volume s d) :
    (∫ t in s..d, ∫ x, ∑ i ∈ S, f i t x ∂ν t) =
      ∑ i ∈ S, ∫ t in s..d, ∫ x, f i t x ∂ν t := by
  rw [← intervalIntegral.integral_finsetSum hfi]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hsd] at ht
  exact integral_finsetSum S (fun i hi => hf i hi t ht)

/-- The error functional of the Gram interpolation is bounded by its entries. -/
theorem gramStep_error_functional_le {M : Type*} [MeasurableSpace M]
    {ν : ℝ → Measure M} {s d : ℝ} (hsd : s ≤ d) {l : ℕ}
    (G : ℝ → M → Matrix (Fin (l + 1)) (Fin (l + 1)) ℝ)
    (htest : ∀ Φ : Matrix (Fin (l + 1)) (Fin (l + 1)) ℝ → ℝ, Continuous Φ →
      (∀ t ∈ Icc s d, Integrable (fun x => Φ (G t x)) (ν t)) ∧
      IntervalIntegrable (fun t => ∫ x, Φ (G t x) ∂ν t) volume s d)
    {e₁ e₂ : ℝ}
    (h₁ : ∀ i j : Fin l, (∫ t in s..d, ∫ x,
      |G t x i.castSucc j.castSucc - (if i = j then 1 else 0)| ∂ν t) ≤ e₁)
    (h₂ : ∀ i : Fin l, (∫ t in s..d, ∫ x, |G t x i.castSucc (Fin.last l)| ∂ν t) ≤ e₂) :
    (∫ t in s..d, ∫ x,
      ((∑ i : Fin l, ∑ j : Fin l,
        |G t x i.castSucc j.castSucc - (if i = j then 1 else 0)|) +
        ∑ i : Fin l, |G t x i.castSucc (Fin.last l)|) ∂ν t) ≤
      (l : ℝ) ^ 2 * e₁ + (l : ℝ) * e₂ := by
  have hΦ1 : Continuous (fun B : Matrix (Fin (l + 1)) (Fin (l + 1)) ℝ =>
      ∑ i : Fin l, ∑ j : Fin l, |B i.castSucc j.castSucc - (if i = j then 1 else 0)|) := by
    fun_prop
  have hΦ2 : Continuous (fun B : Matrix (Fin (l + 1)) (Fin (l + 1)) ℝ =>
      ∑ i : Fin l, |B i.castSucc (Fin.last l)|) := by fun_prop
  have hrowc (i : Fin l) : Continuous (fun B : Matrix (Fin (l + 1)) (Fin (l + 1)) ℝ =>
      ∑ j : Fin l, |B i.castSucc j.castSucc - (if i = j then 1 else 0)|) := by fun_prop
  have hentc (i j : Fin l) : Continuous (fun B : Matrix (Fin (l + 1)) (Fin (l + 1)) ℝ =>
      |B i.castSucc j.castSucc - (if i = j then 1 else 0)|) := by fun_prop
  have hmixc (i : Fin l) : Continuous (fun B : Matrix (Fin (l + 1)) (Fin (l + 1)) ℝ =>
      |B i.castSucc (Fin.last l)|) := by fun_prop
  have hsplit := gramStep_band_integral_finset_sum (ν := ν) hsd (Finset.univ : Finset (Fin 2))
    (fun k t x => if k = 0 then
      ∑ i : Fin l, ∑ j : Fin l, |G t x i.castSucc j.castSucc - (if i = j then 1 else 0)|
      else ∑ i : Fin l, |G t x i.castSucc (Fin.last l)|)
    (fun k _ t ht => by
      fin_cases k
      · exact (htest _ hΦ1).1 t ht
      · exact (htest _ hΦ2).1 t ht)
    (fun k _ => by
      fin_cases k
      · exact (htest _ hΦ1).2
      · exact (htest _ hΦ2).2)
  simp only [Fin.sum_univ_two, Fin.isValue, ite_true, one_ne_zero, ite_false] at hsplit
  rw [hsplit]
  have hblock : (∫ t in s..d, ∫ x,
      ∑ i : Fin l, ∑ j : Fin l, |G t x i.castSucc j.castSucc - (if i = j then 1 else 0)|
        ∂ν t) ≤ (l : ℝ) ^ 2 * e₁ := by
    rw [gramStep_band_integral_finset_sum (ν := ν) hsd Finset.univ
      (fun i t x => ∑ j : Fin l, |G t x i.castSucc j.castSucc - (if i = j then 1 else 0)|)
      (fun i _ t ht => (htest _ (hrowc i)).1 t ht)
      (fun i _ => (htest _ (hrowc i)).2)]
    have hinner (i : Fin l) : (∫ t in s..d, ∫ x,
        ∑ j : Fin l, |G t x i.castSucc j.castSucc - (if i = j then 1 else 0)| ∂ν t) ≤
        (l : ℝ) * e₁ := by
      rw [gramStep_band_integral_finset_sum (ν := ν) hsd Finset.univ
        (fun j t x => |G t x i.castSucc j.castSucc - (if i = j then 1 else 0)|)
        (fun j _ t ht => (htest _ (hentc i j)).1 t ht)
        (fun j _ => (htest _ (hentc i j)).2)]
      calc (∑ j : Fin l, ∫ t in s..d, ∫ x,
            |G t x i.castSucc j.castSucc - (if i = j then 1 else 0)| ∂ν t)
          ≤ ∑ _j : Fin l, e₁ := Finset.sum_le_sum (fun j _ => h₁ i j)
        _ = (l : ℝ) * e₁ := by simp
    calc (∑ i : Fin l, ∫ t in s..d, ∫ x,
          ∑ j : Fin l, |G t x i.castSucc j.castSucc - (if i = j then 1 else 0)| ∂ν t)
        ≤ ∑ _i : Fin l, (l : ℝ) * e₁ := Finset.sum_le_sum (fun i _ => hinner i)
      _ = (l : ℝ) ^ 2 * e₁ := by simp only [Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]; ring
  have hmixb : (∫ t in s..d, ∫ x, ∑ i : Fin l, |G t x i.castSucc (Fin.last l)| ∂ν t) ≤
      (l : ℝ) * e₂ := by
    rw [gramStep_band_integral_finset_sum (ν := ν) hsd Finset.univ
      (fun i t x => |G t x i.castSucc (Fin.last l)|)
      (fun i _ t ht => (htest _ (hmixc i)).1 t ht)
      (fun i _ => (htest _ (hmixc i)).2)]
    calc (∑ i : Fin l, ∫ t in s..d, ∫ x, |G t x i.castSucc (Fin.last l)| ∂ν t)
        ≤ ∑ _i : Fin l, e₂ := Finset.sum_le_sum (fun i _ => h₂ i)
      _ = (l : ℝ) * e₂ := by simp
  linarith only [hblock, hmixb]

/-- The block form of the strict Gram improvement of `l + 1` coordinates. -/
theorem gramStep_entries_lt {M : Type*} [MeasurableSpace M]
    {ν : ℝ → Measure M} {s d η : ℝ} {l : ℕ}
    (G : ℝ → M → Matrix (Fin (l + 1)) (Fin (l + 1)) ℝ)
    (hsymm : ∀ t x i j, G t x i j = G t x j i)
    (h₀ : ∀ i j : Fin l, (∫ t in s..d, ∫ x,
      |G t x i.castSucc j.castSucc - (if i = j then 1 else 0)| ∂ν t) < η)
    (h₁ : ∀ i : Fin l, (∫ t in s..d, ∫ x, |G t x i.castSucc (Fin.last l)| ∂ν t) < η)
    (h₂ : (∫ t in s..d, ∫ x, |G t x (Fin.last l) (Fin.last l) - 1| ∂ν t) < η) :
    ∀ i j, (∫ t in s..d, ∫ x, |G t x i j - (if i = j then 1 else 0)| ∂ν t) < η := by
  intro i j
  rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl <;>
    rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
  · simp only [Fin.castSucc_inj]
    exact h₀ i' j'
  · have hne : i'.castSucc ≠ Fin.last l := (Fin.castSucc_lt_last i').ne
    simpa only [hne, ite_false, sub_zero] using h₁ i'
  · have hne : Fin.last l ≠ j'.castSucc := (Fin.castSucc_lt_last j').ne'
    simp only [hne, ite_false]
    have hs (t : ℝ) (x : M) : G t x (Fin.last l) j'.castSucc =
        G t x j'.castSucc (Fin.last l) := hsymm t x _ _
    simp only [sub_zero, hs]
    exact h₁ j'
  · simpa only [ite_true] using h₂

/-- **Unit-scale prefix core.** Unit data on `[-(κ⁻¹), 0]` in dimension `n` whose first `l`
coordinates are a matrix image of a `κ`-strong `l`-map, whose last coordinate has polynomial
old-slice energy, whose `η`-band averaged Gram matrix is the identity and whose Jacobian has
small heat discrepancy from time `-Tlarge` have every `η`-band Gram error strictly below `η`. -/
def PrefixUnitCoreStatementGen (n l : ℕ) : Prop :=
  ∀ η : ℝ, η ∈ Ioo (0 : ℝ) (1 / 10) →
  ∃ Tlarge : ℝ, 2 * η⁻¹ < Tlarge ∧ ∃ e₀ : ℝ, 0 < e₀ ∧
  ∃ b : ℝ, 0 < b ∧ b ≤ η / 2 ∧ b ≤ (2 * Tlarge)⁻¹ ∧
  ∃ κ₀ : ℝ, 0 < κ₀ ∧ κ₀ ≤ b ∧
  ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∀ γ : ℝ, γ ∈ Ioc (0 : ℝ) (1 / 10) →
  ∀ (E : Type uE) (H : Type uE) (M : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M] [I.Boundaryless],
  Module.finrank ℝ E = n →
  ∀ {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J),
  IsSolutionOn S → ∀ K : KernelFunction M,
  IsEvolvingHeatKernel S.base.metric (-(κ⁻¹)) 0 K →
  MetricFamilyLocallySmoothOn S.base.metric (-(κ⁻¹)) 0 →
  Ioo (-(κ⁻¹)) 0 ⊆ J.regular → Icc (-(κ⁻¹)) 0 ⊆ J.carrier →
  ∀ (p : M) (y : Fin (l + 1) → ℝ → M → ℝ),
  (∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry (y i))
    (Icc (-(b⁻¹)) (-b) ×ˢ univ)) →
  (∀ i t, t ∈ Icc (-(b⁻¹)) (-b) → ∀ x,
    HasDerivWithinAt (fun r => y i r x) (sliceLaplacian S.base.metric t (y i t) x)
      (Icc (-(b⁻¹)) (-b)) t) →
  ∀ (w : Fin l → ℝ → M → ℝ) (A : Matrix (Fin l) (Fin l) ℝ),
  (∀ i t, y i.castSucc t = ∑ j, A i j • w j t) →
  IsStrongSplittingMap S.base.metric K 0 κ 1 p w →
  (∀ t ∈ Icc (-(b⁻¹)) (-1),
    (∫ x, normGradSqFun (S.base.metric t) (y (Fin.last l) t) x
      ∂conjugateKernelMeasure S.base.metric K 0 p t) ≤ 10 * |t| ^ γ) →
  let g := S.base.metric
  let ν := fun t => conjugateKernelMeasure g K 0 p t
  let G : ℝ → M → Matrix (Fin (l + 1)) (Fin (l + 1)) ℝ := fun t x i j =>
    (g t).inner x (gradientFun (g t) (y i t) x) (gradientFun (g t) (y j t) x)
  let W := fun t x => Real.sqrt (Matrix.det (G t x))
  (∀ i j, ((η⁻¹ - η)⁻¹ * ∫ t in (-(η⁻¹))..(-η), ∫ x, G t x i j ∂ν t) =
    if i = j then 1 else 0) →
  (∫ t in (-(η⁻¹))..(-η), ∫ x,
    |W t x - kernelEvolution g K (-Tlarge) (W (-Tlarge)) t x| ∂ν t) ≤ e₀ →
  ∀ i j, (∫ t in (-(η⁻¹))..(-η), ∫ x,
    |G t x i j - (if i = j then 1 else 0)| ∂ν t) < η

theorem prefixUnitCoreGen (hcal : SplitPrefixCalibrationStatementGen.{u, uE})
    {n l : ℕ} (hln : l ≤ n) : PrefixUnitCoreStatementGen.{u, uE} n l := by
  intro η hη
  obtain ⟨Cw, hCw, hclip⟩ := transformation_original_clipped_band_bounds.{uE, uE, u} n
  obtain ⟨C, bI, hC, hbI, hinterp⟩ :=
    transformation_actual_gram_interpolation.{uE, uE, u} n η hη
  have hη0 : 0 < η := hη.1
  have hη10 : η < 1 / 10 := hη.2
  have hη1 : η < 1 := hη10.trans (by norm_num)
  have hηinv : 10 < η⁻¹ := by
    have h := one_div_lt_one_div_of_lt hη0 hη10
    rwa [one_div_one_div, one_div] at h
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = η⁻¹ - η := ⟨_, rfl⟩
  have hL9 : 9 < L := by rw [hLdef]; linarith only [hηinv, hη10]
  have hL : 0 < L := by linarith only [hL9]
  have hC0 : 0 < C := by linarith only [hC]
  obtain ⟨N1, hN1def⟩ : ∃ N1 : ℝ, N1 = (l : ℝ) + 1 := ⟨_, rfl⟩
  have hN1 : 1 ≤ N1 := by rw [hN1def]; linarith only [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
  have hN0 : 0 < N1 := by linarith only [hN1]
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = min ((η / (8 * L * C)) ^ 2) (η / L) := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεdef]; exact lt_min (by positivity) (by positivity)
  have hεsqrt : Real.sqrt ε ≤ η / (8 * L * C) := by
    have h : ε ≤ (η / (8 * L * C)) ^ 2 := by rw [hεdef]; exact min_le_left _ _
    calc Real.sqrt ε ≤ Real.sqrt ((η / (8 * L * C)) ^ 2) := Real.sqrt_le_sqrt h
      _ = η / (8 * L * C) := Real.sqrt_sq (by positivity)
  have hεL : L * ε ≤ η := by
    have h : ε ≤ η / L := by rw [hεdef]; exact min_le_right _ _
    rw [le_div_iff₀ hL] at h
    linarith only [h]
  obtain ⟨W0, hW0def⟩ : ∃ W0 : ℝ, W0 = Cw + Real.sqrt (2 / η) := ⟨_, rfl⟩
  have hW0 : 0 < W0 := by rw [hW0def]; positivity
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = ε / (8 * W0 * N1) := ⟨_, rfl⟩
  have hθ : 0 < θ := by rw [hθdef]; positivity
  obtain ⟨Tlarge, hTdef⟩ : ∃ T : ℝ, T = max (2 * η⁻¹ + 1) (θ ^ (-10 : ℝ)) := ⟨_, rfl⟩
  have hT1 : 2 * η⁻¹ + 1 ≤ Tlarge := hTdef ▸ le_max_left _ _
  have hTθ : θ ^ (-10 : ℝ) ≤ Tlarge := hTdef ▸ le_max_right _ _
  have hTη : 2 * η⁻¹ < Tlarge := by linarith only [hT1]
  have hTge1 : 1 ≤ Tlarge := by linarith only [hT1, hηinv]
  have hT0 : 0 < Tlarge := by linarith only [hTge1]
  have hRtail (γ : ℝ) (hγ : γ ∈ Ioc (0 : ℝ) (1 / 10)) :
      2 * (W0 * Tlarge ^ (γ / 2 - 1 / 6)) ≤ ε / (4 * N1) := by
    have h1 : Tlarge ^ (γ / 2 - 1 / 6) ≤ Tlarge ^ (-(1 / 10) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hTge1 (by linarith only [hγ.2])
    have h2 : Tlarge ^ (-(1 / 10) : ℝ) ≤ (θ ^ (-10 : ℝ)) ^ (-(1 / 10) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hTθ (by norm_num)
    have h3 : (θ ^ (-10 : ℝ)) ^ (-(1 / 10) : ℝ) = θ := by
      rw [← Real.rpow_mul hθ.le]; norm_num
    have h4 : Tlarge ^ (γ / 2 - 1 / 6) ≤ θ := h1.trans (h2.trans h3.le)
    calc 2 * (W0 * Tlarge ^ (γ / 2 - 1 / 6)) ≤ 2 * (W0 * θ) := by gcongr
      _ = ε / (4 * N1) := by rw [hθdef]; field_simp; ring
  obtain ⟨bW, hbW, hbWcap, hclip⟩ := hclip η hη Tlarge hTη
  obtain ⟨b, hbdef⟩ : ∃ b : ℝ,
      b = min (min bW bI) (η * (ε / (16 * Tlarge * N1)) ^ 2 / 10) := ⟨_, rfl⟩
  have hb : 0 < b := by rw [hbdef]; exact lt_min (lt_min hbW hbI) (by positivity)
  have hbbW : b ≤ bW := by rw [hbdef]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hbbI : b ≤ bI := by rw [hbdef]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hbsmall : b ≤ η * (ε / (16 * Tlarge * N1)) ^ 2 / 10 := by
    rw [hbdef]; exact min_le_right _ _
  have hbη2 : b ≤ η / 2 := hbbW.trans (hbWcap.trans (min_le_left _ _))
  have hbT : b ≤ (2 * Tlarge)⁻¹ := hbbW.trans (hbWcap.trans (min_le_right _ _))
  have hbη : b ≤ η := by linarith only [hbη2, hη0]
  have hb1 : b < 1 := by linarith only [hbη, hη1]
  have hsq10 : Real.sqrt (10 * b / η) ≤ ε / (16 * Tlarge * N1) := by
    have h : 10 * b / η ≤ (ε / (16 * Tlarge * N1)) ^ 2 := by
      rw [div_le_iff₀ hη0]; linarith only [hbsmall]
    calc Real.sqrt (10 * b / η) ≤ Real.sqrt ((ε / (16 * Tlarge * N1)) ^ 2) :=
          Real.sqrt_le_sqrt h
      _ = ε / (16 * Tlarge * N1) := Real.sqrt_sq (by positivity)
  have hmix (γ : ℝ) (hγ : γ ∈ Ioc (0 : ℝ) (1 / 10)) :
      4 * L * Real.sqrt (10 * b / η) * Tlarge ^ (γ / 2) ≤ L * ε / (4 * N1) := by
    have hTγ : Tlarge ^ (γ / 2) ≤ Tlarge := by
      calc Tlarge ^ (γ / 2) ≤ Tlarge ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hTge1 (by linarith only [hγ.2])
        _ = Tlarge := Real.rpow_one _
    calc 4 * L * Real.sqrt (10 * b / η) * Tlarge ^ (γ / 2)
        ≤ 4 * L * (ε / (16 * Tlarge * N1)) * Tlarge := by gcongr
      _ = L * ε / (4 * N1) := by field_simp; ring
  refine ⟨Tlarge, hTη, L * ε / 4, by positivity, b, hb, hbη2, hbT, ?_⟩
  -- the calibration thresholds
  obtain ⟨εc, hεcdef⟩ : ∃ εc : ℝ, εc = min (η / 2) (L * ε / (2 * ((l : ℝ) ^ 2 + 1))) :=
    ⟨_, rfl⟩
  have hεc : 0 < εc := by rw [hεcdef]; exact lt_min (by positivity) (by positivity)
  have hεcη : εc < η := by
    rw [hεcdef]; exact (min_le_left _ _).trans_lt (by linarith only [hη0])
  have hεcL : (l : ℝ) ^ 2 * εc ≤ L * ε / 2 := by
    have h : εc ≤ L * ε / (2 * ((l : ℝ) ^ 2 + 1)) := by rw [hεcdef]; exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith only [h, hεc, sq_nonneg (l : ℝ)]
  obtain ⟨κb, hκb, hκbb, hcalb⟩ := hcal l η hη b hb hbη b hb
  obtain ⟨κη, hκη, hκηη, hcalη⟩ := hcal l η hη η hη0 le_rfl εc hεc
  refine ⟨min κb κη, lt_min hκb hκη, (min_le_left _ _).trans hκbb, ?_⟩
  intro κ hκ hκκ₀ γ hγ E H M _ _ _ _ I _ _ _ _ _ _ hdim J S hS K hK hg hflow hcarrier
    p y hys hheat w A hyw hw henergy g ν G W hnorm hEband
  have hκb' : κ ≤ κb := hκκ₀.trans (min_le_left _ _)
  have hκη' : κ ≤ κη := hκκ₀.trans (min_le_right _ _)
  have hκb : κ ≤ b := hκb'.trans hκbb
  have hκ1 : κ < 1 := hκb.trans_lt hb1
  have hbinv : b⁻¹ ≤ κ⁻¹ := inv_anti₀ hκ hκb
  have hbinv1 : 1 < b⁻¹ := (one_lt_inv₀ hb).mpr hb1
  have hKb : IsEvolvingHeatKernel g (-(b⁻¹)) 0 K :=
    hK.restrict hg (neg_le_neg hbinv) (by linarith only [hbinv1]) le_rfl
  have hgb : MetricFamilyLocallySmoothOn g (-(b⁻¹)) 0 := hg.mono (neg_le_neg hbinv) le_rfl
  have hflowb : Ioo (-(b⁻¹)) 0 ⊆ J.regular := fun t ht =>
    hflow ⟨(neg_le_neg hbinv).trans_lt ht.1, ht.2⟩
  have hcarb : Icc (-(b⁻¹)) 0 ⊆ J.carrier := fun t ht =>
    hcarrier ⟨(neg_le_neg hbinv).trans ht.1, ht.2⟩
  have hκband : Icc (-(b⁻¹)) (-b) ⊆ Icc (splittingStart 0 κ 1) (splittingEnd 0 κ 1) := by
    simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub]
    exact Icc_subset_Icc (neg_le_neg hbinv) (neg_le_neg hκb)
  have hηord : -(η⁻¹) ≤ -η := by linarith only [hηinv, hη10]
  have hbord : -(b⁻¹) ≤ -b := by linarith only [hbinv1, hb1]
  -- the prefix normalization and the calibration
  have hnormP (i j : Fin l) : ((η⁻¹ - η)⁻¹ * ∫ t in (-(η⁻¹))..(-η), ∫ x,
      (g t).inner x (gradientFun (g t) (y i.castSucc t) x)
        (gradientFun (g t) (y j.castSucc t) x) ∂ν t) = if i = j then 1 else 0 := by
    have h := hnorm i.castSucc j.castSucc
    simp only [Fin.castSucc_inj] at h
    exact h
  have hcb := hcalb κ hκ hκb' E H M I g K hK hg p w hw A (fun i => y i.castSucc) hyw hnormP
  have hcη := hcalη κ hκ hκη' E H M I g K hK hg p w hw A (fun i => y i.castSucc) hyw hnormP
  -- the strong prefix on the `b`-band
  have hbandb : Icc (splittingStart 0 b 1) (splittingEnd 0 b 1) = Icc (-(b⁻¹)) (-b) := by
    simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub]
  have hpre : IsStrongSplittingMap g K 0 b 1 p (fun i : Fin l => y i.castSucc) := by
    refine ⟨fun i => ?_, fun i t ht x => ?_, fun i j => ?_, fun i t ht => ?_⟩
    · rw [hbandb]; exact hys _
    · rw [hbandb] at ht ⊢; exact hheat _ t ht x
    · rw [splittingGramError_eq_ofReal_integral hKb hgb (by rw [splittingStart]; simp) le_rfl
        hb hb1 one_pos p _ (fun i => by rw [hbandb]; exact hys _) i j]
      apply ENNReal.ofReal_le_ofReal
      rw [hbandb, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hbord]
      simp only [inv_one, one_pow, one_mul]
      exact hcb i j
    · rw [hbandb] at ht
      let : IsProbabilityMeasure (ν t) :=
        hKb.isProbabilityMeasure_conjugate ht.1 (by linarith only [ht.2, hb]) le_rfl p
      have hwi (j : Fin l) : Integrable (w j t) (ν t) :=
        (splitting_component_contMDiff (hw.smooth j)
          (hκband ht)).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      change (∫ x, y i.castSucc t x ∂ν t) = 0
      rw [hyw i t]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [integral_finsetSum _ (fun j _ => (hwi j).const_mul _)]
      apply Finset.sum_eq_zero
      intro j _
      rw [integral_const_mul, hw.mean j t (hκband ht), mul_zero]
  -- the clipped heat comparison and the Gram interpolation with `m = l`
  have hrow (i : Fin (l + 1)) :
      ((η⁻¹ - η)⁻¹ * ∫ t in (-(η⁻¹))..(-η), ∫ x, G t x i (Fin.last l) ∂ν t) =
        if i = Fin.last l then 1 else 0 := hnorm i (Fin.last l)
  have hcl := hclip γ hγ b hb (le_min hbbW hbη) E H M I hdim S hS K hKb hgb hflowb hcarb
    p l hln y hys hheat hpre henergy hrow
  have hip := hinterp γ hγ b hb (le_min hbbI hbη) E H M I hdim S hS K hKb hgb hflowb hcarb
    p l hln y hys hheat hpre henergy
    (by simpa only [ite_true] using hrow (Fin.last l))
  dsimp only at hcl hip
  obtain ⟨-, -, -, hOcl, hMcl⟩ := hcl
  obtain ⟨-, -, -, hlast⟩ := hip
  have hRt := hRtail γ hγ
  have hmx := hmix γ hγ
  obtain ⟨a, hadef⟩ : ∃ a : ℝ, a = L⁻¹ * ∫ t in (-(η⁻¹))..(-η), ∫ x, W t x ∂ν t := ⟨_, rfl⟩
  have h2R : 2 * L * (W0 * Tlarge ^ (γ / 2 - 1 / 6)) ≤ L * ε / (4 * N1) := by
    have := mul_le_mul_of_nonneg_left hRt hL.le
    have e : L * (ε / (4 * N1)) = L * ε / (4 * N1) := by ring
    linarith only [this, e]
  have hM' (i : Fin l) : (∫ t in (-(η⁻¹))..(-η), ∫ x, |G t x i.castSucc (Fin.last l)| ∂ν t) ≤
      L * ε / (2 * N1) := by
    have h := (hMcl i).2
    rw [← hLdef, ← hW0def] at h
    have e : L * ε / (4 * N1) + L * ε / (4 * N1) = L * ε / (2 * N1) := by field_simp; ring
    linarith only [h, hmx, h2R, e]
  have hOcl' : (∫ t in (-(η⁻¹))..(-η), ∫ x, |W t x - a| ∂ν t) ≤
      2 * (∫ t in (-(η⁻¹))..(-η), ∫ x,
        |(W t x - a) - kernelEvolution g K (-Tlarge) (fun x => W (-Tlarge) x - a) t x| ∂ν t) +
        2 * L * (W0 * Tlarge ^ (γ / 2 - 1 / 6)) := by
    rw [hadef, hLdef, hW0def]; exact hOcl
  -- the heat discrepancy of the centered Jacobian
  have hTb : Tlarge ≤ b⁻¹ := by
    have h := inv_anti₀ hb hbT
    rw [inv_inv] at h
    linarith only [h, hT0]
  have hTmem : -Tlarge ∈ Icc (-(b⁻¹)) (-b) :=
    ⟨neg_le_neg hTb, neg_le_neg (by linarith only [hb1, hTge1])⟩
  have hbsub : Icc (-(b⁻¹)) (-b) ⊆ Icc (-(b⁻¹)) 0 :=
    Icc_subset_Icc le_rfl (by linarith only [hb])
  have hent (i j : Fin (l + 1)) : Continuous (fun x => G (-Tlarge) x i j) := by
    have hpc := gradient_pairing_continuousOn_family g
      (hgb.contMDiffOn.mono (prod_mono hbsub Subset.rfl)) (y i) (y j) (hys i) (hys j)
    exact hpc.comp_continuous (continuous_const.prodMk continuous_id)
      (fun x => ⟨hTmem, mem_univ x⟩)
  have hWc : Continuous (W (-Tlarge)) :=
    (Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => hent i j)).sqrt
  have hcancel : (∫ t in (-(η⁻¹))..(-η), ∫ x,
      |(W t x - a) - kernelEvolution g K (-Tlarge) (fun x => W (-Tlarge) x - a) t x| ∂ν t) =
      ∫ t in (-(η⁻¹))..(-η), ∫ x,
        |W t x - kernelEvolution g K (-Tlarge) (W (-Tlarge)) t x| ∂ν t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hηord] at ht
    have hst : -Tlarge ≤ t := by linarith only [hTη, ht.1, hηinv]
    have ht0 : t ≤ 0 := by linarith only [ht.2, hη0]
    apply integral_congr_ae
    filter_upwards with x
    rw [gramStep_evolution_sub_constant hKb (neg_le_neg hTb) hst ht0 hWc a x]
    ring_nf
  rw [hcancel] at hOcl'
  -- integrability on the `η`-band
  have hdata := splittingGram_probability_data g K b η p hb hbη hη1 hKb hgb (l + 1) y hys
  dsimp only at hdata
  obtain ⟨-, -, -, -, -, -, -, -, htest⟩ := hdata
  -- the error functional of the interpolation splits into band integrals
  have hD : L⁻¹ * (∫ t in (-(η⁻¹))..(-η), ∫ x,
      ((∑ i : Fin l, ∑ j : Fin l,
        |G t x i.castSucc j.castSucc - (if i = j then 1 else 0)|) +
        ∑ i : Fin l, |G t x i.castSucc (Fin.last l)|) ∂ν t) ≤ ε := by
    have h := gramStep_error_functional_le (ν := ν) hηord G
      (fun Φ hΦ => ⟨(htest Φ hΦ).2.1, (htest Φ hΦ).2.2.1⟩) hcη hM'
    have hmixb : (l : ℝ) * (L * ε / (2 * N1)) ≤ L * ε / 2 := by
      rw [hN1def]
      have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
      have hLε : 0 ≤ L * ε := by positivity
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [hl0, hLε]
    rw [inv_mul_le_iff₀ hL]
    linarith only [h, hmixb, hεcL]
  have hO : L⁻¹ * (∫ t in (-(η⁻¹))..(-η), ∫ x, |W t x - a| ∂ν t) ≤ ε := by
    rw [inv_mul_le_iff₀ hL]
    have hN4 : L * ε / (4 * N1) ≤ L * ε / 4 := by
      apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
      linarith only [hN1]
    linarith only [hOcl', hEband, h2R, hN4, mul_pos hL hε]
  have hlast' : (∫ t in (-(η⁻¹))..(-η), ∫ x, |G t x (Fin.last l) (Fin.last l) - 1| ∂ν t) ≤
      2 * L * C * (Real.sqrt (L⁻¹ * ∫ t in (-(η⁻¹))..(-η), ∫ x,
        ((∑ i : Fin l, ∑ j : Fin l,
          |G t x i.castSucc j.castSucc - (if i = j then 1 else 0)|) +
          ∑ i : Fin l, |G t x i.castSucc (Fin.last l)|) ∂ν t) +
        Real.sqrt (L⁻¹ * ∫ t in (-(η⁻¹))..(-η), ∫ x, |W t x - a| ∂ν t)) := by
    rw [hadef, hLdef]; exact hlast
  -- the entries
  have hmixlt : L * ε / (2 * N1) < η := by
    have h : L * ε / (2 * N1) ≤ L * ε / 2 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith only [hN1])
    linarith only [h, hεL, hη0]
  have h11 : (∫ t in (-(η⁻¹))..(-η), ∫ x, |G t x (Fin.last l) (Fin.last l) - 1| ∂ν t) < η := by
    refine hlast'.trans_lt ?_
    have hsD := (Real.sqrt_le_sqrt hD).trans hεsqrt
    have hsO := (Real.sqrt_le_sqrt hO).trans hεsqrt
    have hk : 0 < 2 * L * C := by positivity
    calc 2 * L * C * (Real.sqrt (L⁻¹ * ∫ t in (-(η⁻¹))..(-η), ∫ x,
          ((∑ i : Fin l, ∑ j : Fin l,
            |G t x i.castSucc j.castSucc - (if i = j then 1 else 0)|) +
            ∑ i : Fin l, |G t x i.castSucc (Fin.last l)|) ∂ν t) +
          Real.sqrt (L⁻¹ * ∫ t in (-(η⁻¹))..(-η), ∫ x, |W t x - a| ∂ν t))
        ≤ 2 * L * C * (η / (8 * L * C) + η / (8 * L * C)) := by gcongr
      _ = η / 2 := by field_simp; ring
      _ < η := by linarith only [hη0]
  exact gramStep_entries_lt G (fun t x i j => (g t).symm x _ _)
    (fun i j => (hcη i j).trans_lt hεcη) (fun i => (hM' i).trans_lt hmixlt) h11

end RicciFlow.Bamler.Structure

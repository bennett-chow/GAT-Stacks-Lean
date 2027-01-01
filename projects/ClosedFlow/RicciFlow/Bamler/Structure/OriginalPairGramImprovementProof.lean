/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.OriginalStoppingGramImprovementProof
import RicciFlow.Bamler.Structure.OriginalRowUnitRescaling
import RicciFlow.Bamler.Structure.OneCoordinateWedgeContinuation
import RicciFlow.Bamler.Structure.OneCoordinateBandCalibration
import RicciFlow.Bamler.Structure.StrongBranchOldSliceEnergy
import RicciFlow.Bamler.Structure.StoppingCostBandError
import RicciFlow.Bamler.Structure.SplittingIntegral
import RicciFlow.Analysis.Heat.Evolving.ConjugateDeviationScaling
import RicciFlow.Geometry.Operator.OrderedDifferentialForm.JacobianParabolicScaling
import RicciFlow.Analysis.Heat.Evolving.MixedEnergy
import RicciFlow.Analysis.Heat.Evolving.MomentComparison
import RicciFlow.Analysis.Heat.Evolving.MomentApproximation

/-! # The pair Gram improvement given a strong first coordinate

Bamler III, arXiv:2009.03243v2, `Lem_transformation_estimates`, induction step
`k = 2`. At a passing radius `r` the `η`-normalized shifted original pair is
rescaled by `c = r⁻²`. At unit scale its first row is a positive multiple of the
`κ`-normalized first coordinate; recalibration gives the first diagonal entry and
a strong first prefix on a wider band. The checked clipped heat comparison and
Gram interpolation then give the mixed and last diagonal entries.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Matrix RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open RicciFlow.Geometry.Operator DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology Matrix
open private transformation_actual_gram_interpolation
  transformation_original_clipped_band_bounds from
  RicciFlow.Bamler.Structure.TransformationEstimates
universe u uE
namespace RicciFlow.Bamler.Structure

section Core
private local instance {M : Type*} [TopologicalSpace M] : MeasurableSpace M := borel M
private local instance {M : Type*} [TopologicalSpace M] : BorelSpace M := ⟨rfl⟩

/-- Kernel evolution commutes with subtracting a constant. -/
private theorem pair_evolution_sub_constant {E H M : Type*} [NormedAddCommGroup E]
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

/-- Additivity of a band integral of slice integrals. -/
private theorem pair_band_integral_add {M : Type*} [MeasurableSpace M]
    {ν : ℝ → Measure M} {s d : ℝ} (hsd : s ≤ d) (f h : ℝ → M → ℝ)
    (hf : ∀ t ∈ Icc s d, Integrable (f t) (ν t)) (hh : ∀ t ∈ Icc s d, Integrable (h t) (ν t))
    (hfi : IntervalIntegrable (fun t => ∫ x, f t x ∂ν t) volume s d)
    (hhi : IntervalIntegrable (fun t => ∫ x, h t x ∂ν t) volume s d) :
    (∫ t in s..d, ∫ x, (f t x + h t x) ∂ν t) =
      (∫ t in s..d, ∫ x, f t x ∂ν t) + ∫ t in s..d, ∫ x, h t x ∂ν t := by
  rw [← intervalIntegral.integral_add hfi hhi]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hsd] at ht
  exact integral_add (hf t ht) (hh t ht)

/-- **Unit-scale pair core.** Four-dimensional unit data on `[-(κ⁻¹), 0]` whose
first coordinate is a multiple of a `κ`-strong rank-one map, whose last coordinate
has polynomial old-slice energy, whose `η`-band averaged Gram matrix is the
identity and whose Jacobian has small heat discrepancy from time `-Tlarge`
have every `η`-band Gram error strictly below `η`. -/
def PairUnitCoreStatement : Prop :=
  ∀ η : ℝ, η ∈ Ioo (0 : ℝ) (1 / 10) →
  ∃ Tlarge : ℝ, 2 * η⁻¹ < Tlarge ∧ ∃ e₀ : ℝ, 0 < e₀ ∧
  ∃ b : ℝ, 0 < b ∧ b ≤ η / 2 ∧ b ≤ (2 * Tlarge)⁻¹ ∧
  ∃ κ₀ : ℝ, 0 < κ₀ ∧ κ₀ ≤ b ∧
  ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∀ γ : ℝ, γ ∈ Ioc (0 : ℝ) (1 / 10) →
  ∀ (E : Type uE) (H : Type uE) (M : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M] [I.Boundaryless],
  Module.finrank ℝ E = 4 →
  ∀ {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J),
  IsSolutionOn S → ∀ K : KernelFunction M,
  IsEvolvingHeatKernel S.base.metric (-(κ⁻¹)) 0 K →
  MetricFamilyLocallySmoothOn S.base.metric (-(κ⁻¹)) 0 →
  Ioo (-(κ⁻¹)) 0 ⊆ J.regular → Icc (-(κ⁻¹)) 0 ⊆ J.carrier →
  ∀ (p : M) (y : Fin 2 → ℝ → M → ℝ),
  (∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry (y i))
    (Icc (-(b⁻¹)) (-b) ×ˢ univ)) →
  (∀ i t, t ∈ Icc (-(b⁻¹)) (-b) → ∀ x,
    HasDerivWithinAt (fun r => y i r x) (sliceLaplacian S.base.metric t (y i t) x)
      (Icc (-(b⁻¹)) (-b)) t) →
  ∀ (w : Fin 1 → ℝ → M → ℝ) (c : ℝ), (∀ t, y 0 t = c • w 0 t) →
  IsStrongSplittingMap S.base.metric K 0 κ 1 p w →
  (∀ t ∈ Icc (-(b⁻¹)) (-1),
    (∫ x, normGradSqFun (S.base.metric t) (y 1 t) x
      ∂conjugateKernelMeasure S.base.metric K 0 p t) ≤ 10 * |t| ^ γ) →
  let g := S.base.metric
  let ν := fun t => conjugateKernelMeasure g K 0 p t
  let G : ℝ → M → Matrix (Fin 2) (Fin 2) ℝ := fun t x i j =>
    (g t).inner x (gradientFun (g t) (y i t) x) (gradientFun (g t) (y j t) x)
  let W := fun t x => Real.sqrt (Matrix.det (G t x))
  (∀ i j, ((η⁻¹ - η)⁻¹ * ∫ t in (-(η⁻¹))..(-η), ∫ x, G t x i j ∂ν t) =
    if i = j then 1 else 0) →
  (∫ t in (-(η⁻¹))..(-η), ∫ x,
    |W t x - kernelEvolution g K (-Tlarge) (W (-Tlarge)) t x| ∂ν t) ≤ e₀ →
  ∀ i j, (∫ t in (-(η⁻¹))..(-η), ∫ x,
    |G t x i j - (if i = j then 1 else 0)| ∂ν t) < η

theorem pairUnitCore : PairUnitCoreStatement.{u, uE} := by
  intro η hη
  obtain ⟨Cw, hCw, hclip⟩ := transformation_original_clipped_band_bounds.{uE, uE, u} 4
  obtain ⟨C, bI, hC, hbI, hinterp⟩ :=
    transformation_actual_gram_interpolation.{uE, uE, u} 4 η hη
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
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = ε / (8 * W0) := ⟨_, rfl⟩
  have hθ : 0 < θ := by rw [hθdef]; positivity
  obtain ⟨Tlarge, hTdef⟩ : ∃ T : ℝ, T = max (2 * η⁻¹ + 1) (θ ^ (-10 : ℝ)) := ⟨_, rfl⟩
  have hT1 : 2 * η⁻¹ + 1 ≤ Tlarge := hTdef ▸ le_max_left _ _
  have hTθ : θ ^ (-10 : ℝ) ≤ Tlarge := hTdef ▸ le_max_right _ _
  have hTη : 2 * η⁻¹ < Tlarge := by linarith only [hT1]
  have hTge1 : 1 ≤ Tlarge := by linarith only [hT1, hηinv]
  have hT0 : 0 < Tlarge := by linarith only [hTge1]
  have hRtail (γ : ℝ) (hγ : γ ∈ Ioc (0 : ℝ) (1 / 10)) :
      2 * (W0 * Tlarge ^ (γ / 2 - 1 / 6)) ≤ ε / 4 := by
    have h1 : Tlarge ^ (γ / 2 - 1 / 6) ≤ Tlarge ^ (-(1 / 10) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hTge1 (by linarith only [hγ.2])
    have h2 : Tlarge ^ (-(1 / 10) : ℝ) ≤ (θ ^ (-10 : ℝ)) ^ (-(1 / 10) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hTθ (by norm_num)
    have h3 : (θ ^ (-10 : ℝ)) ^ (-(1 / 10) : ℝ) = θ := by
      rw [← Real.rpow_mul hθ.le]; norm_num
    have h4 : Tlarge ^ (γ / 2 - 1 / 6) ≤ θ := h1.trans (h2.trans h3.le)
    calc 2 * (W0 * Tlarge ^ (γ / 2 - 1 / 6)) ≤ 2 * (W0 * θ) := by gcongr
      _ = ε / 4 := by rw [hθdef]; field_simp; ring
  obtain ⟨bW, hbW, hbWcap, hclip⟩ := hclip η hη Tlarge hTη
  obtain ⟨b, hbdef⟩ : ∃ b : ℝ, b = min (min bW bI) (η * (ε / (16 * Tlarge)) ^ 2 / 10) :=
    ⟨_, rfl⟩
  have hb : 0 < b := by rw [hbdef]; exact lt_min (lt_min hbW hbI) (by positivity)
  have hbbW : b ≤ bW := by rw [hbdef]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hbbI : b ≤ bI := by rw [hbdef]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hbsmall : b ≤ η * (ε / (16 * Tlarge)) ^ 2 / 10 := by rw [hbdef]; exact min_le_right _ _
  have hbη2 : b ≤ η / 2 := hbbW.trans (hbWcap.trans (min_le_left _ _))
  have hbT : b ≤ (2 * Tlarge)⁻¹ := hbbW.trans (hbWcap.trans (min_le_right _ _))
  have hbη : b ≤ η := by linarith only [hbη2, hη0]
  have hb1 : b < 1 := by linarith only [hbη, hη1]
  have hsq10 : Real.sqrt (10 * b / η) ≤ ε / (16 * Tlarge) := by
    have h : 10 * b / η ≤ (ε / (16 * Tlarge)) ^ 2 := by
      rw [div_le_iff₀ hη0]; linarith only [hbsmall]
    calc Real.sqrt (10 * b / η) ≤ Real.sqrt ((ε / (16 * Tlarge)) ^ 2) := Real.sqrt_le_sqrt h
      _ = ε / (16 * Tlarge) := Real.sqrt_sq (by positivity)
  have hmix (γ : ℝ) (hγ : γ ∈ Ioc (0 : ℝ) (1 / 10)) :
      4 * L * Real.sqrt (10 * b / η) * Tlarge ^ (γ / 2) ≤ L * ε / 4 := by
    have hTγ : Tlarge ^ (γ / 2) ≤ Tlarge := by
      calc Tlarge ^ (γ / 2) ≤ Tlarge ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hTge1 (by linarith only [hγ.2])
        _ = Tlarge := Real.rpow_one _
    calc 4 * L * Real.sqrt (10 * b / η) * Tlarge ^ (γ / 2)
        ≤ 4 * L * (ε / (16 * Tlarge)) * Tlarge := by gcongr
      _ = L * ε / 4 := by field_simp; ring
  have hLb : 0 ≤ (b⁻¹ - b) / L := by
    have : 1 < b⁻¹ := (one_lt_inv₀ hb).mpr hb1
    exact div_nonneg (by linarith only [this, hb1]) hL.le
  refine ⟨Tlarge, hTη, L * ε / 4, by positivity, b, hb, hbη2, hbT, ?_⟩
  obtain ⟨κ₀, hκ₀def⟩ : ∃ κ₀ : ℝ,
      κ₀ = min (min (L * ε / 16) (η / 8)) (b / (2 * (1 + (b⁻¹ - b) / L))) := ⟨_, rfl⟩
  have hκ₀b : κ₀ ≤ b := by
    rw [hκ₀def]
    refine (min_le_right _ _).trans (div_le_self hb.le ?_)
    linarith only [hLb]
  have hκ₀ : 0 < κ₀ := by
    rw [hκ₀def]; exact lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  refine ⟨κ₀, hκ₀, hκ₀b, ?_⟩
  intro κ hκ hκκ₀ γ hγ E H M _ _ _ _ I _ _ _ _ _ _ hdim J S hS K hK hg hflow hcarrier
    p y hys hheat w c hyw hw henergy g ν G W hnorm hEband
  have hκb : κ ≤ b := hκκ₀.trans hκ₀b
  have hκ1 : κ < 1 := hκb.trans_lt hb1
  have hκη : κ ≤ η := hκb.trans hbη
  have hκ₀8 : κ₀ ≤ η / 8 := by rw [hκ₀def]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hκ₀ε : κ₀ ≤ L * ε / 16 := by
    rw [hκ₀def]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hκ₀c : κ₀ ≤ b / (2 * (1 + (b⁻¹ - b) / L)) := by rw [hκ₀def]; exact min_le_right _ _
  have hκη8 : κ ≤ η / 8 := hκκ₀.trans hκ₀8
  have hκLε : κ ≤ L * ε / 16 := hκκ₀.trans hκ₀ε
  have hκcal : κ ≤ b / (2 * (1 + (b⁻¹ - b) / L)) := hκκ₀.trans hκ₀c
  have hbudget : κ ≤ (η⁻¹ - η) / 2 := by rw [← hLdef]; linarith only [hκη8, hη10, hL9]
  have hbinv : b⁻¹ ≤ κ⁻¹ := inv_anti₀ hκ hκb
  have hbinv1 : 1 < b⁻¹ := (one_lt_inv₀ hb).mpr hb1
  have hKb : IsEvolvingHeatKernel g (-(b⁻¹)) 0 K :=
    hK.restrict hg (neg_le_neg hbinv) (by linarith only [hbinv1]) le_rfl
  have hgb : MetricFamilyLocallySmoothOn g (-(b⁻¹)) 0 := hg.mono (neg_le_neg hbinv) le_rfl
  have hflowb : Ioo (-(b⁻¹)) 0 ⊆ J.regular := fun t ht =>
    hflow ⟨(neg_le_neg hbinv).trans_lt ht.1, ht.2⟩
  have hcarb : Icc (-(b⁻¹)) 0 ⊆ J.carrier := fun t ht =>
    hcarrier ⟨(neg_le_neg hbinv).trans ht.1, ht.2⟩
  have hκstart : -(κ⁻¹) ≤ splittingStart 0 κ 1 := by
    simp only [splittingStart, one_pow, mul_one, zero_sub, le_refl]
  have hκband : Icc (-(b⁻¹)) (-b) ⊆ Icc (splittingStart 0 κ 1) (splittingEnd 0 κ 1) := by
    simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub]
    exact Icc_subset_Icc (neg_le_neg hbinv) (neg_le_neg hκb)
  have hηband : Icc (-(η⁻¹)) (-η) ⊆ Icc (-(b⁻¹)) (-b) :=
    Icc_subset_Icc (neg_le_neg (inv_anti₀ hb hbη)) (neg_le_neg hbη)
  have hηord : -(η⁻¹) ≤ -η := by linarith only [hηinv, hη10]
  -- the first coordinate is `c` times the `κ` coordinate
  have hwd (t : ℝ) (ht : t ∈ Icc (-(b⁻¹)) (-b)) (x : M) :
      MDifferentiableAt I 𝓘(ℝ) (w 0 t) x :=
    (splitting_component_contMDiff (hw.smooth 0) (hκband ht)).mdifferentiableAt (by simp)
  have hG00 (t : ℝ) (ht : t ∈ Icc (-(b⁻¹)) (-b)) (x : M) :
      G t x 0 0 = c ^ 2 * normGradSqFun (g t) (w 0 t) x := by
    change (g t).inner x (gradientFun (g t) (y 0 t) x) (gradientFun (g t) (y 0 t) x) = _
    rw [hyw t, gradientFun_const_smul (g t) c (hwd t ht x)]
    simp only [map_smul, smul_apply, smul_eq_mul]
    change c * (c * normGradSqFun (g t) (w 0 t) x) = _
    ring
  have hnormalize : c ^ 2 * ((η⁻¹ - η)⁻¹ * ∫ t in (-(η⁻¹))..(-η), ∫ x,
      normGradSqFun (g t) (w 0 t) x ∂ν t) = 1 := by
    have h := hnorm 0 0
    simp only [ite_true] at h
    rw [← h, mul_left_comm, ← intervalIntegral.integral_const_mul]
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hηord] at ht
    dsimp only
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    exact (hG00 t (hηband ht) x).symm
  -- recalibration on the `b`-band and on the `η`-band
  have hcalb := one_coordinate_calibrated_subband_gram_error_le (θ := b) hw hK hg hκstart
    le_rfl hκ hκb hbη hη1 hbudget hnormalize
  have hcalη := one_coordinate_calibrated_subband_gram_error_le (θ := η) hw hK hg hκstart
    le_rfl hκ hκη le_rfl hη1 hbudget hnormalize
  have hyw' (t : ℝ) : normGradSqFun (g t) (y 0 t) = normGradSqFun (g t) (c • w 0 t) := by
    rw [hyw t]
  have hbord : -(b⁻¹) ≤ -b := by linarith only [hbinv1, hb1]
  have hcalb' : (∫ t in (-(b⁻¹))..(-b), ∫ x, |normGradSqFun (g t) (y 0 t) x - 1| ∂ν t) ≤ b := by
    simp only [hyw']
    refine hcalb.2.trans ?_
    rw [← hLdef]
    have h2 : 0 < 2 * (1 + (b⁻¹ - b) / L) := by linarith only [hLb]
    have h := (le_div_iff₀ h2).mp hκcal
    linarith only [h]
  have h00 : (∫ t in (-(η⁻¹))..(-η), ∫ x,
      |G t x 0 0 - (if (0 : Fin 2) = 0 then 1 else 0)| ∂ν t) < η := by
    simp only [ite_true]
    change (∫ t in (-(η⁻¹))..(-η), ∫ x, |normGradSqFun (g t) (y 0 t) x - 1| ∂ν t) < η
    simp only [hyw']
    refine hcalη.2.trans_lt ?_
    rw [div_self (by rw [← hLdef]; exact hL.ne')]
    linarith only [hκη8, hη0]
  -- the strong first prefix on the `b`-band
  have hbandb : Icc (splittingStart 0 b 1) (splittingEnd 0 b 1) = Icc (-(b⁻¹)) (-b) := by
    simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub]
  have hpre : IsStrongSplittingMap g K 0 b 1 p (fun i : Fin 1 => y i.castSucc) := by
    refine ⟨fun i => ?_, fun i t ht x => ?_, fun i j => ?_, fun i t ht => ?_⟩
    · rw [hbandb]; exact hys _
    · rw [hbandb] at ht ⊢; exact hheat _ t ht x
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      obtain rfl : j = 0 := Subsingleton.elim _ _
      rw [splittingGramError_eq_ofReal_integral hKb hgb (by rw [splittingStart]; simp) le_rfl
        hb hb1 one_pos p _ (fun i => by rw [hbandb]; exact hys _) 0 0]
      apply ENNReal.ofReal_le_ofReal
      rw [hbandb, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hbord]
      simp only [inv_one, one_pow, one_mul, ite_true]
      exact hcalb'
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      rw [hbandb] at ht
      change (∫ x, y 0 t x ∂ν t) = 0
      rw [hyw t]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [integral_const_mul, hw.mean 0 t (hκband ht), mul_zero]
  -- the clipped heat comparison and the Gram interpolation with `m = 1`
  have hrow (i : Fin (1 + 1)) :
      ((η⁻¹ - η)⁻¹ * ∫ t in (-(η⁻¹))..(-η), ∫ x, G t x i (Fin.last 1) ∂ν t) =
        if i = Fin.last 1 then 1 else 0 := hnorm i (Fin.last 1)
  have hcl := hclip γ hγ b hb (le_min hbbW hbη) E H M I hdim S hS K hKb hgb hflowb hcarb
    p 1 (by norm_num) y hys hheat hpre henergy hrow
  have hip := hinterp γ hγ b hb (le_min hbbI hbη) E H M I hdim S hS K hKb hgb hflowb hcarb
    p 1 (by norm_num) y hys hheat hpre henergy
    (by simpa only [ite_true] using hrow (Fin.last 1))
  dsimp only at hcl hip
  obtain ⟨-, -, -, hOcl, hMcl⟩ := hcl
  obtain ⟨-, -, -, hlast⟩ := hip
  simp only [Fin.sum_univ_one, Fin.castSucc_zero, ite_true] at hlast
  have hM := (hMcl 0).2
  have hRt := hRtail γ hγ
  have hmx := hmix γ hγ
  obtain ⟨a, hadef⟩ : ∃ a : ℝ, a = L⁻¹ * ∫ t in (-(η⁻¹))..(-η), ∫ x, W t x ∂ν t := ⟨_, rfl⟩
  have hM' : (∫ t in (-(η⁻¹))..(-η), ∫ x, |G t x 0 1| ∂ν t) ≤
      4 * L * Real.sqrt (10 * b / η) * Tlarge ^ (γ / 2) +
        2 * L * (W0 * Tlarge ^ (γ / 2 - 1 / 6)) := by
    rw [hLdef, hW0def]; exact hM
  have hOcl' : (∫ t in (-(η⁻¹))..(-η), ∫ x, |W t x - a| ∂ν t) ≤
      2 * (∫ t in (-(η⁻¹))..(-η), ∫ x,
        |(W t x - a) - kernelEvolution g K (-Tlarge) (fun x => W (-Tlarge) x - a) t x| ∂ν t) +
        2 * L * (W0 * Tlarge ^ (γ / 2 - 1 / 6)) := by
    rw [hadef, hLdef, hW0def]; exact hOcl
  have hlast' : (∫ t in (-(η⁻¹))..(-η), ∫ x, |G t x 1 1 - 1| ∂ν t) ≤
      2 * L * C * (Real.sqrt (L⁻¹ * ∫ t in (-(η⁻¹))..(-η), ∫ x,
        (|G t x 0 0 - 1| + |G t x 0 1|) ∂ν t) +
        Real.sqrt (L⁻¹ * ∫ t in (-(η⁻¹))..(-η), ∫ x, |W t x - a| ∂ν t)) := by
    rw [hadef, hLdef]; exact hlast
  -- the heat discrepancy of the centered Jacobian
  have hTb : Tlarge ≤ b⁻¹ := by
    have h := inv_anti₀ hb hbT
    rw [inv_inv] at h
    linarith only [h, hT0]
  have hTmem : -Tlarge ∈ Icc (-(b⁻¹)) (-b) :=
    ⟨neg_le_neg hTb, neg_le_neg (by linarith only [hb1, hTge1])⟩
  have hbsub : Icc (-(b⁻¹)) (-b) ⊆ Icc (-(b⁻¹)) 0 :=
    Icc_subset_Icc le_rfl (by linarith only [hb])
  have hent (i j : Fin 2) : Continuous (fun x => G (-Tlarge) x i j) := by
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
    rw [pair_evolution_sub_constant hKb (neg_le_neg hTb) hst ht0 hWc a x]
    ring_nf
  rw [hcancel] at hOcl'
  -- integrability on the `η`-band
  have hdata := splittingGram_probability_data g K b η p hb hbη hη1 hKb hgb 2 y hys
  dsimp only at hdata
  obtain ⟨-, -, -, -, -, -, -, -, htest⟩ := hdata
  have hΦ00 : Continuous (fun A : Matrix (Fin 2) (Fin 2) ℝ => |A 0 0 - 1|) := by fun_prop
  have hΦ01 : Continuous (fun A : Matrix (Fin 2) (Fin 2) ℝ => |A 0 1|) := by fun_prop
  obtain ⟨-, hi00, hii00, -⟩ := htest _ hΦ00
  obtain ⟨-, hi01, hii01, -⟩ := htest _ hΦ01
  have hsplitD := pair_band_integral_add (ν := ν) hηord (fun t x => |G t x 0 0 - 1|)
    (fun t x => |G t x 0 1|) hi00 hi01 hii00 hii01
  -- the first diagonal entry
  have h00le : (∫ t in (-(η⁻¹))..(-η), ∫ x, |G t x 0 0 - 1| ∂ν t) ≤ 4 * κ := by
    change (∫ t in (-(η⁻¹))..(-η), ∫ x, |normGradSqFun (g t) (y 0 t) x - 1| ∂ν t) ≤ 4 * κ
    simp only [hyw']
    refine hcalη.2.trans_eq ?_
    rw [div_self (by rw [← hLdef]; exact hL.ne')]
    ring
  -- the mixed entries
  have hmixle : (∫ t in (-(η⁻¹))..(-η), ∫ x, |G t x 0 1| ∂ν t) ≤ L * ε / 2 := by
    have h2 : 2 * L * (W0 * Tlarge ^ (γ / 2 - 1 / 6)) ≤ L * (ε / 4) := by
      have := mul_le_mul_of_nonneg_left hRt hL.le
      linarith only [this]
    linarith only [hM', hmx, h2]
  have h01 : (∫ t in (-(η⁻¹))..(-η), ∫ x,
      |G t x 0 1 - (if (0 : Fin 2) = 1 then 1 else 0)| ∂ν t) < η := by
    have hne : ((0 : Fin 2) = 1) = False := by simp
    simp only [hne, ite_false, sub_zero]
    linarith only [hmixle, hεL, hη0]
  have hsymm (t : ℝ) (x : M) : G t x 1 0 = G t x 0 1 := (g t).symm x _ _
  have h10 : (∫ t in (-(η⁻¹))..(-η), ∫ x,
      |G t x 1 0 - (if (1 : Fin 2) = 0 then 1 else 0)| ∂ν t) < η := by
    have hne : ((1 : Fin 2) = 0) = False := by simp
    simp only [hne, ite_false, sub_zero, hsymm]
    linarith only [hmixle, hεL, hη0]
  -- the last diagonal entry
  have hD : L⁻¹ * (∫ t in (-(η⁻¹))..(-η), ∫ x, (|G t x 0 0 - 1| + |G t x 0 1|) ∂ν t) ≤ ε := by
    rw [hsplitD, inv_mul_le_iff₀ hL]
    linarith only [h00le, hmixle, hκLε, mul_pos hL hε]
  have hO : L⁻¹ * (∫ t in (-(η⁻¹))..(-η), ∫ x, |W t x - a| ∂ν t) ≤ ε := by
    rw [inv_mul_le_iff₀ hL]
    have h2 : 2 * L * (W0 * Tlarge ^ (γ / 2 - 1 / 6)) ≤ L * (ε / 4) := by
      have := mul_le_mul_of_nonneg_left hRt hL.le
      linarith only [this]
    linarith only [hOcl', hEband, h2, mul_pos hL hε]
  have h11 : (∫ t in (-(η⁻¹))..(-η), ∫ x,
      |G t x 1 1 - (if (1 : Fin 2) = 1 then 1 else 0)| ∂ν t) < η := by
    simp only [ite_true]
    refine hlast'.trans_lt ?_
    have hsD := (Real.sqrt_le_sqrt hD).trans hεsqrt
    have hsO := (Real.sqrt_le_sqrt hO).trans hεsqrt
    have hk : 0 < 2 * L * C := by positivity
    calc 2 * L * C * (Real.sqrt (L⁻¹ * ∫ t in (-(η⁻¹))..(-η), ∫ x,
          (|G t x 0 0 - 1| + |G t x 0 1|) ∂ν t) +
          Real.sqrt (L⁻¹ * ∫ t in (-(η⁻¹))..(-η), ∫ x, |W t x - a| ∂ν t))
        ≤ 2 * L * C * (η / (8 * L * C) + η / (8 * L * C)) := by gcongr
      _ = η / 2 := by field_simp; ring
      _ < η := by linarith only [hη0]
  intro i j
  fin_cases i <;> fin_cases j
  exacts [h00, h01, h10, h11]

end Core

section Physical
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] in
private theorem pair_slice_mdifferentiable {J : Set ℝ} {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) (J ×ˢ univ))
    {τ : ℝ} (hτ : τ ∈ J) : MDifferentiable I 𝓘(ℝ, ℝ) (u τ) := by
  have h : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u τ) := by
    apply contMDiffOn_univ.mp
    exact hu.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ _ ↦ ⟨hτ, mem_univ _⟩)
  exact h.mdifferentiable (by simp)

/-- The unit-scale slice energy of rescaled coordinates is the physical one. -/
private theorem pair_unit_slice_normGradSq (g : ℝ → SmoothRiemannianMetric I M)
    (K : KernelFunction M) {c : ℝ} (hc : 0 < c) (t : ℝ) (q : M) {ι : Type*}
    (w : ι → ℝ → M → ℝ) (i : ι) (s : ℝ)
    (hw : ∀ x, MDifferentiableAt I 𝓘(ℝ) (w i (t + s / c)) x) :
    (∫ x, normGradSqFun (rescaledMetricFamily g c hc t s)
        (rescaledSplittingCoordinates c t w i s) x
      ∂conjugateKernelMeasure (rescaledMetricFamily g c hc t)
        (rescaledKernel (Module.finrank ℝ E) K c t) 0 q s) =
      ∫ x, normGradSqFun (g (t + s / c)) (w i (t + s / c)) x
        ∂conjugateKernelMeasure g K t q (t + s / c) := by
  have hμ := conjugateKernelMeasure_rescaled g K hc t t (t + s / c) q
  have hback : c * (t + s / c - t) = s := by
    rw [add_sub_cancel_left, mul_div_cancel₀ _ hc.ne']
  rw [hback, sub_self, mul_zero] at hμ
  rw [hμ]
  apply integral_congr_ae
  filter_upwards with x
  exact rescaled_gradient_pairing g hc t w s x i i (hw x) (hw x)

omit [T2Space M] [CompactSpace M] in
/-- The actual two-Jacobian is the square root of the gradient Gram determinant. -/
private theorem pair_U2_eq_sqrt_det (g : ℝ → SmoothRiemannianMetric I M)
    (Y : Fin 2 → ℝ → M → ℝ) (τ : ℝ) (x : M) :
    regularizedOrderedTwoJacobian g Y 0 τ x =
      Real.sqrt (Matrix.det (fun k l : Fin 2 => (g τ).inner x
        (gradientFun (g τ) (Y k τ) x) (gradientFun (g τ) (Y l τ) x))) := by
  unfold regularizedOrderedTwoJacobian
  rw [normSq_orderedDifferentialTensor_two_div_two_eq_gradient_gram]
  erw [Matrix.det_fin_two]
  simp only [zero_pow (by decide : 2 ≠ 0), add_zero]
  congr 1
  rw [(g τ).symm x (gradientFun (g τ) (Y 1 τ) x) (gradientFun (g τ) (Y 0 τ) x)]
  ring

end Physical

section Mass
private local instance {M : Type*} [TopologicalSpace M] : MeasurableSpace M := borel M
private local instance {M : Type*} [TopologicalSpace M] : BorelSpace M := ⟨rfl⟩

/-- **Jacobian mass on a strong branch.** On a strong normalized branch of the
shifted pair over `[r, R]` with Gram errors at most `η`, the normalizer at the
bottom scale times the half-age Jacobian integral at the top scale is at most
`2 (R / r)² R²`. (Relative growth of the normalizers, `det P ≤ ‖P‖²` for a
`2 × 2` lower triangular `P`, and `√(det G) ≤ tr G / 2` on the top band.) -/
def PairJacobianMassStatement : Prop :=
  ∃ η₁ : ℝ, 0 < η₁ ∧ ∀ η : ℝ, 0 < η → η ≤ η₁ →
  ∀ (E : Type uE) (M : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M],
  ∀ (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (K : KernelFunction M) (a b T r R : ℝ),
  IsEvolvingHeatKernel g a b K → MetricFamilyLocallySmoothOn g a b →
  a ≤ splittingStart T (η / 4) R → T ≤ b → 0 < r → r ≤ R →
  ∀ (q : M) (y : Fin 2 → ℝ → M → ℝ),
  (∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (y i))
    (Icc (splittingStart T (η / 4) R) T ×ˢ univ)) →
  (∀ r' ∈ Icc r R, ∃ Q : Matrix (Fin 2) (Fin 2) ℝ,
    IsPositiveLowerGramNormalizer
      (averagedSplittingGram g K T η r' q (poleShiftedCoordinates y T q)) Q ∧
    IsStrongSplittingMap g K T η r' q (splittingLinearAction Q (poleShiftedCoordinates y T q)) ∧
    ∀ i j, transformedSplittingGramError g K T η r' q (poleShiftedCoordinates y T q) Q i j ≤
      η) →
  ∀ B : Matrix (Fin 2) (Fin 2) ℝ,
  IsPositiveLowerGramNormalizer
    (averagedSplittingGram g K T η r q (poleShiftedCoordinates y T q)) B →
  Matrix.det B * (∫ v in (T - R ^ 2)..(T - R ^ 2 / 2), ∫ x,
    regularizedOrderedTwoJacobian g y 0 v x ∂conjugateKernelMeasure g K T q v) ≤
    2 * (R / r) ^ 2 * R ^ 2

theorem pairJacobianMass : PairJacobianMassStatement.{u, uE} := by
  classical
  obtain ⟨ηG, hηG, hηG10, hgrowth⟩ :=
    positiveLowerSplittingGramNormalizer_relative_growth_of_strong_branch.{uE, uE, u} 2
  refine ⟨min ηG (1 / 2), lt_min hηG (by norm_num), ?_⟩
  intro η hη hηη₁ E M _ _ _ _ _ _ _ _ g K a b T r R hK hg ha hTb hr hrR q y hy hbr B hB
  have hηG' : η ≤ ηG := hηη₁.trans (min_le_left _ _)
  have hη2 : η ≤ 1 / 2 := hηη₁.trans (min_le_right _ _)
  have hη1 : η < 1 := by linarith only [hη2]
  have hR : 0 < R := hr.trans_le hrR
  have hR2 : 0 < R ^ 2 := by positivity
  let z := poleShiftedCoordinates y T q
  have hz (i : Fin 2) : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (z i)) (Icc (splittingStart T (η / 4) R) T ×ˢ univ) :=
    (hy i).sub contMDiffOn_const
  obtain ⟨Q, hQn, hQs, -⟩ := hbr R ⟨hrR, le_rfl⟩
  have hgr := hgrowth η hη hηG' (η / 4) (by positivity) le_rfl E E M 𝓘(ℝ, E) g K a b T R
    hK hg ha hTb hR q 2 le_rfl z hz r R hr hrR le_rfl B Q hB hQn
    (fun r' hr' => by
      obtain ⟨Q', h1, h2, -⟩ := hbr r' hr'
      exact ⟨Q', h1, h2⟩)
  -- the relative matrix
  let : Invertible Q := invertibleOfRightInverse Q
    (averagedSplittingGram g K T η R q z * Q.transpose)
    (by simpa only [Matrix.mul_assoc] using hQn.2.2)
  let P := B * Q⁻¹
  have hBPQ : B = P * Q := by
    simp only [P, Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.mul_one]
  have hPl : P.IsLowerTriangular :=
    hB.1.mul (Matrix.blockTriangular_inv_of_blockTriangular hQn.1)
  set N := ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) P‖ with hN
  have hdetP : P.det ≤ N ^ 2 := by
    have hP01 : P 0 1 = 0 := hPl (by decide : (0 : Fin 2) < 1)
    rw [Matrix.det_fin_two, hP01, zero_mul, sub_zero]
    have h0 := abs_entry_le_toEuclideanCLM_norm P 0 0
    have h1 := abs_entry_le_toEuclideanCLM_norm P 1 1
    calc P 0 0 * P 1 1 ≤ |P 0 0| * |P 1 1| := by
          rw [← abs_mul]; exact le_abs_self _
      _ ≤ N * N := mul_le_mul h0 h1 (abs_nonneg _) (norm_nonneg _)
      _ = N ^ 2 := by ring
  have hRr : 1 ≤ R / r := by rw [le_div_iff₀ hr]; linarith only [hrR]
  have hN2 : N ^ 2 ≤ 2 * (R / r) ^ 2 := by
    have hNle : N ≤ Real.rpow 2 η * Real.rpow (R / r) η := hgr.1
    simp only [Real.rpow_eq_pow] at hNle
    have h2 : (2 : ℝ) ^ η ≤ Real.sqrt 2 := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hη2
    have h2' : ((2 : ℝ) ^ η) ^ 2 ≤ 2 := by
      have := pow_le_pow_left₀ (by positivity) h2 2
      rwa [Real.sq_sqrt (by norm_num)] at this
    have hx : (R / r) ^ η ≤ R / r := by
      calc (R / r) ^ η ≤ (R / r) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hRr (by linarith only [hη2])
        _ = R / r := Real.rpow_one _
    calc N ^ 2 ≤ ((2 : ℝ) ^ η * (R / r) ^ η) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hNle 2
      _ = ((2 : ℝ) ^ η) ^ 2 * ((R / r) ^ η) ^ 2 := mul_pow _ _ _
      _ ≤ 2 * (R / r) ^ 2 := by gcongr
  -- the top band
  let s := T - R ^ 2
  let d := T - R ^ 2 / 2
  have hsd : s ≤ d := by dsimp only [s, d]; linarith only [hR2]
  have hdT : d < T := by dsimp only [d]; linarith only [hR2]
  have hηinv : 2 ≤ η⁻¹ := by rw [inv_eq_one_div, le_div_iff₀ hη]; linarith only [hη2]
  have hstartE : splittingStart T (η / 4) R ≤ s := by
    dsimp only [s, splittingStart]
    rw [inv_div]
    have : R ^ 2 ≤ 4 / η * R ^ 2 := by
      have h4 : 1 ≤ 4 / η := by rw [le_div_iff₀ hη]; linarith only [hη2]
      nlinarith only [h4, hR2]
    linarith only [this]
  have hsubE : Icc s d ⊆ Icc (splittingStart T (η / 4) R) T :=
    Icc_subset_Icc hstartE hdT.le
  have hsub : Icc s d ⊆ Icc a b := fun t ht =>
    ⟨ha.trans (hstartE.trans ht.1), (ht.2.trans hdT.le).trans hTb⟩
  have has : a ≤ s := ha.trans hstartE
  let W := splittingLinearAction Q z
  have hWs (i : Fin 2) : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (W i)) (Icc s d ×ˢ univ) :=
    splittingLinearAction_contMDiffOn z Q (fun i => (hz i).mono (prod_mono hsubE Subset.rfl)) i
  have hmetric := hg.contMDiffOn.mono (prod_mono hsub Subset.rfl)
  have hpc (i j : Fin 2) := gradient_pairing_continuousOn_family g hmetric (W i) (W j)
    (hWs i) (hWs j)
  have hU2W (t : ℝ) (x : M) : regularizedOrderedTwoJacobian g W 0 t x =
      Real.sqrt ((g t).inner x (gradientFun (g t) (W 0 t) x) (gradientFun (g t) (W 0 t) x) *
        (g t).inner x (gradientFun (g t) (W 1 t) x) (gradientFun (g t) (W 1 t) x) -
        (g t).inner x (gradientFun (g t) (W 0 t) x) (gradientFun (g t) (W 1 t) x) ^ 2) := by
    unfold regularizedOrderedTwoJacobian
    rw [normSq_orderedDifferentialTensor_two_div_two_eq_gradient_gram]
    simp only [zero_pow (by decide : 2 ≠ 0), add_zero]
  have hfc : ContinuousOn (Function.uncurry (fun t x => regularizedOrderedTwoJacobian g W 0 t x))
      (Icc s d ×ˢ univ) := by
    have h := (((hpc 0 0).mul (hpc 1 1)).sub ((hpc 0 1).pow 2)).sqrt
    apply h.congr
    intro p _
    exact hU2W p.1 p.2
  have hmono := moving_integral_le_const_mul_add hK hg has hsd hdT hTb q
    (fun t x => regularizedOrderedTwoJacobian g W 0 t x)
    (fun t x => (g t).inner x (gradientFun (g t) (W 0 t) x) (gradientFun (g t) (W 0 t) x))
    (fun t x => (g t).inner x (gradientFun (g t) (W 1 t) x) (gradientFun (g t) (W 1 t) x))
    hfc (hpc 0 0) (hpc 1 1) (1 / 2) (fun t _ x => by
      rw [hU2W]
      have ha0 := normGradSqFun_nonneg (g t) (W 0 t) x
      have ha1 := normGradSqFun_nonneg (g t) (W 1 t) x
      change Real.sqrt (normGradSqFun (g t) (W 0 t) x * normGradSqFun (g t) (W 1 t) x -
        _ ^ 2) ≤ 1 / 2 * (normGradSqFun (g t) (W 0 t) x + normGradSqFun (g t) (W 1 t) x)
      rw [Real.sqrt_le_left]
      · nlinarith [sq_nonneg (normGradSqFun (g t) (W 0 t) x - normGradSqFun (g t) (W 1 t) x),
          sq_nonneg ((g t).inner x (gradientFun (g t) (W 0 t) x) (gradientFun (g t) (W 1 t) x))]
      · positivity)
  have hweak := hQs.isWeakSplittingMap hη hη1 hR
  have hdiag (i : Fin 2) : (∫ t in s..d, ∫ x, (g t).inner x (gradientFun (g t) (W i t) x)
      (gradientFun (g t) (W i t) x) ∂conjugateKernelMeasure g K T q t) ≤ R ^ 2 / 2 + η * R ^ 2 := by
    have hendE : d ≤ splittingEnd T η R := by
      dsimp only [d, splittingEnd]; nlinarith only [hη2, hR2]
    have hstartη : splittingStart T η R ≤ s := by
      dsimp only [s, splittingStart]; nlinarith only [hηinv, hR2]
    have he := hweak.gram_integral_le_subband hK hg (ha.trans (by
      dsimp only [splittingStart]; rw [inv_div]
      have : η⁻¹ * R ^ 2 ≤ 4 / η * R ^ 2 := by
        rw [div_eq_mul_inv]; nlinarith only [hR2, inv_pos.mpr hη]
      linarith only [this])) hTb hη hη1 hR hstartη hsd hendE i i
    simp only [ite_true] at he
    have hm := abs_moving_integral_sub_const_mul_length_le hK hg has hsd hdT hTb q
      (fun t x => (g t).inner x (gradientFun (g t) (W i t) x) (gradientFun (g t) (W i t) x))
      (hpc i i) 1
    have hds : d - s = R ^ 2 / 2 := by dsimp only [d, s]; ring
    rw [hds, one_mul] at hm
    have := (abs_le.mp (hm.trans he)).2
    linarith only [this]
  -- the Jacobian of the branch coordinates
  have hdetQ : 0 < Q.det := by
    have hQ01 : Q 0 1 = 0 := hQn.1 (by decide : (0 : Fin 2) < 1)
    rw [Matrix.det_fin_two, hQ01, zero_mul, sub_zero]
    exact mul_pos (hQn.2.1 0) (hQn.2.1 1)
  have hJW : (∫ t in s..d, ∫ x, regularizedOrderedTwoJacobian g W 0 t x
      ∂conjugateKernelMeasure g K T q t) = Q.det * ∫ t in s..d, ∫ x,
        regularizedOrderedTwoJacobian g y 0 t x ∂conjugateKernelMeasure g K T q t := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hsd] at ht
    dsimp only
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    have h := regularizedOrderedTwoJacobian_zero_centered_lowerTriangular g y Q hQn.1
      (fun j => y j T q) t x (fun j =>
        pair_slice_mdifferentiable (hy j) (hsubE ht) x)
    rw [abs_of_pos hdetQ] at h
    exact h
  have hJW0 : 0 ≤ ∫ t in s..d, ∫ x, regularizedOrderedTwoJacobian g W 0 t x
      ∂conjugateKernelMeasure g K T q t :=
    intervalIntegral.integral_nonneg hsd (fun t _ => integral_nonneg (fun x => Real.sqrt_nonneg _))
  rw [hBPQ, Matrix.det_mul, mul_assoc]
  change P.det * (Q.det * ∫ t in s..d, ∫ x, regularizedOrderedTwoJacobian g y 0 t x
    ∂conjugateKernelMeasure g K T q t) ≤ _
  rw [← hJW]
  have hP0 : 0 ≤ N ^ 2 := sq_nonneg _
  calc P.det * (∫ t in s..d, ∫ x, regularizedOrderedTwoJacobian g W 0 t x
        ∂conjugateKernelMeasure g K T q t)
      ≤ N ^ 2 * (∫ t in s..d, ∫ x, regularizedOrderedTwoJacobian g W 0 t x
        ∂conjugateKernelMeasure g K T q t) := mul_le_mul_of_nonneg_right hdetP hJW0
    _ ≤ N ^ 2 * (1 / 2 * ((R ^ 2 / 2 + η * R ^ 2) + (R ^ 2 / 2 + η * R ^ 2))) := by
        gcongr
        exact hmono.trans (by gcongr <;> exact hdiag _)
    _ ≤ 2 * (R / r) ^ 2 * R ^ 2 := by
        have h1 : 1 / 2 * ((R ^ 2 / 2 + η * R ^ 2) + (R ^ 2 / 2 + η * R ^ 2)) ≤ R ^ 2 := by
          nlinarith only [hη2, hR2]
        calc N ^ 2 * (1 / 2 * ((R ^ 2 / 2 + η * R ^ 2) + (R ^ 2 / 2 + η * R ^ 2)))
            ≤ N ^ 2 * R ^ 2 := mul_le_mul_of_nonneg_left h1 hP0
          _ ≤ 2 * (R / r) ^ 2 * R ^ 2 := mul_le_mul_of_nonneg_right hN2 hR2.le

end Mass

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
private local instance {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (X : ClosedUnitRicciSource.{u} E) :
    MeasurableSpace X.data.M := borel _
private local instance {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (X : ClosedUnitRicciSource.{u} E) :
    BorelSpace X.data.M := ⟨rfl⟩

/-- **Pair improvement given a strong first coordinate**, over the Jacobian mass
child. -/
theorem originalPairGramImprovementOfStrongFirst_of_jacobianMass
    (hJm : PairJacobianMassStatement.{u, uE}) :
    OriginalPairGramImprovementOfStrongFirstStatement.{u, uE} := by
  intro A F
  obtain ⟨ηS, hηS, hηS10, hen⟩ := strongBranch_old_slice_energy_lt.{uE, uE, u}
  obtain ⟨η₁, hη₁, hJm'⟩ := hJm
  refine ⟨min (min (1 / 20) ηS) η₁, lt_min (lt_min (by norm_num) hηS) hη₁,
    (min_le_left _ _).trans (min_le_left _ _), ?_⟩
  intro η hη
  have hη0 : 0 < η := hη.1
  have hη20 : η ≤ 1 / 20 := hη.2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hηS' : η ≤ ηS := hη.2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hη1' : η ≤ η₁ := hη.2.trans (min_le_right _ _)
  have hη1 : η < 1 := by linarith only [hη20]
  obtain ⟨Tlarge, hTη, e₀, he₀, b, hb, hbη2, hbT, κ₀, hκ₀, hκ₀b, hcore⟩ :=
    pairUnitCore.{u, uE} η ⟨hη0, by linarith only [hη20]⟩
  have hηinv : 20 ≤ η⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hη0]; linarith only [hη20]
  have hTge1 : 1 ≤ Tlarge := by linarith only [hTη, hηinv]
  have hT0 : 0 < Tlarge := by linarith only [hTge1]
  have hb1 : b < 1 := by linarith only [hbη2, hη20]
  have hL : 0 < η⁻¹ - η := by linarith only [hηinv, hη20]
  refine ⟨κ₀, hκ₀, ?_⟩
  intro κ hκ
  have hκ0 : 0 < κ := hκ.1
  have hκb : κ ≤ b := hκ.2.trans hκ₀b
  have hκ1 : κ < 1 := hκb.trans_lt hb1
  refine ⟨min (1 / 2) (min (η / Tlarge) (e₀ / (2 * (η⁻¹ - η) * Tlarge))),
    ⟨lt_min (by norm_num) (lt_min (by positivity) (by positivity)), min_le_left _ _⟩, ?_⟩
  intro σ hσ
  have hσ0 : 0 < σ := hσ.1
  have hσT : σ * Tlarge ≤ η := by
    have h := hσ.2.trans ((min_le_right _ _).trans (min_le_left _ _))
    rwa [le_div_iff₀ hT0] at h
  have hσe : σ * (2 * (η⁻¹ - η) * Tlarge) ≤ e₀ := by
    have h := hσ.2.trans ((min_le_right _ _).trans (min_le_right _ _))
    rwa [le_div_iff₀ (by positivity)] at h
  have hsqT : 1 ≤ Real.sqrt Tlarge := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hTge1
  refine ⟨min (1 / 10) (min ((10 * Real.sqrt Tlarge)⁻¹) (κ * b / 8)),
    ⟨lt_min (by norm_num) (lt_min (by positivity) (by positivity)), min_le_left _ _⟩,
    1 / 512, by norm_num, le_rfl, ?_⟩
  intro E _ _ _ hdim X htime δ hδ ha hJ hN hstatic y hy t ht q hq g z M1 M2 r hr hpass
    hbr hb1r
  have : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; norm_num⟩
  have hr0 : 0 < r := hr.1
  have hr10 : r ≤ 1 / 10 := hr.2.trans (min_le_left _ _)
  have hrT : r ≤ (10 * Real.sqrt Tlarge)⁻¹ :=
    hr.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrb : r ≤ κ * b / 8 := hr.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hr2 : 0 < r ^ 2 := by positivity
  have hr2b' : r ^ 2 ≤ κ * b / 80 := by
    have h := mul_le_mul hr10 hrb hr0.le (by norm_num : (0 : ℝ) ≤ 1 / 10)
    nlinarith only [h]
  have hr2b : r ^ 2 / b ≤ κ / 80 := by
    rw [div_le_iff₀ hb]; linarith only [hr2b']
  have hr2κ : r ^ 2 / κ ≤ 1 / 80 := by
    rw [div_le_iff₀ hκ0]; nlinarith only [hr2b', hb1, hκ0]
  have hκr : κ⁻¹ * r ^ 2 ≤ 1 / 80 := by rw [inv_mul_eq_div]; exact hr2κ
  have hbinv : b⁻¹ * r ^ 2 ≤ 1 / 80 := by
    rw [inv_mul_eq_div]; linarith only [hr2b, hκ1]
  have hηr : η⁻¹ * r ^ 2 ≤ 1 / 80 := by
    have : η⁻¹ ≤ κ⁻¹ := inv_anti₀ hκ0 (hκb.trans (by linarith only [hbη2, hη0]))
    nlinarith only [this, hκr, hr2]
  have h4ηb : (η / 4)⁻¹ * (r ^ 2 / b) ≤ 1 / 20 := by
    have h1 : (η / 4)⁻¹ ≤ 4 * κ⁻¹ := by
      rw [inv_div]
      have : η⁻¹ ≤ κ⁻¹ := inv_anti₀ hκ0 (hκb.trans (by linarith only [hbη2, hη0]))
      rw [div_eq_mul_inv]; linarith only [this]
    calc (η / 4)⁻¹ * (r ^ 2 / b) ≤ (4 * κ⁻¹) * (κ / 80) := by gcongr
      _ = 1 / 20 := by field_simp; norm_num
  -- the outer radius `R = sqrt(Tlarge) r`
  have hR2 : (Real.sqrt Tlarge * r) ^ 2 = Tlarge * r ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hT0.le]
  have hRr : r ≤ Real.sqrt Tlarge * r := le_mul_of_one_le_left hr0.le hsqT
  have hR10 : Real.sqrt Tlarge * r ≤ 1 / 10 := by
    calc Real.sqrt Tlarge * r ≤ Real.sqrt Tlarge * (10 * Real.sqrt Tlarge)⁻¹ := by gcongr
      _ = 1 / 10 := by field_simp
  have hTr2 : Tlarge * r ^ 2 ≤ 1 / 100 := by
    rw [← hR2]; nlinarith only [hR10, hRr, hr0]
  -- the energy radius `Rb = r / sqrt b`
  obtain ⟨Rb, hRbdef⟩ : ∃ Rb : ℝ, Rb = Real.sqrt (r ^ 2 / b) := ⟨_, rfl⟩
  have hRb2 : Rb ^ 2 = r ^ 2 / b := by rw [hRbdef, Real.sq_sqrt (by positivity)]
  have hrRb : r ≤ Rb := by
    rw [hRbdef]; exact Real.le_sqrt_of_sq_le (le_div_self hr2.le hb hb1.le)
  have hRb1 : Rb ≤ 1 := by
    rw [hRbdef, show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by linarith only [hr2b, hκ1])
  -- the original row
  have hK : IsEvolvingHeatKernel g X.kernelStart 0 X.kernel := by
    simpa only [g, htime] using X.isKernel
  have hJ' : Icc X.kernelStart 0 ⊆ X.domain.regular := by simpa only [htime] using hJ
  have hg : MetricFamilyLocallySmoothOn g X.kernelStart 0 :=
    X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ'
  have hgX : MetricFamilyLocallySmoothOn g X.kernelStart X.time :=
    X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hδ512 : δ ≤ 1 / 512 := hδ.2
  have hδinv : 512 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]; linarith only [hδ512]
  have haδ : X.kernelStart ≤ -δ⁻¹ := by
    simpa only [splittingStart, htime, one_pow, mul_one, zero_sub] using ha
  have ht0 : t ≤ 0 := by linarith only [ht.2]
  have ha3 : X.kernelStart ≤ -3 := by linarith only [haδ, hδinv]
  have hDsplit : Icc (-3 : ℝ) (-1) ⊆ Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) := by
    intro v hv
    simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub, mem_Icc]
    constructor <;> linarith only [hv.1, hv.2, hδinv, hδ512]
  have hys (i : Fin 2) : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (y i)) (Icc (-3 : ℝ) (-1) ×ˢ univ) :=
    (hy.smooth i).mono (prod_mono hDsplit Subset.rfl)
  have hzs (i : Fin 2) : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (z i)) (Icc (-3 : ℝ) (-1) ×ˢ univ) :=
    (hys i).sub contMDiffOn_const
  have hzh (i : Fin 2) (v : ℝ) (hv : v ∈ Icc (-3 : ℝ) (-1)) (x : X.data.M) :
      HasDerivWithinAt (fun s => z i s x) (sliceLaplacian g v (z i v) x)
        (Icc (-3 : ℝ) (-1)) v := by
    have h := ((hy.heat i v (hDsplit hv) x).mono hDsplit).sub_const (y i t q)
    apply h.congr_deriv
    exact (DifferentialGeometry.Geometry.Operator.laplacian_sub_const _ (g v) (y i t q)
      (fun _ => (pair_slice_mdifferentiable (hys i) hv) _) x).symm
  have hzJ (J : Set ℝ) (hJ3 : J ⊆ Icc (-3 : ℝ) (-1)) :
      (∀ i : Fin 2, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
        (Function.uncurry (z i)) (J ×ˢ univ)) ∧
      (∀ (i : Fin 2) (v : ℝ), v ∈ J → ∀ x,
        HasDerivWithinAt (fun s => z i s x) (sliceLaplacian g v (z i v) x) J v) :=
    ⟨fun i => (hzs i).mono (prod_mono hJ3 Subset.rfl),
      fun i v hv x => (hzh i v (hJ3 hv) x).mono hJ3⟩
  -- time windows inside `[-3, -1]`
  have hwin (ε : ℝ) (hε : 0 < ε) (hεr : ε⁻¹ * r ^ 2 ≤ 1 / 80) :
      Icc (splittingStart t ε r) (splittingEnd t ε r) ⊆ Icc (-3 : ℝ) (-1) := by
    intro v hv
    simp only [splittingStart, splittingEnd, mem_Icc] at hv ⊢
    constructor <;> nlinarith only [hv.1, hv.2, hεr, ht.1, ht.2, hε, hr2]
  have hsplitη := hwin η hη0 hηr
  have hsplitb := hwin b hb hbinv
  have hEwin : Icc (splittingStart t (η / 4) Rb) t ⊆ Icc (-3 : ℝ) (-1) := by
    intro v hv
    simp only [splittingStart, mem_Icc, hRb2] at hv ⊢
    constructor <;> linarith only [hv.1, hv.2, h4ηb, ht.1, ht.2]
  have hsE : X.kernelStart ≤ splittingStart t (η / 4) Rb := by
    have h := hEwin ⟨le_rfl, by
      have : 0 ≤ (η / 4)⁻¹ * Rb ^ 2 := by positivity
      simp only [splittingStart]; linarith only [this]⟩
    linarith only [h.1, ha3]
  have hsη : X.kernelStart ≤ splittingStart t η r := by
    have h := hsplitη ⟨le_rfl, (splitting_time_order (T := t) hη0 hη1 hr0).1.le⟩
    linarith only [h.1, ha3]
  have hregE : Ioo (splittingStart t (η / 4) Rb) t ⊆ X.domain.regular := fun v hv =>
    hJ' ⟨hsE.trans hv.1.le, hv.2.le.trans ht0⟩
  have hcarE : Icc (splittingStart t (η / 4) Rb) t ⊆ X.domain.carrier := fun v hv =>
    X.domain.regular_subset (hJ' ⟨hsE.trans hv.1, hv.2.trans ht0⟩)
  -- the normalizers at `r`
  obtain ⟨B, hBn, -, -, hBdiag, hBnorm⟩ := hbr r ⟨le_rfl, by linarith only [hr10]⟩
  obtain ⟨Cm, hCn, hCs, -, -, -⟩ := hb1r r ⟨le_rfl, by linarith only [hr10]⟩
  refine ⟨B, hBn, ?_, hBdiag, hBnorm⟩
  intro i j
  -- unit scale
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = (r ^ 2)⁻¹ := ⟨_, rfl⟩
  have hc : 0 < c := by rw [hcdef]; positivity
  have hcr : c * r ^ 2 = 1 := by rw [hcdef]; exact inv_mul_cancel₀ hr2.ne'
  have htcar : t ∈ X.domain.carrier :=
    X.domain.regular_subset (hJ' ⟨by linarith only [ha3, ht.1], ht0⟩)
  have hκwin : t - r ^ 2 / κ ≥ -3 := by linarith only [hr2κ, ht.1]
  have hstartκ : X.kernelStart ≤ t - r ^ 2 / κ := by linarith only [hκwin, ha3]
  have hregκ : Icc (t - r ^ 2 / κ) t ⊆ X.domain.regular := fun v hv =>
    hJ' ⟨hstartκ.trans hv.1, hv.2.trans ht0⟩
  obtain ⟨hS', hK', hg', hflow', hcar'⟩ := X.unitRescaling_contract hκ0 hr0 hc hcr htcar
    hstartκ (by rw [htime]; exact ht0) hregκ hgX
  rw [transformedSplittingGramError_eq_unit g X.kernel hc hcr ⟨hη0, hη1⟩ q z B
    (hzJ _ hsplitη).1 i j]
  -- the unit coordinates
  obtain ⟨hYs, hYh⟩ := unitRescaled_linearAction_smooth_heat g hc hcr ⟨hb, hb1⟩ hr0 z B
    (hzJ _ hsplitb).1 (hzJ _ hsplitb).2
  have hwκ := hCs.unitRescaled hc hr0 hcr ⟨hκ0, hκ1⟩ hr0
  rw [div_self hr0.ne'] at hwκ
  have hB01 : B 0 1 = 0 := hBn.1 (by decide : (0 : Fin 2) < 1)
  have hC00 : 0 < Cm 0 0 := hCn.2.1 0
  have hyw : ∀ s, rescaledSplittingCoordinates c t (splittingLinearAction B z) 0 s =
      (B 0 0 / Cm 0 0) • rescaledSplittingCoordinates c t
        (splittingLinearAction Cm (firstPoleCoordinate z)) 0 s := by
    intro s
    funext x
    simp only [rescaledSplittingCoordinates, splittingLinearAction, Fin.sum_univ_two,
      Fin.sum_univ_one, hB01, zero_mul, add_zero, firstPoleCoordinate, Pi.smul_apply,
      smul_eq_mul]
    field_simp
  -- old-slice energy on the strong branch over `[r, Rb]`
  have hbranch' : ∀ r' ∈ Icc r Rb, ∃ Q : Matrix (Fin 2) (Fin 2) ℝ,
      IsPositiveLowerGramNormalizer (averagedSplittingGram g X.kernel t η r' q z) Q ∧
      IsStrongSplittingMap g X.kernel t η r' q (splittingLinearAction Q z) := by
    intro r' hr'
    obtain ⟨Q, h1, h2, -⟩ := hbr r' ⟨hr'.1, hr'.2.trans hRb1⟩
    exact ⟨Q, h1, h2⟩
  have henergy : ∀ s ∈ Icc (-(b⁻¹)) (-1),
      (∫ x, normGradSqFun ((parabolicSolution X.data.S t c hc htcar).base.metric s)
        (rescaledSplittingCoordinates c t (splittingLinearAction B z) 1 s) x
        ∂conjugateKernelMeasure (parabolicSolution X.data.S t c hc htcar).base.metric
          (rescaledKernel (Module.finrank ℝ E) X.kernel c t) 0 q s) ≤ 10 * |s| ^ η := by
    intro s hs
    have hcinv : c⁻¹ = r ^ 2 := by rw [hcdef, inv_inv]
    have hτ : t + s / c = t - (-s) * r ^ 2 := by rw [div_eq_mul_inv, hcinv]; ring
    have hs1 : t - Rb ^ 2 ≤ t + s / c := by
      rw [hτ, hRb2]
      have : -s ≤ b⁻¹ := by linarith only [hs.1]
      have h := mul_le_mul_of_nonneg_right this hr2.le
      rw [inv_mul_eq_div] at h
      linarith only [h]
    have hs2 : t + s / c ≤ t - r ^ 2 := by
      rw [hτ]; nlinarith only [hs.2, hr2]
    have hτwin : t + s / c ∈ Icc (-3 : ℝ) (-1) := hEwin ⟨by
      have : 0 ≤ (η / 4)⁻¹ * Rb ^ 2 - Rb ^ 2 := by
        have h4 : 1 ≤ (η / 4)⁻¹ := by
          rw [inv_div]; rw [le_div_iff₀ hη0]; linarith only [hη20]
        nlinarith only [h4, sq_nonneg Rb]
      simp only [splittingStart]; linarith only [this, hs1], by linarith only [hs2, hr2]⟩
    have hd : ∀ x, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ)
        (splittingLinearAction B z 1 (t + s / c)) x := fun x =>
      pair_slice_mdifferentiable (splittingLinearAction_contMDiffOn z B (hzJ _ subset_rfl).1 1)
        hτwin x
    have heq := pair_unit_slice_normGradSq g X.kernel hc t q (splittingLinearAction B z) 1 s hd
    have hlt := hen η hη0 hηS' E E X.data.M 𝓘(ℝ, E) X.domain X.data.S X.data.isSolution
      X.kernel X.kernelStart 0 t r Rb hK hg hsE ht0 hr0 hrRb hregE hcarE q 2 le_rfl z
      (hzJ _ hEwin).1 hbranch' B hBn (t + s / c) hs1 hs2 1
    have hval : (t - (t + s / c)) / r ^ 2 = |s| := by
      rw [hτ, abs_of_nonpos (by linarith only [hs.2])]
      field_simp
      ring
    rw [hval] at hlt
    exact (heq.trans_lt hlt).le
  -- the normalized unit Gram
  have hnorm := unit_normalized_gram_of_normalizer hK hg hc hcr hr0 ⟨hη0, hη1⟩ hsη ht0 q z
    (hzJ _ hsplitη).1 B hBn
  have hEband : (∫ s in (-(η⁻¹))..(-η), ∫ x,
      |Real.sqrt (Matrix.det (fun k l : Fin 2 =>
          (rescaledMetricFamily g c hc t s).inner x
            (gradientFun (rescaledMetricFamily g c hc t s)
              (rescaledSplittingCoordinates c t (splittingLinearAction B z) k s) x)
            (gradientFun (rescaledMetricFamily g c hc t s)
              (rescaledSplittingCoordinates c t (splittingLinearAction B z) l s) x))) -
        kernelEvolution (rescaledMetricFamily g c hc t)
          (rescaledKernel (Module.finrank ℝ E) X.kernel c t) (-Tlarge)
          (fun x => Real.sqrt (Matrix.det (fun k l : Fin 2 =>
            (rescaledMetricFamily g c hc t (-Tlarge)).inner x
              (gradientFun (rescaledMetricFamily g c hc t (-Tlarge))
                (rescaledSplittingCoordinates c t (splittingLinearAction B z) k (-Tlarge)) x)
              (gradientFun (rescaledMetricFamily g c hc t (-Tlarge))
                (rescaledSplittingCoordinates c t (splittingLinearAction B z) l (-Tlarge))
                  x)))) s x|
      ∂conjugateKernelMeasure (rescaledMetricFamily g c hc t)
        (rescaledKernel (Module.finrank ℝ E) X.kernel c t) 0 q s) ≤ e₀ := by
    have hdetB : 0 < B.det := by
      rw [Matrix.det_fin_two, hB01, zero_mul, sub_zero]
      exact mul_pos (hBn.2.1 0) (hBn.2.1 1)
    have hjac (s : ℝ) (hs : t + s / c ∈ Icc (-3 : ℝ) (-1)) (x : X.data.M) :
        Real.sqrt (Matrix.det (fun k l : Fin 2 =>
          (rescaledMetricFamily g c hc t s).inner x
            (gradientFun (rescaledMetricFamily g c hc t s)
              (rescaledSplittingCoordinates c t (splittingLinearAction B z) k s) x)
            (gradientFun (rescaledMetricFamily g c hc t s)
              (rescaledSplittingCoordinates c t (splittingLinearAction B z) l s) x))) =
          B.det * regularizedOrderedTwoJacobian g y 0 (t + s / c) x := by
      have hd (l : Fin 2) : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ)
          (splittingLinearAction B z l (t + s / c)) x :=
        pair_slice_mdifferentiable
          (splittingLinearAction_contMDiffOn z B (hzJ _ subset_rfl).1 l) hs x
      have hpair (k l : Fin 2) := rescaled_gradient_pairing g hc t (splittingLinearAction B z)
        s x k l (hd k) (hd l)
      simp only [hpair]
      rw [← pair_U2_eq_sqrt_det g (splittingLinearAction B z) (t + s / c) x]
      have h := regularizedOrderedTwoJacobian_zero_centered_lowerTriangular g y B hBn.1
        (fun j => y j t q) (t + s / c) x (fun j => pair_slice_mdifferentiable (hys j) hs x)
      rw [abs_of_pos hdetB] at h
      exact h
    have hcinv : c⁻¹ = r ^ 2 := by rw [hcdef, inv_inv]
    have hTwin : t + -Tlarge / c ∈ Icc (-3 : ℝ) (-1) := by
      rw [div_eq_mul_inv, hcinv]
      constructor <;> nlinarith only [hTr2, ht.1, ht.2, hT0, hr2]
    have hWT : (fun x => Real.sqrt (Matrix.det (fun k l : Fin 2 =>
            (rescaledMetricFamily g c hc t (-Tlarge)).inner x
              (gradientFun (rescaledMetricFamily g c hc t (-Tlarge))
                (rescaledSplittingCoordinates c t (splittingLinearAction B z) k (-Tlarge)) x)
              (gradientFun (rescaledMetricFamily g c hc t (-Tlarge))
                (rescaledSplittingCoordinates c t (splittingLinearAction B z) l (-Tlarge))
                  x)))) =
        fun x => B.det * regularizedOrderedTwoJacobian g y 0 (t + -Tlarge / c) x :=
      funext (hjac (-Tlarge) hTwin)
    have hdev := conjugate_deviation_band_rescaled g X.kernel hc t t (t - Tlarge * r ^ 2)
      (t - η⁻¹ * r ^ 2) (t - η * r ^ 2) q
      (fun v x => B.det * regularizedOrderedTwoJacobian g y 0 v x)
    dsimp only at hdev
    have e1 : c * (t - η⁻¹ * r ^ 2 - t) = -(η⁻¹) := by
      rw [hcdef]; field_simp; ring
    have e2 : c * (t - η * r ^ 2 - t) = -η := by rw [hcdef]; field_simp; ring
    have e3 : c * (t - Tlarge * r ^ 2 - t) = -Tlarge := by rw [hcdef]; field_simp; ring
    have e4 : c * (t - t) = 0 := by ring
    rw [e1, e2, e3, e4] at hdev
    have hstop := original_row_stopping_cost_band_heat_error_le X htime ⟨hδ.1, hδ512⟩ ha hJ
      y hy ht q ⟨hη0, hη1.le⟩ (by linarith only [hTη]) hσ0 hσT hr0 hR10
      (by linarith only [hTr2]) (hpass _ ⟨hRr, hR10⟩)
    dsimp only at hstop
    have hTrκ : 4 * η⁻¹ * (Tlarge * r ^ 2) ≤ 1 := by
      have h1 : Tlarge * r ^ 2 ≤ κ / 160 := by
        have h2 : 2 * Tlarge ≤ b⁻¹ := by
          have h := inv_anti₀ hb hbT; rwa [inv_inv] at h
        have h3 : Tlarge * b ≤ 1 / 2 := by
          have := mul_le_mul_of_nonneg_right h2 hb.le
          rw [inv_mul_cancel₀ hb.ne'] at this; linarith only [this]
        nlinarith only [h3, hr2b', hr2, hb, hT0]
      have h4 : η⁻¹ ≤ κ⁻¹ := inv_anti₀ hκ0 (hκb.trans (by linarith only [hbη2, hη0]))
      have h5 : η⁻¹ * (Tlarge * r ^ 2) ≤ κ⁻¹ * (κ / 160) :=
        mul_le_mul h4 h1 (by positivity) (by positivity)
      rw [show κ⁻¹ * (κ / 160) = 1 / 160 by field_simp] at h5
      linarith only [h5]
    have hMwin : Icc (splittingStart t (η / 4) (Real.sqrt Tlarge * r)) t ⊆
        Icc (-3 : ℝ) (-1) := by
      intro v hv
      simp only [splittingStart, mem_Icc, hR2, inv_div] at hv ⊢
      have : 4 / η * (Tlarge * r ^ 2) ≤ 1 := by rw [div_eq_mul_inv]; exact hTrκ
      constructor <;> linarith only [hv.1, hv.2, this, ht.1, ht.2]
    have hsM : X.kernelStart ≤ splittingStart t (η / 4) (Real.sqrt Tlarge * r) := by
      have h := hMwin ⟨le_rfl, by
        have : 0 ≤ (η / 4)⁻¹ * (Real.sqrt Tlarge * r) ^ 2 := by positivity
        simp only [splittingStart]; linarith only [this]⟩
      linarith only [h.1, ha3]
    have hmass := hJm' η hη0 hη1' E X.data.M g X.kernel X.kernelStart 0 t r
      (Real.sqrt Tlarge * r) hK hg hsM ht0 hr0 hRr q y
      (fun i => (hys i).mono (prod_mono hMwin Subset.rfl))
      (fun r' hr' => by
        obtain ⟨Q, h1, h2, h3, -⟩ := hbr r' ⟨hr'.1, hr'.2.trans (by linarith only [hR10])⟩
        exact ⟨Q, h1, h2, h3⟩) B hBn
    have hRr2 : (Real.sqrt Tlarge * r / r) ^ 2 = Tlarge := by
      rw [mul_div_assoc, div_self hr0.ne', mul_one, Real.sq_sqrt hT0.le]
    rw [hRr2] at hmass
    have hR2pos : 0 < (Real.sqrt Tlarge * r) ^ 2 := by positivity
    calc _ = c * ∫ v in (t - η⁻¹ * r ^ 2)..(t - η * r ^ 2), ∫ x,
            |B.det * regularizedOrderedTwoJacobian g y 0 v x -
              kernelEvolution g X.kernel (t - Tlarge * r ^ 2)
                (fun x => B.det * regularizedOrderedTwoJacobian g y 0 (t - Tlarge * r ^ 2) x)
                v x| ∂conjugateKernelMeasure g X.kernel t q v := by
          rw [← hdev, hWT]
          apply intervalIntegral.integral_congr
          intro s hs
          rw [uIcc_of_le (by linarith only [hηinv, hη20])] at hs
          have hswin : t + s / c ∈ Icc (-3 : ℝ) (-1) := by
            rw [div_eq_mul_inv, hcinv]
            constructor <;> nlinarith only [hηr, hs.1, hs.2, ht.1, ht.2, hr2, hη0]
          apply integral_congr_ae
          filter_upwards with x
          rw [hjac s hswin x]
      _ = c * (B.det * ∫ v in (t - η⁻¹ * r ^ 2)..(t - η * r ^ 2), ∫ x,
            |regularizedOrderedTwoJacobian g y 0 v x -
              kernelEvolution g X.kernel (t - Tlarge * r ^ 2)
                (regularizedOrderedTwoJacobian g y 0 (t - Tlarge * r ^ 2)) v x|
            ∂conjugateKernelMeasure g X.kernel t q v) := by
          congr 1
          rw [← intervalIntegral.integral_const_mul]
          apply intervalIntegral.integral_congr
          intro v _
          dsimp only
          rw [← integral_const_mul]
          apply integral_congr_ae
          filter_upwards with x
          rw [kernelEvolution_const_mul, ← mul_sub, abs_mul, abs_of_pos hdetB]
      _ ≤ c * (B.det * ((η⁻¹ - η) * r ^ 2 * (σ / (Real.sqrt Tlarge * r) ^ 2) *
            ∫ v in (t - (Real.sqrt Tlarge * r) ^ 2)..(t - (Real.sqrt Tlarge * r) ^ 2 / 2),
              ∫ x, regularizedOrderedTwoJacobian g y 0 v x
                ∂conjugateKernelMeasure g X.kernel t q v)) := by
          gcongr
          exact hstop.2.1
      _ = ((η⁻¹ - η) * σ / (Real.sqrt Tlarge * r) ^ 2) * (B.det *
            ∫ v in (t - (Real.sqrt Tlarge * r) ^ 2)..(t - (Real.sqrt Tlarge * r) ^ 2 / 2),
              ∫ x, regularizedOrderedTwoJacobian g y 0 v x
                ∂conjugateKernelMeasure g X.kernel t q v) := by
          rw [hcdef]; field_simp
      _ ≤ ((η⁻¹ - η) * σ / (Real.sqrt Tlarge * r) ^ 2) *
            (2 * Tlarge * (Real.sqrt Tlarge * r) ^ 2) := by
          gcongr
      _ = σ * (2 * (η⁻¹ - η) * Tlarge) := by field_simp
      _ ≤ e₀ := hσe
  exact hcore κ hκ0 hκ.2 η ⟨hη0, by linarith only [hη20]⟩ E E X.data.M 𝓘(ℝ, E) hdim
    (parabolicSolution X.data.S t c hc htcar) hS'
    (rescaledKernel (Module.finrank ℝ E) X.kernel c t) hK' hg' hflow' hcar' q
    (rescaledSplittingCoordinates c t (splittingLinearAction B z)) hYs hYh
    (rescaledSplittingCoordinates c t (splittingLinearAction Cm (firstPoleCoordinate z)))
    (B 0 0 / Cm 0 0) hyw hwκ henergy hnorm hEband i j

/-- **The pair Gram improvement given a strong first coordinate.** -/
theorem originalPairGramImprovementOfStrongFirst :
    OriginalPairGramImprovementOfStrongFirstStatement.{u, uE} :=
  originalPairGramImprovementOfStrongFirst_of_jacobianMass pairJacobianMass

end RicciFlow.Bamler.Structure

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostRadialPositiveMean
import RicciFlow.Bamler.Structure.SplittingExtensionTransportBand
import RicciFlow.Bamler.Structure.AlmostRadialHeatErrorBudget
import RicciFlow.Bamler.Structure.AlmostRadialNormalizedEnergyBudget
import RicciFlow.Bamler.Structure.SplittingExtensionAnalyticBudgets
import RicciFlow.Bamler.Structure.SplittingGramSubbandEnergy
import RicciFlow.Bamler.Structure.NormalizedSplittingExtension

/-! # The prescribed radial weak splitting extension from primary geometric data -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Entropy RicciFlow.Bamler.Transport
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Primary strong splitting, selfsimilar/static data, actual transport membership,
and the positive-part average produce the prescribed additional weak coordinate.
Both explicit smallness bounds precede the geometry; no analytic error or positive
mean is supplied. The original coordinates are preserved exactly. -/
theorem IsStrongSplittingMap.weak_splitting_snoc_almostRadial
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b δ r Y A ε η β ℓ ζ τ : ℝ} {p₀ p₁ : SlabPoint M a b}
    {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K p₀.2.1 δ r p₀.1 y)
    (hss : IsAlmostSelfsimilar S K p₀.2.1 δ r p₀.1)
    (hst : IsAlmostStatic S K p₀.2.1 δ r p₀.1)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart p₀.2.1 δ r) (hflow : Ioo a p₀.2.1 ⊆ J.regular)
    (hε : 0 < ε) (hη : η ∈ Ioc (0 : ℝ) (1 / 2))
    (hβ : 0 < β) (hβcap : β ≤ splittingExtensionScaleFactor (Module.finrank ℝ E) η)
    (hℓ : ℓ ∈ Ioo (0 : ℝ) 1) (hζ : 0 < ζ)
    (hsmall : δ ≤
      let ζ₀ := min (min ζ (1 / 2)) (η * β ^ 2)
      min (splittingExtensionErrorThreshold (Module.finrank ℝ E) Y A ε (ζ₀ * ℓ ^ 2)
        (splittingExtensionAnalyticErrorTolerance (Module.finrank ℝ E) η β ℓ))
        (splittingExtensionErrorThreshold (Module.finrank ℝ E) Y A ε (ζ₀ * ℓ ^ 2)
          (splittingExtensionMeanErrorTolerance (Module.finrank ℝ E) ℓ ζ₀)))
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (p₀.2.1 - r ^ 2) p₀.2.1 p₀.1)
    (hbefore : p₁.2.1 ≤ p₀.2.1 - ε * r ^ 2)
    (hτrange : τ ∈ Icc (ζ * (ℓ * r) ^ 2)
      ((ℓ * r) ^ 2 / (8 * (Module.finrank ℝ E : ℝ)))) :
    let ho := splitting_time_order (T := p₀.2.1) hss.epsilon_pos hss.epsilon_lt_one hss.radius_pos
    letI : PreconnectedSpace M :=
      hK.preconnectedSpace ((ha.trans_lt (ho.1.trans ho.2)).trans_le p₀.2.2.2)
    p₁ ∈ transportBall S.base.metric K hK p₀ (A * r) →
    let g := S.base.metric
    let q := almostRadialPotential g K p₀.2.1 r p₀.1 y
    let ν := fun t => conjugateKernelMeasure g K p₁.2.1 p₁.1 t
    let ρ := β * (ℓ * r)
    let w := p₁.2.1 - ρ ^ 2
    let a₀ := ∫ x, q w x ∂ν w
    (ℓ * r) ^ 2 ≤ τ⁻¹ * ∫ t in (p₁.2.1 - 2 * τ)..(p₁.2.1 - τ),
      ∫ x, max (q t x) 0 ∂ν t →
    (ℓ * r) ^ 2 / 2 ≤ a₀ ∧
      IsWeakSplittingMap g K p₁.2.1 η ρ p₁.1
        (Fin.snoc y (fun t x => q t x / (2 * Real.sqrt a₀))) := by
  classical
  dsimp only
  intro hmem hpositive
  let n := Module.finrank ℝ E
  let T := p₀.2.1
  let U := p₁.2.1
  let L := ℓ * r
  let ρ := β * L
  let ζ₀ := min (min ζ (1 / 2)) (η * β ^ 2)
  let σ := splittingExtensionAnalyticErrorTolerance n η β ℓ
  let s₀ := U - L ^ 2
  let d₀ := U - ζ₀ * L ^ 2
  let s := splittingStart U η ρ
  let d := splittingEnd U η ρ
  let g := S.base.metric
  let q := almostRadialPotential g K T r p₀.1 y
  let ν := fun t => conjugateKernelMeasure g K U p₁.1 t
  let a₀ := ∫ x, q (U - ρ ^ 2) x ∂ν (U - ρ ^ 2)
  let Hq := fun t x => normSq0S (g t) x 2
    (hessTensorAt (g t) (q t) x - (2 : ℝ) • (metricTensor0S (g t) x - ∑ i : Fin k,
      (differential1FormFun (I := I) (y i t) x).product
        (differential1FormFun (I := I) (y i t) x)))
  let G := fun t x => ∑ i : Fin k, ∑ j : Fin k,
    |(g t).inner x (gradientFun (g t) (y i t) x)
      (gradientFun (g t) (y j t) x) - (if i = j then 1 else 0)| ^ 2
  let P := fun i t x => |(g t).inner x (gradientFun (g t) (q t) x)
    (gradientFun (g t) (y i t) x)|
  let D := fun t x => |deriv (fun v => q v x) t|
  let Eq := fun t x => |normGradSqFun (g t) (q t) x - 4 * q t x|
  let B := fun (F : ℝ → M → ℝ) => ∫ t in s₀..d₀, ∫ x, F t x ∂ν t
  let C := fun (F : ℝ → M → ℝ) => ∫ t in s..d, ∫ x, F t x ∂ν t
  have hr := hss.radius_pos
  have hL : 0 < L := mul_pos hℓ.1 hr
  have hρ : 0 < ρ := mul_pos hβ hL
  have hscale := splittingExtensionScaleFactor_spec n ⟨hη.1, hη.2.trans (by norm_num)⟩
  have hβsq : β ^ 2 ≤ η := (pow_le_pow_left₀ hβ.le hβcap 2).trans hscale.2.1
  have hη1 : η < 1 := hη.2.trans_lt (by norm_num)
  have hζhalf : min ζ (1 / 2) ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min hζ (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  have hband := splittingExtension_innerBand_spec (U := U) (ℓ := ℓ) (r := r)
    hη hβ hβsq hζhalf
  have hζ₀ : ζ₀ ∈ Ioo (0 : ℝ) 1 := hband.1
  have hsub : Icc s d ⊆ Icc s₀ d₀ := hband.2.1
  have hσ := splittingExtensionAnalyticErrorTolerance_spec n hη.1 hβ hℓ.1
  have hsmallA : δ ≤ splittingExtensionErrorThreshold n Y A ε (ζ₀ * ℓ ^ 2) σ :=
    hsmall.trans (min_le_left _ _)
  have hsmallM : δ ≤ splittingExtensionErrorThreshold n Y A ε (ζ₀ * ℓ ^ 2)
      (splittingExtensionMeanErrorTolerance n ℓ ζ₀) := hsmall.trans (min_le_right _ _)
  have hθ : 0 < ζ₀ * ℓ ^ 2 := mul_pos hζ₀.1 (sq_pos_of_pos hℓ.1)
  have hsource := splittingExtensionSourceTolerance_spec n Y A (ζ₀ * ℓ ^ 2) hε hσ.1
  have hthreshold := splittingExtensionErrorThreshold_spec n Y A hε hθ hσ.1
  have hδη : δ ≤ splittingExtensionSourceTolerance n Y A ε (ζ₀ * ℓ ^ 2) σ := by
    have hh := (hsmallA.trans hthreshold.2.2.1).trans
      ((min_le_right _ _).trans (min_le_right _ _))
    linarith only [hh, hsource.1.1]
  have ho := splitting_time_order (T := T) hss.epsilon_pos hss.epsilon_lt_one hr
  let : PreconnectedSpace M :=
    hK.preconnectedSpace ((ha.trans_lt (ho.1.trans ho.2)).trans_le p₀.2.2.2)
  have hdomains := hss.transport_radial_band_domains hK ha ⟨hℓ.1, hℓ.2.le⟩ hζ₀
    (le_min (hδη.trans hsource.2.1) (hδη.trans hsource.2.2.1)) hbefore hmem
  obtain ⟨hsd₀, hsub₀, has₀, hdU₀, hdT₀, hcarrier₀⟩ := hdomains
  have hi := splitting_time_order (T := U) hη.1 hη1 hρ
  have hleft : s₀ ≤ s := (hsub (left_mem_Icc.mpr hi.1.le)).1
  have hright : d ≤ d₀ := (hsub (right_mem_Icc.mpr hi.1.le)).2
  have has : a ≤ s := has₀.trans hleft
  have hdT : d < T := hright.trans_lt hdT₀
  have hcarrier : Icc s d ⊆ J.carrier := hsub.trans hcarrier₀
  have hUT : U ≤ T := hbefore.trans (sub_le_self _ (mul_nonneg hε.le (sq_nonneg r)))
  have hflow' : Ioo s U ⊆ J.regular := fun t ht =>
    hflow ⟨has.trans_lt ht.1, ht.2.trans_le hUT⟩
  have hys₀ (i : Fin k) := (hy.smooth i).mono (prod_mono hsub₀ Subset.rfl)
  have hys (i : Fin k) := (hys₀ i).mono (prod_mono hsub Subset.rfl)
  have herrors := hy.almostRadial_errors_on_transport_band hss hst hS hK hg ha hflow
    hε hℓ hζ₀ hσ.1 hsmallA hanchor hbefore hmem
  obtain ⟨hk, hq, hGi, hHi, hPi, hEi, hDi, hGb, hHb, hPb, hEb, hDb⟩ := herrors
  have hτrange' : τ ∈ Icc (ζ₀ * L ^ 2) (L ^ 2 / (8 * (n : ℝ))) :=
    ⟨(mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _))
      (sq_nonneg L)).trans hτrange.1, hτrange.2⟩
  have hρrange : ρ ^ 2 ∈ Icc (ζ₀ * L ^ 2) (L ^ 2) := by
    have hz : ζ₀ ≤ β ^ 2 := (min_le_right _ _).trans
      (mul_le_of_le_one_left (sq_nonneg β) hη1.le)
    constructor
    · have hh := mul_le_mul_of_nonneg_right hz (sq_nonneg L)
      simpa only [ρ, mul_pow] using hh
    · have hh := mul_le_mul_of_nonneg_right (hβsq.trans hη1.le) (sq_nonneg L)
      simpa only [ρ, mul_pow, one_mul] using hh
  have hmean := hy.almostRadial_mean_ge_half_on_transport_band hss hst hS hK hg ha hflow
    hε hℓ hζ₀ hsmallM hanchor hbefore hτrange' hρrange hmem hpositive
  have ha₀ : 0 < a₀ := (half_pos (sq_pos_of_pos hL)).trans_le hmean
  have hden : L ≤ 2 * Real.sqrt a₀ := by
    have hh := Real.sq_sqrt ha₀.le
    have hh0 := Real.sqrt_nonneg a₀
    nlinarith only [hmean, hh, hh0, hL]
  have hunscale (m : ℕ) (v : ℝ) (hv : r⁻¹ ^ m * v ≤ σ) : v ≤ σ * r ^ m := by
    have hh := mul_le_mul_of_nonneg_right hv (pow_nonneg hr.le m)
    have he : r⁻¹ ^ m * v * r ^ m = v := by
      rw [inv_pow, mul_right_comm, inv_mul_cancel₀ (pow_ne_zero m hr.ne'), one_mul]
    rwa [he] at hh
  have hGouter : B G ≤ σ * r ^ 2 := hunscale 2 _ hGb
  have hHouter : B Hq ≤ σ * r ^ 2 := hunscale 2 _ hHb
  have hDouter : B D ≤ σ * r ^ 2 := hunscale 2 _ hDb
  have hEouter : B Eq ≤ σ * r ^ 4 := hunscale 4 _ hEb
  have hrestrict (F : ℝ → M → ℝ) (hF : ∀ t x, 0 ≤ F t x)
      (hFi : IntegrableOn (fun t => ∫ x, F t x ∂ν t) (Icc s₀ d₀)) : C F ≤ B F :=
    intervalIntegral.integral_mono_interval hleft hi.1.le hright
      (Filter.Eventually.of_forall (fun t => integral_nonneg (hF t)))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hsd₀.le).mpr hFi)
  have hG : C G ≤ σ * r ^ 2 := (hrestrict G
    (fun t x => Finset.sum_nonneg (fun i _ =>
      Finset.sum_nonneg (fun j _ => sq_nonneg _))) hGi).trans hGouter
  have hH : C Hq ≤ σ * r ^ 2 :=
    (hrestrict Hq (fun t x => normSq0S_nonneg (g t) x 2 _) hHi).trans hHouter
  have hD : C D ≤ σ * r ^ 2 := (hrestrict D (fun _ _ => abs_nonneg _) hDi).trans hDouter
  have hE : C Eq ≤ σ * r ^ 4 := (hrestrict Eq (fun _ _ => abs_nonneg _) hEi).trans hEouter
  have hnum := splittingExtension_analytic_budgets n hη ⟨hℓ.1, hℓ.2.le⟩ hβ hβcap hσ.2.1 hσ.2.2
  have hheat := almostRadial_normalized_heat_error_le_extension_budget
    (p := p₀.1) (z := p₁.1) (y := y) hS hK hg hη hβ hβsq hℓ.1 hr hk
    p₀.2.2.2 p₁.2.2.2 has hdT hcarrier hys hmean hH hG hD
  have henergy := almostRadial_normalized_gradient_error_le_extension_budget
    (p := p₀.1) (z := p₁.1) (y := y) hS hK hg hη hβ hβsq hℓ.1 hr hk
    p₀.2.2.2 p₁.2.2.2 has hdT hcarrier hflow' hys hmean hH hG hD hE
  refine ⟨hmean, hy.weak_splitting_snoc_normalized_of_integral_bounds hK hg has p₁.2.2.2
    hη.1 hη1 hρ ha₀ (hsub.trans hsub₀) q (hq.mono (prod_mono hsub Subset.rfl))
    ?_ ?_ (henergy.2.trans hnum.2.2.2) (hheat.2.trans hnum.2.2.1)⟩
  · intro i j
    have hh := gram_entry_l1_subband_le_sqrt_full_gram_energy hK hg has₀ hleft hi.1.le
      hright hdU₀ p₁.2.2.2 p₁.1 hys₀ i j
    have hroot : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη.1
    have hl : Real.sqrt (d - s) ≤ ρ / Real.sqrt η := by
      have hh := Real.sqrt_le_sqrt hband.2.2.2
      rw [mul_comm η⁻¹, ← div_eq_mul_inv, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hρ.le] at hh
      exact hh
    have hgcap := Real.sqrt_le_sqrt hGouter
    rw [Real.sqrt_mul hσ.1.le, Real.sqrt_sq hr.le] at hgcap
    have hb := hh.2.trans (mul_le_mul hl hgcap (Real.sqrt_nonneg _) (div_nonneg hρ.le hroot.le))
    apply le_trans (mul_le_mul_of_nonneg_left hb (sq_nonneg ρ⁻¹))
    calc
      _ = Real.sqrt σ / (Real.sqrt η * β * ℓ) := by dsimp only [ρ, L, σ]; field_simp
      _ ≤ η := hnum.1
  · intro i
    have hP0 (j : Fin k) : 0 ≤ B (P j) := intervalIntegral.integral_nonneg_of_forall hsd₀.le
      (fun _ => integral_nonneg (fun _ => abs_nonneg _))
    have hPiCap : B (P i) ≤ σ * r ^ 3 := by
      apply hunscale 3
      exact (Finset.single_le_sum (fun j _ => mul_nonneg (by positivity) (hP0 j))
        (Finset.mem_univ i)).trans hPb
    have hPc : C (P i) ≤ σ * r ^ 3 :=
      (hrestrict (P i) (fun _ _ => abs_nonneg _) (hPi i)).trans hPiCap
    have hPC0 : 0 ≤ C (P i) := intervalIntegral.integral_nonneg_of_forall hi.1.le
      (fun _ => integral_nonneg (fun _ => abs_nonneg _))
    have hf : ρ⁻¹ ^ 2 / (2 * Real.sqrt a₀) ≤ 1 / (ρ ^ 2 * L) := by
      have hh := one_div_le_one_div_of_le (mul_pos (sq_pos_of_pos hρ) hL)
        (mul_le_mul_of_nonneg_left hden (sq_nonneg ρ))
      convert hh using 1
      ring
    calc
      _ ≤ (1 / (ρ ^ 2 * L)) * C (P i) := mul_le_mul_of_nonneg_right hf hPC0
      _ ≤ (1 / (ρ ^ 2 * L)) * (σ * r ^ 3) := mul_le_mul_of_nonneg_left hPc (by positivity)
      _ = σ / (β ^ 2 * ℓ ^ 3) := by dsimp only [ρ, L]; field_simp
      _ ≤ η := hnum.2.1

end RicciFlow.Bamler.Structure

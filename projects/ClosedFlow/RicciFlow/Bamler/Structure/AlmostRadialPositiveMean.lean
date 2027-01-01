/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostRadialTransportErrors
import RicciFlow.Bamler.Structure.AlmostRadialHeatResidual
import RicciFlow.Bamler.Structure.SplittingExtensionMeanParameters
import RicciFlow.Analysis.Heat.Evolving.PositiveMeanPropagation

/-! # A positive actual radial mean from the positive-part average

Bamler III eq_a_geq_12la2, with the exact averaged drift 3(n-k)tau.
The quantitative error tolerance absorbs that drift without changing the
prescribed radial function or assuming its mean positive.
-/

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

/-- The actual radial mean at every anchor in the target band is at least half
the target squared scale, from the primary positive-part average hypothesis. -/
theorem IsStrongSplittingMap.almostRadial_mean_ge_half_on_transport_band
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b δ r Y A ε ℓ ζ τ ρ : ℝ} {p₀ p₁ : SlabPoint M a b}
    {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K p₀.2.1 δ r p₀.1 y)
    (hss : IsAlmostSelfsimilar S K p₀.2.1 δ r p₀.1)
    (hst : IsAlmostStatic S K p₀.2.1 δ r p₀.1)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart p₀.2.1 δ r) (hflow : Ioo a p₀.2.1 ⊆ J.regular)
    (hε : 0 < ε) (hℓ : ℓ ∈ Ioo (0 : ℝ) 1) (hζ : ζ ∈ Ioo (0 : ℝ) 1)
    (hsmall : δ ≤ splittingExtensionErrorThreshold (Module.finrank ℝ E) Y A ε (ζ * ℓ ^ 2)
      (splittingExtensionMeanErrorTolerance (Module.finrank ℝ E) ℓ ζ))
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (p₀.2.1 - r ^ 2) p₀.2.1 p₀.1)
    (hbefore : p₁.2.1 ≤ p₀.2.1 - ε * r ^ 2)
    (hτrange : τ ∈ Icc (ζ * (ℓ * r) ^ 2)
      ((ℓ * r) ^ 2 / (8 * (Module.finrank ℝ E : ℝ))))
    (hρrange : ρ ^ 2 ∈ Icc (ζ * (ℓ * r) ^ 2) ((ℓ * r) ^ 2)) :
    let ho := splitting_time_order (T := p₀.2.1) hss.epsilon_pos hss.epsilon_lt_one hss.radius_pos
    letI : PreconnectedSpace M :=
      hK.preconnectedSpace ((ha.trans_lt (ho.1.trans ho.2)).trans_le p₀.2.2.2)
    p₁ ∈ transportBall S.base.metric K hK p₀ (A * r) →
    let g := S.base.metric
    let q := almostRadialPotential g K p₀.2.1 r p₀.1 y
    let ν := fun t => conjugateKernelMeasure g K p₁.2.1 p₁.1 t
    (ℓ * r) ^ 2 ≤ τ⁻¹ * ∫ t in (p₁.2.1 - 2 * τ)..(p₁.2.1 - τ),
      ∫ x, max (q t x) 0 ∂ν t →
    (ℓ * r) ^ 2 / 2 ≤ ∫ x, q (p₁.2.1 - ρ ^ 2) x ∂ν (p₁.2.1 - ρ ^ 2) := by
  classical
  dsimp only
  intro hmem hpositive
  let n := Module.finrank ℝ E
  let T := p₀.2.1
  let U := p₁.2.1
  let L := ℓ * r
  let σ := splittingExtensionMeanErrorTolerance n ℓ ζ
  let θ := ζ * ℓ ^ 2
  let η := splittingExtensionSourceTolerance n Y A ε θ σ
  let s := U - L ^ 2
  let d := U - ζ * L ^ 2
  let g := S.base.metric
  let q := almostRadialPotential g K T r p₀.1 y
  let ν := fun t => conjugateKernelMeasure g K U p₁.1 t
  let F := fun t x => normSq0S (g t) x 2
    (hessTensorAt (g t) (q t) x - (2 : ℝ) • (metricTensor0S (g t) x - ∑ i : Fin k,
      (differential1FormFun (I := I) (y i t) x).product
        (differential1FormFun (I := I) (y i t) x)))
  let G := fun t x => ∑ i : Fin k, ∑ j : Fin k,
    |(g t).inner x (gradientFun (g t) (y i t) x)
      (gradientFun (g t) (y j t) x) - (if i = j then 1 else 0)| ^ 2
  let D := fun t x => |deriv (fun v => q v x) t|
  let E := fun t x => |normGradSqFun (g t) (q t) x - 4 * q t x|
  let B := fun t x => |derivWithin (fun v => q v x) (Icc s d) t -
    laplacian (LeviCivita (g t)) (g t) (q t) x + 2 * ((n : ℝ) - (k : ℝ))|
  let Z := fun (f : ℝ → M → ℝ) => ∫ t in s..d, ∫ x, f t x ∂ν t
  have hr := hss.radius_pos
  have hL : 0 < L := mul_pos hℓ.1 hr
  have hL2 : 0 < L ^ 2 := sq_pos_of_pos hL
  have hδ := hss.epsilon_pos
  have hσ := splittingExtensionMeanErrorTolerance_spec n hℓ.1 hζ.1
  have hℓsq : ℓ ^ 2 < 1 := by nlinarith only [hℓ.1, hℓ.2]
  have hθ : 0 < θ := mul_pos hζ.1 (sq_pos_of_pos hℓ.1)
  have hη := splittingExtensionSourceTolerance_spec n Y A θ hε hσ.1
  have hcap := splittingExtensionErrorThreshold_spec n Y A hε hθ hσ.1
  have hδη : δ ≤ η := by
    have hh := (hsmall.trans hcap.2.2.1).trans
      ((min_le_right _ _).trans (min_le_right _ _))
    linarith only [hh, hη.1.1]
  have ho := splitting_time_order (T := T) hδ hss.epsilon_lt_one hr
  let : PreconnectedSpace M :=
    hK.preconnectedSpace ((ha.trans_lt (ho.1.trans ho.2)).trans_le p₀.2.2.2)
  have hR := hy.almostRadial_errors_on_transport_band hss hst hS hK hg ha hflow
    hε hℓ hζ hσ.1 hsmall hanchor hbefore hmem
  obtain ⟨hk, hq, _, _, _, _, _, hGb, hHb, _, hEb, hDb⟩ := hR
  obtain ⟨_, _, hwU, _, _⟩ := hmem
  have horder : U ≤ T := hbefore.trans (sub_le_self _ (mul_nonneg hε.le (sq_nonneg r)))
  have hsd : s < d := sub_lt_sub_left (mul_lt_of_lt_one_left hL2 hζ.2) U
  have hsub : Icc s d ⊆ Icc (splittingStart T δ r) (splittingEnd T δ r) := by
    have hinv : A ^ 2 + 1 ≤ δ⁻¹ := by
      have hh := inv_anti₀ hη.1.1 hη.2.2.1
      have hi : A ^ 2 + 1 ≤ η⁻¹ := by simpa only [inv_inv] using hh
      exact hi.trans (inv_anti₀ hδ hδη)
    have hleft : T - A ^ 2 * r ^ 2 ≤ U := by simpa only [mul_pow] using hwU
    apply Icc_subset_Icc
    · have hh := mul_le_mul_of_nonneg_right hinv (sq_nonneg r)
      have hl := mul_le_of_le_one_left (sq_nonneg r) hℓsq.le
      dsimp only [splittingStart, s, L]
      rw [mul_pow]
      nlinarith only [hh, hl, hleft]
    · have he := mul_le_mul_of_nonneg_right (hδη.trans hη.2.1) (sq_nonneg r)
      have hd := mul_nonneg hζ.1.le (sq_nonneg L)
      dsimp only [splittingEnd, d]
      linarith only [he, hbefore, hd]
  have has : a ≤ s := ha.trans (hsub (left_mem_Icc.mpr hsd.le)).1
  have hdU : d < U := sub_lt_self U (mul_pos hζ.1 hL2)
  have hdT : d < T := hdU.trans_le horder
  have hcarrier : Icc s d ⊆ J.carrier := fun t ht =>
    hss.time_domain ⟨(hsub ht).1, ((hsub ht).2.trans ho.2.le)⟩
  have hys (i : Fin k) := (hy.smooth i).mono (prod_mono hsub Subset.rfl)
  have hres := (almostRadialPotential_heat_residual_le_splitting_errors
    (r := r) (p := p₀.1) (z := p₁.1) hS hK hg has hsd.le hdT hdU
    p₀.2.2.2 p₁.2.2.2 hcarrier hys).2
  change Z B ≤ Z D + Real.sqrt (n : ℝ) * Real.sqrt (d - s) * Real.sqrt (Z F) +
    2 * Real.sqrt (k : ℝ) * Real.sqrt (d - s) * Real.sqrt (Z G) at hres
  have unscale (m : ℕ) (X : ℝ) (hb : r⁻¹ ^ m * X ≤ σ) : X ≤ σ * r ^ m := by
    have hh := mul_le_mul_of_nonneg_left hb (pow_nonneg hr.le m)
    have he : r ^ m * (r⁻¹ ^ m * X) = X := by
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hr.ne', one_pow, one_mul]
    rw [he] at hh
    simpa only [mul_comm] using hh
  have hG' : Z G ≤ σ * r ^ 2 := unscale 2 _ hGb
  have hH' : Z F ≤ σ * r ^ 2 := unscale 2 _ hHb
  have hD' : Z D ≤ σ * r ^ 2 := unscale 2 _ hDb
  have hE' : Z E ≤ σ * r ^ 4 := unscale 4 _ hEb
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hkn : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hk
  have hnk : 0 ≤ (n : ℝ) - (k : ℝ) := sub_nonneg.mpr hkn
  have hsqrtn : Real.sqrt (n : ℝ) ≤ (n : ℝ) + 1 := by
    nlinarith only [Real.sq_sqrt hn.le, Real.sqrt_nonneg (n : ℝ), sq_nonneg (n : ℝ), hn]
  have hsqrtk : Real.sqrt (k : ℝ) ≤ (n : ℝ) + 1 :=
    (Real.sqrt_le_sqrt hkn).trans hsqrtn
  have hlen : d - s ≤ L ^ 2 := by
    have hh := mul_nonneg hζ.1.le (sq_nonneg L)
    dsimp only [d, s]
    linarith only [hh]
  have hsqrtlen : Real.sqrt (d - s) ≤ L := by
    simpa only [Real.sqrt_sq hL.le] using Real.sqrt_le_sqrt hlen
  have hsqrtE : Real.sqrt (σ * r ^ 2) = Real.sqrt σ * r := by
    rw [Real.sqrt_mul hσ.1.le, Real.sqrt_sq hr.le]
  have hsqrtH := Real.sqrt_le_sqrt hH'
  have hsqrtG := Real.sqrt_le_sqrt hG'
  rw [hsqrtE] at hsqrtH hsqrtG
  have hB : Z B ≤ L ^ 2 / 16 := by
    calc
      Z B ≤ σ * r ^ 2 + ((n : ℝ) + 1) * L * (Real.sqrt σ * r) +
          2 * ((n : ℝ) + 1) * L * (Real.sqrt σ * r) := by
        apply hres.trans
        gcongr
      _ = (σ + 3 * ((n : ℝ) + 1) * ℓ * Real.sqrt σ) * r ^ 2 := by dsimp only [L]; ring
      _ ≤ (ℓ ^ 2 / 16) * r ^ 2 := mul_le_mul_of_nonneg_right hσ.2.1 (sq_nonneg r)
      _ = L ^ 2 / 16 := by dsimp only [L]; ring
  have hτ : 0 < τ := (mul_pos hζ.1 hL2).trans_le hτrange.1
  have hτupper : 8 * (n : ℝ) * τ ≤ L ^ 2 := by
    have hh := (le_div_iff₀ (show (0 : ℝ) < 8 * (n : ℝ) by positivity)).mp hτrange.2
    simpa only [L, mul_comm] using hh
  have hsτ : s ≤ U - 2 * τ := by
    have hh := mul_le_mul_of_nonneg_right hn1 hτ.le
    dsimp only [s]
    nlinarith only [hτupper, hh, hτ]
  have hτd : U - τ ≤ d := sub_le_sub_left hτrange.1 U
  have hρ : U - ρ ^ 2 ∈ Icc s d :=
    ⟨sub_le_sub_left hρrange.2 U, sub_le_sub_left hρrange.1 U⟩
  have hmean := conjugate_mean_ge_positive_average_sub_errors hK hg has hdU p₁.2.2.2
    p₁.1 q hq hτ hsτ hτd hρ (c := 2 * ((n : ℝ) - (k : ℝ)))
  change (τ⁻¹ * ∫ t in (U - 2 * τ)..(U - τ), ∫ x, max (q t x) 0 ∂ν t) -
    2 * ((n : ℝ) - (k : ℝ)) * (3 * τ / 2 - ρ ^ 2) - Z B -
      (4 * τ)⁻¹ * Z E ≤ ∫ x, q (U - ρ ^ 2) x ∂ν (U - ρ ^ 2) at hmean
  have hEsmall : (4 * τ)⁻¹ * Z E ≤ L ^ 2 / 16 := by
    rw [← div_eq_inv_mul]
    apply (div_le_iff₀ (show 0 < 4 * τ by positivity)).mpr
    have hcapE := mul_le_mul_of_nonneg_right hσ.2.2 (pow_nonneg hr.le 4)
    have hτL := mul_le_mul_of_nonneg_right hτrange.1 (sq_nonneg L)
    dsimp only [L] at hτL ⊢
    nlinarith only [hE', hcapE, hτL]
  have hdrift : 2 * ((n : ℝ) - (k : ℝ)) * (3 * τ / 2 - ρ ^ 2) ≤ 3 * (n : ℝ) * τ := by
    nlinarith only [mul_nonneg hnk (sq_nonneg ρ),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hτ.le]
  change L ^ 2 / 2 ≤ ∫ x, q (U - ρ ^ 2) x ∂ν (U - ρ ^ 2)
  nlinarith only [hmean, hpositive, hB, hEsmall, hdrift, hτupper]

end RicciFlow.Bamler.Structure

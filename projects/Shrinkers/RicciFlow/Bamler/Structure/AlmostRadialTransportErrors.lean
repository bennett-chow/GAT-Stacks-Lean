/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostRadialEarlierPole
import RicciFlow.Bamler.Structure.StrongSplittingGramEarlierPole
import RicciFlow.Bamler.Structure.SplittingExtensionErrorParameters
import RicciFlow.Bamler.Transport.Neighborhoods

/-! # All five radial errors from actual transport-ball membership

The quantitative primary-data form of Bamler III eq_bounds_wrt_x1t1.
The common threshold precedes the flow, poles, coordinates and positive scale.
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

/-- Actual P* membership and original strong/selfsimilar/static data give
all five arbitrarily small normalized errors on the target radial band. -/
theorem IsStrongSplittingMap.almostRadial_errors_on_transport_band
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b δ r Y A ε ℓ ζ σ : ℝ} {p₀ p₁ : SlabPoint M a b}
    {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K p₀.2.1 δ r p₀.1 y)
    (hss : IsAlmostSelfsimilar S K p₀.2.1 δ r p₀.1)
    (hst : IsAlmostStatic S K p₀.2.1 δ r p₀.1)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart p₀.2.1 δ r) (hflow : Ioo a p₀.2.1 ⊆ J.regular)
    (hε : 0 < ε) (hℓ : ℓ ∈ Ioo (0 : ℝ) 1) (hζ : ζ ∈ Ioo (0 : ℝ) 1) (hσ : 0 < σ)
    (hsmall : δ ≤ splittingExtensionErrorThreshold (Module.finrank ℝ E) Y A ε (ζ * ℓ ^ 2) σ)
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (p₀.2.1 - r ^ 2) p₀.2.1 p₀.1)
    (hbefore : p₁.2.1 ≤ p₀.2.1 - ε * r ^ 2) :
    let ho := splitting_time_order (T := p₀.2.1) hss.epsilon_pos hss.epsilon_lt_one hss.radius_pos
    letI : PreconnectedSpace M :=
      hK.preconnectedSpace ((ha.trans_lt (ho.1.trans ho.2)).trans_le p₀.2.2.2)
    p₁ ∈ transportBall S.base.metric K hK p₀ (A * r) →
    let g := S.base.metric
    let q := almostRadialPotential g K p₀.2.1 r p₀.1 y
    let ν := fun t => conjugateKernelMeasure g K p₁.2.1 p₁.1 t
    let s := p₁.2.1 - (ℓ * r) ^ 2
    let d := p₁.2.1 - ζ * (ℓ * r) ^ 2
    let G := fun t => ∫ x, (∑ i : Fin k, ∑ j : Fin k,
      |(g t).inner x (gradientFun (g t) (y i t) x)
        (gradientFun (g t) (y j t) x) - (if i = j then 1 else 0)| ^ 2) ∂ν t
    let Hq := fun t => ∫ x, normSq0S (g t) x 2
      (hessTensorAt (g t) (q t) x - (2 : ℝ) • (metricTensor0S (g t) x - ∑ i : Fin k,
        (differential1FormFun (I := I) (y i t) x).product
          (differential1FormFun (I := I) (y i t) x))) ∂ν t
    let Pq := fun i t => ∫ x, |(g t).inner x (gradientFun (g t) (q t) x)
      (gradientFun (g t) (y i t) x)| ∂ν t
    let Eq := fun t => ∫ x, |normGradSqFun (g t) (q t) x - 4 * q t x| ∂ν t
    let Dq := fun t => ∫ x, |deriv (fun v => q v x) t| ∂ν t
    let B := fun F => ∫ t in s..d, F t
    k ≤ Module.finrank ℝ E ∧
      ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry q) (Icc s d ×ˢ univ) ∧
      IntegrableOn G (Icc s d) ∧ IntegrableOn Hq (Icc s d) ∧
      (∀ i, IntegrableOn (Pq i) (Icc s d)) ∧
      IntegrableOn Eq (Icc s d) ∧ IntegrableOn Dq (Icc s d) ∧
      r⁻¹ ^ 2 * B G ≤ σ ∧ r⁻¹ ^ 2 * B Hq ≤ σ ∧
      (∑ i : Fin k, r⁻¹ ^ 3 * B (Pq i)) ≤ σ ∧
      r⁻¹ ^ 4 * B Eq ≤ σ ∧ r⁻¹ ^ 2 * B Dq ≤ σ := by
  classical
  dsimp only
  intro hmem
  let n := Module.finrank ℝ E
  let T := p₀.2.1
  let U := p₁.2.1
  let β := (A ^ 2 + 1)⁻¹
  let θ := ζ * ℓ ^ 2
  let η := splittingExtensionSourceTolerance n Y A ε θ σ
  let C := crossPoleTransferBound n (Y + 1) A β θ
  let s := U - (ℓ * r) ^ 2
  let d := U - ζ * (ℓ * r) ^ 2
  have hr := hss.radius_pos
  have hδ := hss.epsilon_pos
  have hTb : T ≤ b := p₀.2.2.2
  have ho := splitting_time_order (T := T) hδ hss.epsilon_lt_one hr
  let : PreconnectedSpace M :=
    hK.preconnectedSpace ((ha.trans_lt (ho.1.trans ho.2)).trans_le hTb)
  have hA2 : 0 < A ^ 2 + 1 := by positivity
  have hβ : 0 < β := inv_pos.mpr hA2
  have hℓsq : ℓ ^ 2 < 1 := by nlinarith only [hℓ.1, hℓ.2]
  have hθ : θ ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨mul_pos hζ.1 (sq_pos_of_pos hℓ.1), ?_⟩
    exact (mul_lt_mul_of_pos_right hζ.2 (sq_pos_of_pos hℓ.1)).trans (by simpa using hℓsq)
  have hη := splittingExtensionSourceTolerance_spec n Y A θ hε hσ
  have hcap := splittingExtensionErrorThreshold_spec n Y A hε hθ.1 hσ
  have hrad : δ ≤ min (crossPoleTransferThreshold n (Y + 1) A β θ)
      (almostRadialThreshold n Y η) := hsmall.trans hcap.2.1
  have hgram : δ ≤ min (crossPoleTransferThreshold n (Y + 1) A β θ)
      (min (strongSplittingWeightedGramTolerance n η) (η / 2)) := hsmall.trans hcap.2.2.1
  have hdim : δ ≤ weakSplittingDimensionThreshold n := hsmall.trans hcap.2.2.2
  have hweak : IsWeaklySplit S.base.metric K T δ r p₀.1 (k : ℤ) := by
    unfold IsWeaklySplit
    simpa only [Int.toNat_natCast] using ⟨y, hy.isWeakSplittingMap hδ hss.epsilon_lt_one hr⟩
  have hk : k ≤ n := by
    exact_mod_cast hweak.dimension_le_of_small_epsilon hK hg ha hTb hδ hr hdim
  have horder : U ≤ T := hbefore.trans
    (sub_le_self _ (mul_nonneg hε.le (sq_nonneg r)))
  obtain ⟨hwA, hwT, hwU, _, hW⟩ := hmem
  have hsep : |T - U| ≤ β⁻¹ * r ^ 2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr horder)]
    have hh : T - A ^ 2 * r ^ 2 ≤ U := by simpa only [mul_pow] using hwU
    dsimp only [β]
    rw [inv_inv]
    nlinarith only [hh, sq_nonneg r]
  have hw : T - (A * r) ^ 2 ∈ Icc (U - β⁻¹ * r ^ 2) U := by
    refine ⟨?_, hwU⟩
    dsimp only [β]
    rw [inv_inv, mul_pow]
    nlinarith only [horder, sq_nonneg r]
  have hsd : s ≤ d := sub_le_sub_left
    (mul_le_of_le_one_left (sq_nonneg (ℓ * r)) hζ.2.le) U
  have hband : Icc s d ⊆ Icc (U - r ^ 2) (U - θ * r ^ 2) := by
    apply Icc_subset_Icc
    · dsimp only [s]
      rw [mul_pow]
      exact sub_le_sub_left (mul_le_of_le_one_left (sq_nonneg r) hℓsq.le) U
    · dsimp only [d, θ]
      rw [mul_pow, mul_assoc]
  have hsource : Icc s d ⊆ Icc (splittingStart T η r) (splittingEnd T η r) := by
    have hinv : A ^ 2 + 1 ≤ η⁻¹ := by
      have hh := inv_anti₀ hη.1.1 hη.2.2.1
      simpa only [inv_inv] using hh
    have hleft : T - A ^ 2 * r ^ 2 ≤ U := by simpa only [mul_pow] using hwU
    apply Icc_subset_Icc
    · have hh := mul_le_mul_of_nonneg_right hinv (sq_nonneg r)
      have hl := mul_le_of_le_one_left (sq_nonneg r) hℓsq.le
      dsimp only [splittingStart, s]
      rw [mul_pow]
      nlinarith only [hh, hl, hleft]
    · have he := mul_le_mul_of_nonneg_right hη.2.1 (sq_nonneg r)
      have hd := mul_nonneg hζ.1.le (sq_nonneg (ℓ * r))
      dsimp only [splittingEnd, d]
      linarith only [he, hbefore, hd]
  have hW' :
      let hδβ := (hrad.trans (min_le_left _ _)).trans
        (crossPoleTransferThreshold_pos_le n (Y + 1) A hβ hθ.1).2.1
      let hw' := distanceExpansion_initial_time_valid (T₀ := T) (T₁ := U)
        (t := T - (A * r) ^ 2) hβ hδ hδβ ha hsep
        (by simpa only [min_eq_right horder] using hw)
      (riemannianWassersteinOne (S.base.metric (T - (A * r) ^ 2))
        (conjugateKernelProbability S.base.metric K hK hw'.1 hw'.2.1 hTb p₀.1)
        (conjugateKernelProbability S.base.metric K hK hw'.1 hw'.2.2
          (horder.trans hTb) p₁.1)).toReal ≤ A * r := hW.le
  have hR := hy.almostRadial_errors_at_earlier_pole hss hst hS hK hg ha hTb hflow
    ⟨hη.1.1, hη.1.2.trans_lt (by norm_num)⟩ hβ hθ horder hrad hanchor hsep hw p₁.1
    hsd hband hsource hW'
  have hG := hy.gram_error_at_earlier_pole hss hS hK hg ha hTb hflow hη.1 hβ hθ horder
    hgram hanchor hsep hw p₁.1 hsd hband hsource hW'
  have hC : 0 < C := crossPoleTransferBound_pos _ _ _ _ _
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hkn : (k : ℝ) ≤ (n : ℝ) + 1 :=
    (Nat.cast_le.mpr hk).trans (le_add_of_nonneg_right (by norm_num))
  have hk2 : (k : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg k) hkn 2
  have hCk : C * (k : ℝ) ^ 2 * η ≤ σ :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk2 hC.le) hη.1.1.le).trans hη.2.2.2
  have hCη : C * η ≤ σ := by
    have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith only [hn, sq_nonneg (n : ℝ)]
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hC.le) hη.1.1.le
    simpa only [mul_one] using hh.trans hη.2.2.2
  have hlen : d - s ≤ r ^ 2 := by
    have hl := mul_le_of_le_one_left (sq_nonneg r) hℓsq.le
    have hz := mul_nonneg hζ.1.le (sq_nonneg (ℓ * r))
    dsimp only [d, s]
    rw [mul_pow] at hz ⊢
    nlinarith only [hl, hz]
  have hGbound : (∫ t in s..d, ∫ x, (∑ i : Fin k, ∑ j : Fin k,
      |(S.base.metric t).inner x (gradientFun (S.base.metric t) (y i t) x)
        (gradientFun (S.base.metric t) (y j t) x) - (if i = j then 1 else 0)| ^ 2)
        ∂conjugateKernelMeasure S.base.metric K U p₁.1 t) ≤ σ * r ^ 2 :=
    hG.2.trans ((mul_le_mul_of_nonneg_right hCk (sub_nonneg.mpr hsd)).trans
      (mul_le_mul_of_nonneg_left hlen hσ.le))
  obtain ⟨hq, hHi, hPi, hEi, hDi, hHb, hPb, hEb, hDb⟩ := hR
  refine ⟨hk, hq, hG.1, hHi, hPi, hEi, hDi, ?_, hHb.trans hCη, hPb.trans hCη,
    hEb.trans hCη, hDb.trans hCη⟩
  have hh := mul_le_mul_of_nonneg_left hGbound (sq_nonneg r⁻¹)
  have he : r⁻¹ ^ 2 * (σ * r ^ 2) = σ := by field_simp
  rwa [he] at hh

end RicciFlow.Bamler.Structure

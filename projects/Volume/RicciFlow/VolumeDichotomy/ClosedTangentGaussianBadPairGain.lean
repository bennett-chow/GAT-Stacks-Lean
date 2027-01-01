/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentGaussianBadPairLevels
import RicciFlow.VolumeDichotomy.ClosedTangentGaussianNormalizedMoments
import RicciFlow.VolumeDichotomy.ClosedTangentGaussianLevelClosure
import RicciFlow.VolumeDichotomy.ClosedTangentGaussianTransportTriangle
import RicciFlow.VolumeDichotomy.ClosedTangentGaussianPrefactorCoercivity

/-! # The actual bad-pair logarithmic prefactor gain -/
noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Bamler.HeatKernelBootstrap RicciFlow.Bamler.Variance
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy

private theorem pair_log_separation
    {A L d gap : ℝ} (hA : 0 < A) (hL : 0 < L) (hgap : 0 < gap)
    (hquad : A ^ 2 ≤ 32 * L ^ 2 * Real.exp (-d ^ 2 / (8 * gap))) :
    Real.log A ≤ Real.log (8 * L) - d ^ 2 / (16 * gap) := by
  have he : (Real.exp (-d ^ 2 / (16 * gap))) ^ 2 =
      Real.exp (-d ^ 2 / (8 * gap)) := by
    rw [pow_two (Real.exp (-d ^ 2 / (16 * gap))), ← Real.exp_add]
    congr 1
    field_simp [hgap.ne']
    ring
  have hs : A ^ 2 ≤ (8 * L * Real.exp (-d ^ 2 / (16 * gap))) ^ 2 := by
    rw [mul_pow, he]
    have hh := mul_nonneg (sq_nonneg L) (Real.exp_pos (-d ^ 2 / (8 * gap))).le
    nlinarith only [hquad, hh]
  have hup := (sq_le_sq₀ hA.le (by positivity)).mp hs
  have hl := Real.log_le_log hA hup
  rw [Real.log_mul (mul_pos (by norm_num) hL).ne' (Real.exp_ne_zero _),
    Real.log_exp] at hl
  simpa only [sub_eq_add_neg, neg_div] using hl

private theorem normalized_moment_ratio
    {τ ρ Q M₁ M₂ : ℝ} (hτ : 0 < τ) (hρ : 0 < ρ) (hQ : 0 < Q)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) :
    ((Real.sqrt M₁ / Real.sqrt τ) ^ 2 + (Real.sqrt M₂ / Real.sqrt τ) ^ 2) /
      (Q * (ρ / τ)) = (M₁ + M₂) / (Q * ρ) := by
  simp only [div_pow, Real.sq_sqrt hM₁, Real.sq_sqrt hM₂, Real.sq_sqrt hτ.le]
  field_simp [hτ.ne', hρ.ne', hQ.ne']

private theorem normalized_separation_ratio
    {τ ρ d : ℝ} (hτ : 0 < τ) (hρτ : ρ < τ) :
    (d / Real.sqrt τ) ^ 2 / (16 * (1 - ρ / τ)) = d ^ 2 / (16 * (τ - ρ)) := by
  have hden : 0 < 1 - ρ / τ := sub_pos.mpr ((div_lt_one₀ hτ).mpr hρτ)
  rw [div_pow, Real.sq_sqrt hτ.le]
  field_simp [hτ.ne', hden.ne', (sub_pos.mpr hρτ).ne']

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The quantitative gain at a genuinely bad physical pair. The level masses,
separation, minimizers, entropy variation and transport triangle are all derived
from the same actual Ricci-flow kernel; the sole prior is its intermediate pair
Gaussian, as required for the bootstrap. -/
theorem actual_kernel_bad_pair_log_prefactor_gain
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s r t : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (has : a ≤ s) (hsr : s < r) (hrt : r < t) (htb : t ≤ b)
    (hn : 0 < Module.finrank ℝ E) {κ p Q Z : ℝ}
    (hκ : 0 ≤ κ) (hp₄ : 4 ≤ p) (hQ : 0 < Q) (hZ : 0 < Z) (hQp : 4 * Q ≤ p)
    (hscale : (r - s) * p = t - s)
    (hR : ∀ y, -κ / (t - s) ≤ metricScalarAt (S.family.metric s) y)
    (x y₁ y₂ z : M) (hz : IsHnCenter S.family.metric K x t r z)
    (hprior : ∀ v u w : M, K v r u s * K v r w s ≤
      Z * Real.exp (-2 * pointedNashEntropy S.family.metric K s r v) *
        (r - s) ^ (-(Module.finrank ℝ E : ℝ)) *
        Real.exp (-(riemannianEDistOf (S.family.metric s) u w).toReal ^ 2 /
          (Q * (r - s)))) :
    let n : ℝ := Module.finrank ℝ E
    let D₀ := kernelBound (Module.finrank ℝ E) κ
    let L := D₀ ^ 2 * p ^ n * Real.exp (4 * p * (n / 2 + κ))
    let J := Real.sqrt (p * (n / 2 + κ))
    let F := (t - s) ^ n * Real.exp (2 * pointedNashEntropy S.family.metric K s t x)
    let R := (riemannianEDistOf (S.family.metric s) y₁ y₂).toReal
    let T := 1 + (4 * L * D₀ ^ 2 + 96 * L ^ 2) * Real.exp (Hn (Module.finrank ℝ E))
    let A := F * (K x t y₁ s * K x t y₂ s)
    T * Real.exp (-R ^ 2 / (64 * (t - s))) < A →
      5 * (Real.log A + R ^ 2 / (64 * (t - s))) ≤
        2 * Real.log Z + 4 * Real.log (8 * L) +
        (2 * Real.log 2 + n * Real.log p + n + n * Real.log (4 * Real.pi) +
          2 * J * Real.sqrt (Hn (Module.finrank ℝ E))) + 5120 * J ^ 2 := by
  dsimp only
  let n : ℝ := Module.finrank ℝ E
  let τ := t - s
  let ρ := r - s
  let D₀ := kernelBound (Module.finrank ℝ E) κ
  let L := D₀ ^ 2 * p ^ n * Real.exp (4 * p * (n / 2 + κ))
  let J := Real.sqrt (p * (n / 2 + κ))
  let F := τ ^ n * Real.exp (2 * pointedNashEntropy S.family.metric K s t x)
  let R := (riemannianEDistOf (S.family.metric s) y₁ y₂).toReal
  let T := 1 + (4 * L * D₀ ^ 2 + 96 * L ^ 2) * Real.exp (Hn (Module.finrank ℝ E))
  let A := F * (K x t y₁ s * K x t y₂ s)
  let U := fun w => {v | K x t w s / 2 ≤ K v r w s} ∩
    riemannianBallOf (S.family.metric r) z R
  let C := 2 * Real.log 2 + n * Real.log p + n + n * Real.log (4 * Real.pi) +
    2 * J * Real.sqrt (Hn (Module.finrank ℝ E))
  change T * Real.exp (-R ^ 2 / (64 * τ)) < A →
    5 * (Real.log A + R ^ 2 / (64 * τ)) ≤
      2 * Real.log Z + 4 * Real.log (8 * L) + C + 5120 * J ^ 2
  intro hbad
  have hp : 0 < p := lt_of_lt_of_le (by norm_num) hp₄
  have hτ : 0 < τ := sub_pos.mpr (hsr.trans hrt)
  have hρ : 0 < ρ := sub_pos.mpr hsr
  have hρτ : ρ < τ := by dsimp only [ρ, τ]; linarith
  have hgap : 0 < t - r := sub_pos.mpr hrt
  have hL : 0 < L := by
    have hD : 0 < D₀ := kernelBound_pos hn hκ
    dsimp only [L]
    positivity
  have hA : 0 < A := by
    have hk₁ := hK.positive s t has (hsr.trans hrt) htb x y₁
    have hk₂ := hK.positive s t has (hsr.trans hrt) htb x y₂
    dsimp only [A, F]
    positivity
  have hlevels := actual_kernel_bad_pair_localized_levels S hS hK hg hflow hcarrier
    has hsr hrt htb hn hκ hp hscale hR x y₁ y₂ z hz
  dsimp only at hlevels
  change T * Real.exp (-R ^ 2 / (64 * τ)) < A →
    (U y₁).Nonempty ∧ (U y₂).Nonempty ∧ A ^ 2 < 32 * L ^ 2 *
      Real.exp (-(riemannianSetDist (S.family.metric r) (U y₁) (U y₂)) ^ 2 /
        (8 * (t - r))) at hlevels
  obtain ⟨hU₁, hU₂, hpair⟩ := hlevels hbad
  obtain ⟨v₁, v₂, hlev₁, hlev₂, hd₁, hd₂, hsep⟩ :=
    actual_kernel_localized_pair_minimizers hK has hsr hrt htb x y₁ y₂ z R hU₁ hU₂
  let V := (riemannianEDistOf (S.family.metric r) v₁ v₂).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hsep₀ := hV.trans hsep
  have hsepsq := (sq_le_sq₀ hV hsep₀).mpr hsep
  have hexpsep : Real.exp (-(riemannianSetDist (S.family.metric r) (U y₁) (U y₂)) ^ 2 /
      (8 * (t - r))) ≤ Real.exp (-V ^ 2 / (8 * (t - r))) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hsepsq) (by positivity))
  have hpairsq : A ^ 2 ≤ 32 * L ^ 2 * Real.exp (-V ^ 2 / (8 * (t - r))) :=
    hpair.le.trans (mul_le_mul_of_nonneg_left hexpsep (by positivity))
  have hlogsep := pair_log_separation hA hL hgap hpairsq
  have hfloor : -κ / ρ ≤ -κ / τ := by
    apply (div_le_div_iff₀ hρ hτ).mpr
    exact mul_le_mul_of_nonpos_left hρτ.le (neg_nonpos.mpr hκ)
  have hinner := fun y => hfloor.trans (hR y)
  have hm := actual_kernel_normalized_level_log_moment_bound S hS hK hg hflow hcarrier
    has hsr hrt htb hn hκ hp hQ hZ hscale hinner x z y₁ y₂ v₁ v₂ hz R
    hd₁ hd₂ hlev₁ hlev₂ hprior
  let M₁ := ∫ w, (riemannianEDistOf (S.family.metric s) y₁ w).toReal ^ 2
    ∂conjugateKernelMeasure S.family.metric K r v₁ s
  let M₂ := ∫ w, (riemannianEDistOf (S.family.metric s) y₂ w).toReal ^ 2
    ∂conjugateKernelMeasure S.family.metric K r v₂ s
  have hM₁ : 0 ≤ M₁ := integral_nonneg (fun _ => sq_nonneg _)
  have hM₂ : 0 ≤ M₂ := integral_nonneg (fun _ => sq_nonneg _)
  let d := R / Real.sqrt τ
  let c := V / Real.sqrt τ
  let u := Real.sqrt M₁ / Real.sqrt τ
  let v := Real.sqrt M₂ / Real.sqrt τ
  let θ := ρ / τ
  have hd : 0 ≤ d := by dsimp only [d, R]; positivity
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hu : 0 ≤ u := by dsimp only [u]; positivity
  have hv : 0 ≤ v := by dsimp only [v]; positivity
  have hθ : 0 < θ := div_pos hρ hτ
  have hθeq : θ = 1 / p := by
    apply (div_eq_div_iff hτ.ne' hp.ne').mpr
    simpa only [one_mul] using hscale
  have hθ₁ : θ ≤ 1 / 4 := by
    rw [hθeq]
    apply (div_le_div_iff₀ hp (by norm_num : (0 : ℝ) < 4)).mpr
    simpa only [one_mul] using hp₄
  have hQθ : Q * θ ≤ 1 / 4 := by
    rw [hθeq, mul_one_div]
    apply (div_le_div_iff₀ hp (by norm_num : (0 : ℝ) < 4)).mpr
    simpa only [one_mul, mul_one, mul_comm] using hQp
  have htri := actual_heat_columns_three_distance_le S hS hK hg
    (fun q hq => hflow ⟨hq.1, hq.2.trans_le (hrt.le.trans htb)⟩)
    has hsr (hrt.le.trans htb) v₁ v₂ y₁ y₂
  change R ≤ Real.sqrt M₁ + V + Real.sqrt M₂ at htri
  have htri' := div_le_div_of_nonneg_right htri (Real.sqrt_nonneg τ)
  have htriangle : d ≤ u + v + c := by
    change R / Real.sqrt τ ≤ Real.sqrt M₁ / Real.sqrt τ +
      Real.sqrt M₂ / Real.sqrt τ + V / Real.sqrt τ
    simpa only [add_div, add_assoc, add_comm, add_left_comm] using htri'
  have hlogsep' : Real.log A ≤ Real.log (8 * L) - c ^ 2 / (16 * (1 - θ)) := by
    dsimp only [c, θ]
    rw [normalized_separation_ratio hτ hρτ]
    have hgapid : τ - ρ = t - r := by dsimp only [τ, ρ]; ring
    rw [hgapid]
    exact hlogsep
  have hmoment : Real.log A + (u ^ 2 + v ^ 2) / (Q * θ) ≤
      2 * Real.log Z + C + 20 * J * d := by
    dsimp only [u, v, θ]
    rw [normalized_moment_ratio hτ hρ hQ hM₁ hM₂]
    change Real.log A + (M₁ + M₂) / (Q * ρ) ≤ 2 * Real.log Z + C + 2 * J * d at hm
    have hh := mul_nonneg (Real.sqrt_nonneg (p * (n / 2 + κ))) hd
    change 0 ≤ J * d at hh
    nlinarith only [hm, hh]
  have hgain := gaussian_pair_log_prefactor_coercivity hd hc hu hv hθ hθ₁ hQ hQθ
    htriangle hlogsep' hmoment
  have htarget : d ^ 2 / 64 = R ^ 2 / (64 * τ) := by
    dsimp only [d]
    rw [div_pow, Real.sq_sqrt hτ.le]
    field_simp [hτ.ne']
  rw [htarget] at hgain
  exact hgain

end RicciFlow.VolumeDichotomy

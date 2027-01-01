/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentGaussianBadPairGain
import RicciFlow.VolumeDichotomy.ClosedTangentGaussianUniformConstant
import RicciFlow.VolumeDichotomy.ClosedTangentGaussianFixedSourcePair
import RicciFlow.VolumeDichotomy.ClosedTangentGaussianPrefactorDescent
import RicciFlow.Bamler.Entropy.Signs

/-! # The dimension-and-scalar pair Gaussian for the actual closed kernel -/
noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor.Coordinates
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Bamler.HeatKernelBootstrap RicciFlow.Bamler.Variance
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy

private theorem normalized_pair_iff {τ n N k Z G : ℝ} (hτ : 0 < τ) :
    (τ ^ n * Real.exp (2 * N)) * k ≤ Z * G ↔
      k ≤ Z * Real.exp (-2 * N) * τ ^ (-n) * G := by
  have hF : 0 < τ ^ n * Real.exp (2 * N) := by positivity
  have heq : Z * G / (τ ^ n * Real.exp (2 * N)) =
      Z * Real.exp (-2 * N) * τ ^ (-n) * G := by
    rw [Real.rpow_neg hτ.le, neg_mul, Real.exp_neg]
    ring
  rw [← heq, le_div_iff₀ hF]
  constructor
  · intro h
    simpa only [mul_comm] using h
  · intro h
    simpa only [mul_comm] using h


private theorem log_budget_of_square_prefactor
    {Z W C : ℝ} (hZ : 0 < Z) (hW : 1 ≤ W)
    (hZW : Real.exp C * Z ^ 2 ≤ W) :
    2 * Real.log Z + C ≤ 5 * Real.log W := by
  have hh := Real.log_le_log (mul_pos (Real.exp_pos C) (sq_pos_of_pos hZ)) hZW
  rw [Real.log_mul (Real.exp_ne_zero C) (pow_ne_zero 2 hZ.ne'),
    Real.log_exp, Real.log_pow] at hh
  norm_num at hh
  have hlogW := Real.log_nonneg hW
  linarith

private theorem log_budget_for_halving
    {Z C : ℝ} (hZ : 1 ≤ Z) (hCZ : 32 * Real.exp C < Z) :
    2 * Real.log Z + C ≤ 5 * Real.log (Z / 2) := by
  let A := Real.exp ((2 * Real.log Z + C) / 5)
  have hA : 0 < A := Real.exp_pos _
  have hcoerc : 5 * (Real.log A + (0 : ℝ) ^ 2 / 64) ≤ 2 * Real.log Z + C := by
    have he : 5 * (Real.log A + (0 : ℝ) ^ 2 / 64) = 2 * Real.log Z + C := by
      dsimp only [A]
      rw [Real.log_exp]
      ring
    exact he.le
  have hh := gaussian_pair_prefactor_halving_of_log_coercivity hA hZ hCZ hcoerc
  have hh' : A ≤ Z / 2 := by simpa using hh
  have hl := Real.log_le_log hA hh'
  dsimp only [A] at hl
  rw [Real.log_exp] at hl
  linarith

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private def NormalizedPairBound (g : ℝ → SmoothRiemannianMetric I M)
    (K : KernelFunction M) (s T Q Z : ℝ) : Prop :=
  ∀ t ∈ Ioc s T, ∀ x y₁ y₂ : M,
    ((t - s) ^ (Module.finrank ℝ E : ℝ) *
      Real.exp (2 * pointedNashEntropy g K s t x)) * (K x t y₁ s * K x t y₂ s) ≤
      Z * Real.exp (-(riemannianEDistOf (g s) y₁ y₂).toReal ^ 2 / (Q * (t - s)))

omit [I.Boundaryless] [ConnectedSpace M] in
private theorem normalizedPairBound_mono
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {s T Q Z W : ℝ}
    (hZW : Z ≤ W) (h : NormalizedPairBound g K s T Q Z) :
    NormalizedPairBound g K s T Q W := by
  intro t ht x y₁ y₂
  exact (h t ht x y₁ y₂).trans (mul_le_mul_of_nonneg_right hZW (Real.exp_pos _).le)

omit [I.Boundaryless] [ConnectedSpace M] in
private theorem normalizedPairBound_raw
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {s T Q Z : ℝ}
    (h : NormalizedPairBound g K s T Q Z) (t : ℝ) (ht : t ∈ Ioc s T) (x y₁ y₂ : M) :
    K x t y₁ s * K x t y₂ s ≤ Z * Real.exp (-2 * pointedNashEntropy g K s t x) *
      (t - s) ^ (-(Module.finrank ℝ E : ℝ)) *
      Real.exp (-(riemannianEDistOf (g s) y₁ y₂).toReal ^ 2 / (Q * (t - s))) :=
  (normalized_pair_iff (sub_pos.mpr ht.1)).mp (h t ht x y₁ y₂)

omit [I.Boundaryless] [ConnectedSpace M] in
private theorem normalizedPairBound_of_raw
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {s T Q Z : ℝ}
    (h : ∀ t ∈ Ioc s T, ∀ x y₁ y₂ : M,
      K x t y₁ s * K x t y₂ s ≤ Z * Real.exp (-2 * pointedNashEntropy g K s t x) *
        (t - s) ^ (-(Module.finrank ℝ E : ℝ)) *
        Real.exp (-(riemannianEDistOf (g s) y₁ y₂).toReal ^ 2 / (Q * (t - s)))) :
    NormalizedPairBound g K s T Q Z := by
  intro t ht x y₁ y₂
  exact (normalized_pair_iff (sub_pos.mpr ht.1)).mpr (h t ht x y₁ y₂)

private def stepL (n : ℕ) (κ p : ℝ) : ℝ :=
  (kernelBound n κ) ^ 2 * p ^ (n : ℝ) * Real.exp (4 * p * ((n : ℝ) / 2 + κ))

private def stepThreshold (n : ℕ) (κ p : ℝ) : ℝ :=
  let L := stepL n κ p
  1 + (4 * L * (kernelBound n κ) ^ 2 + 96 * L ^ 2) * Real.exp (Hn n)

private def stepError (n : ℕ) (κ p : ℝ) : ℝ :=
  let L := stepL n κ p
  let J := Real.sqrt (p * ((n : ℝ) / 2 + κ))
  4 * Real.log (8 * L) +
    (2 * Real.log 2 + (n : ℝ) * Real.log p + (n : ℝ) +
      (n : ℝ) * Real.log (4 * Real.pi) + 2 * J * Real.sqrt (Hn n)) + 5120 * J ^ 2

private theorem stepThreshold_pos (n : ℕ) (κ : ℝ) {p : ℝ} (hp : 0 < p) :
    0 < stepThreshold n κ p := by
  dsimp only [stepThreshold, stepL]
  positivity

private theorem normalizedPairBound_improve
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s T : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (has : a ≤ s) (hTb : T ≤ b) (hn : 0 < Module.finrank ℝ E)
    {κ Q Z p W : ℝ} (hκ : 0 ≤ κ) (hQ : 0 < Q) (hZ : 0 < Z)
    (hp₄ : 4 ≤ p) (hQp : 4 * Q ≤ p)
    (hR : ∀ y, -κ / (T - s) ≤ metricScalarAt (S.family.metric s) y)
    (hprior : NormalizedPairBound S.family.metric K s T Q Z)
    (hW : stepThreshold (Module.finrank ℝ E) κ p ≤ W)
    (hbudget : 2 * Real.log Z + stepError (Module.finrank ℝ E) κ p ≤ 5 * Real.log W) :
    NormalizedPairBound S.family.metric K s T 64 W := by
  let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt hn⟩
  have hp : 0 < p := lt_of_lt_of_le (by norm_num) hp₄
  have hWpos : 0 < W := (stepThreshold_pos (Module.finrank ℝ E) κ hp).trans_le hW
  have hSR (q : ℝ) (hq : q ∈ Ioo a b) (y : M) (V : TangentSpace I y) :
      -2 * ricciTensor (S.family.metric q) y V V ≤
        deriv (fun q' => (S.family.metric q').inner y V V) q := by
    have hd := metricDerivAt S hS ⟨q, hflow hq⟩ y V V
    change HasDerivAt _ (-2 * metricRicciAt (S.family.metric q) y (vec2 V V)) q at hd
    simpa only [metricRicciAt_apply_eq_ricciTensor, SolutionOn.family_metric] using hd.deriv.ge
  intro t ht x y₁ y₂
  let τ := t - s
  let ρ := τ / p
  let r := s + ρ
  let A := (τ ^ (Module.finrank ℝ E : ℝ) *
    Real.exp (2 * pointedNashEntropy S.family.metric K s t x)) * (K x t y₁ s * K x t y₂ s)
  let R := (riemannianEDistOf (S.family.metric s) y₁ y₂).toReal
  let e := Real.exp (-R ^ 2 / (64 * τ))
  change A ≤ W * e
  by_contra hfailure
  have hbadW : W * e < A := lt_of_not_ge hfailure
  have hτ : 0 < τ := sub_pos.mpr ht.1
  have hρ : 0 < ρ := div_pos hτ hp
  have hpg : 1 < p := lt_of_lt_of_le (by norm_num) hp₄
  have hρτ : ρ < τ := div_lt_self hτ hpg
  have hsr : s < r := by dsimp only [r]; linarith only [hρ]
  have hrt : r < t := by
    dsimp only [r]
    have hτid : s + τ = t := by dsimp only [τ]; ring
    linarith only [hρτ, hτid]
  have hrs : r - s = ρ := by dsimp only [r]; ring
  have hscale : (r - s) * p = t - s := by
    rw [hrs]
    dsimp only [ρ, τ]
    field_simp [hp.ne']
  have hτcap : τ ≤ T - s := sub_le_sub_right ht.2 s
  have hcap : 0 < T - s := hτ.trans_le hτcap
  have hfloor : -κ / τ ≤ -κ / (T - s) := by
    apply (div_le_div_iff₀ hτ hcap).mpr
    exact mul_le_mul_of_nonpos_left hτcap (neg_nonpos.mpr hκ)
  have hRquery : ∀ y, -κ / (t - s) ≤ metricScalarAt (S.family.metric s) y :=
    fun y => hfloor.trans (hR y)
  obtain ⟨z, hz⟩ := hK.exists_isHnCenter hg hSR (has.trans hsr.le) hrt.le
    (ht.2.trans hTb) x
  have hraw (v u w : M) :
      K v r u s * K v r w s ≤ Z *
        Real.exp (-2 * pointedNashEntropy S.family.metric K s r v) *
        (r - s) ^ (-(Module.finrank ℝ E : ℝ)) *
        Real.exp (-(riemannianEDistOf (S.family.metric s) u w).toReal ^ 2 /
          (Q * (r - s))) :=
    normalizedPairBound_raw hprior r ⟨hsr, hrt.le.trans ht.2⟩ v u w
  have he : 0 < e := Real.exp_pos _
  have hbad : stepThreshold (Module.finrank ℝ E) κ p * e < A :=
    (mul_le_mul_of_nonneg_right hW he.le).trans_lt hbadW
  have hgain := actual_kernel_bad_pair_log_prefactor_gain S hS hK hg hflow hcarrier
    has hsr hrt (ht.2.trans hTb) hn hκ hp₄ hQ hZ hQp hscale hRquery
    x y₁ y₂ z hz hraw
  dsimp only at hgain
  have hgain' : 5 * (Real.log A + R ^ 2 / (64 * τ)) ≤
      2 * Real.log Z + stepError (Module.finrank ℝ E) κ p := by
    have hh := hgain hbad
    simpa only [stepError, stepL, add_assoc] using hh
  have hlog := Real.log_lt_log (mul_pos hWpos he) hbadW
  dsimp only [e] at hlog
  rw [Real.log_mul hWpos.ne' (Real.exp_ne_zero _), Real.log_exp] at hlog
  rw [neg_div] at hlog
  have hgt : 5 * Real.log W < 5 * (Real.log A + R ^ 2 / (64 * τ)) := by
    linarith only [hlog]
  exact (not_lt_of_ge hbudget) (hgt.trans_le hgain')

private theorem normalizedPairBound_exists_seed
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s T : ℝ} {K : KernelFunction M}
    (hclosed : RicciFlow.Geometry.IsRicciFlowOn S.family.metric (Icc a b)) (hab : a < b)
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (has : a ≤ s) (hTb : T ≤ b) (hdim : 2 ≤ Module.finrank ℝ E) :
    ∃ Q Z : ℝ, 0 < Q ∧ 0 < Z ∧ NormalizedPairBound S.family.metric K s T Q Z := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨Q, Z, hQ, hZ, hseed⟩ :=
    closedRicciKernel_exists_fixed_source_pair_gaussian hclosed hab hK hdim has
  refine ⟨Q, Z, hQ, hZ, ?_⟩
  apply normalizedPairBound_of_raw
  intro t ht x y₁ y₂
  have hτpos : 0 < t - s := sub_pos.mpr ht.1
  have hN := pointedNashEntropy_nonpos S hS hK hg (ht.2.trans hTb)
    (fun q hq => hflow ⟨hq.1, hq.2.trans_le (ht.2.trans hTb)⟩)
    (fun q hq => hcarrier ⟨hq.1, hq.2.trans (ht.2.trans hTb)⟩)
    ⟨sub_pos.mpr ht.1, sub_le_sub_left has t⟩ x
  rw [show t - (t - s) = s by ring] at hN
  have he : 1 ≤ Real.exp (-2 * pointedNashEntropy S.family.metric K s t x) :=
    Real.one_le_exp_iff.mpr (by linarith only [hN])
  have hbase : 0 ≤ Z * (t - s) ^ (-(Module.finrank ℝ E : ℝ)) *
      Real.exp (-(riemannianEDistOf (S.family.metric s) y₁ y₂).toReal ^ 2 /
        (Q * (t - s))) := by positivity
  calc
    _ ≤ Z * (t - s) ^ (-(Module.finrank ℝ E : ℝ)) *
        Real.exp (-(riemannianEDistOf (S.family.metric s) y₁ y₂).toReal ^ 2 /
          (Q * (t - s))) := hseed t ht.1 (ht.2.trans hTb) x y₁ y₂
    _ = (Z * (t - s) ^ (-(Module.finrank ℝ E : ℝ)) *
        Real.exp (-(riemannianEDistOf (S.family.metric s) y₁ y₂).toReal ^ 2 /
          (Q * (t - s)))) * 1 := by ring
    _ ≤ (Z * (t - s) ^ (-(Module.finrank ℝ E : ℝ)) *
        Real.exp (-(riemannianEDistOf (S.family.metric s) y₁ y₂).toReal ^ 2 /
          (Q * (t - s)))) *
        Real.exp (-2 * pointedNashEntropy S.family.metric K s t x) :=
      mul_le_mul_of_nonneg_left he hbase
    _ = _ := by ring

private theorem normalizedPairBound_uniform
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s T : ℝ} {K : KernelFunction M}
    (hclosed : RicciFlow.Geometry.IsRicciFlowOn S.family.metric (Icc a b)) (hab : a < b)
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (has : a ≤ s) (hTb : T ≤ b) (hdim : 2 ≤ Module.finrank ℝ E)
    {κ : ℝ} (hκ : 0 ≤ κ)
    (hR : ∀ y, -κ / (T - s) ≤ metricScalarAt (S.family.metric s) y) :
    NormalizedPairBound S.family.metric K s T 64
      (coarsePairGaussianCoefficient (Module.finrank ℝ E) κ) := by
  let n := Module.finrank ℝ E
  have hn : 0 < Module.finrank ℝ E := by omega
  obtain ⟨Q₀, Z₀, hQ₀, hZ₀, hseed⟩ :=
    normalizedPairBound_exists_seed S hS hclosed hab hK hg hflow hcarrier has hTb hdim
  let p₀ := 4 * (Q₀ + 1)
  have hp₀ : 0 < p₀ := by dsimp only [p₀]; positivity
  have hp₀₄ : 4 ≤ p₀ := by dsimp only [p₀]; linarith only [hQ₀]
  have hQp₀ : 4 * Q₀ ≤ p₀ := by dsimp only [p₀]; linarith
  let W₀ := stepThreshold n κ p₀ + 1 + Real.exp (stepError n κ p₀) * Z₀ ^ 2
  have hthreshold₀ := stepThreshold_pos n κ hp₀
  have hproduct₀ : 0 ≤ Real.exp (stepError n κ p₀) * Z₀ ^ 2 := by positivity
  have hW₀ : 0 < W₀ := by dsimp only [W₀]; linarith only [hthreshold₀, hproduct₀]
  have hW₀₁ : 1 ≤ W₀ := by dsimp only [W₀]; linarith only [hthreshold₀, hproduct₀]
  have hW₀threshold : stepThreshold n κ p₀ ≤ W₀ := by
    dsimp only [W₀]
    linarith only [hproduct₀]
  have hW₀product : Real.exp (stepError n κ p₀) * Z₀ ^ 2 ≤ W₀ := by
    dsimp only [W₀]
    linarith only [hthreshold₀]
  have hbudget₀ := log_budget_of_square_prefactor hZ₀ hW₀₁ hW₀product
  have hstart : NormalizedPairBound S.family.metric K s T 64 W₀ :=
    normalizedPairBound_improve S hS hK hg hflow hcarrier has hTb hn hκ hQ₀ hZ₀
      hp₀₄ hQp₀ hR hseed hW₀threshold hbudget₀
  let B := coarsePairGaussianCoefficient n κ
  have hB : 0 < B := coarsePairGaussianCoefficient_pos n κ
  have hBdef : B = 1 + 2 * stepThreshold n κ 260 + 32 * Real.exp (stepError n κ 260) := by
    simp only [B, coarsePairGaussianCoefficient, stepThreshold, stepError, stepL, add_assoc]
  have hthreshold := stepThreshold_pos n κ (show (0 : ℝ) < 260 by norm_num)
  have hexp := Real.exp_pos (stepError n κ 260)
  have hB₁ : 1 ≤ B := by rw [hBdef]; linarith only [hthreshold, hexp]
  have hBthreshold : 2 * stepThreshold n κ 260 ≤ B := by
    rw [hBdef]
    linarith only [hexp]
  have hBexp : 32 * Real.exp (stepError n κ 260) < B := by
    rw [hBdef]
    linarith only [hthreshold]
  have hhalf (Z : ℝ) (hBZ : B < Z)
      (hvalid : NormalizedPairBound S.family.metric K s T 64 Z) :
      NormalizedPairBound S.family.metric K s T 64 (Z / 2) := by
    have hZ : 0 < Z := hB.trans hBZ
    have hZ₁ : 1 ≤ Z := hB₁.trans hBZ.le
    have hCZ : 32 * Real.exp (stepError n κ 260) < Z := hBexp.trans hBZ
    have hbudget := log_budget_for_halving hZ₁ hCZ
    have hW : stepThreshold n κ 260 ≤ Z / 2 := by
      linarith only [hBthreshold, hBZ]
    exact normalizedPairBound_improve S hS hK hg hflow hcarrier has hTb hn hκ
      (show (0 : ℝ) < 64 by norm_num) hZ (show (4 : ℝ) ≤ 260 by norm_num)
      (show 4 * (64 : ℝ) ≤ 260 by norm_num) hR hvalid hW hbudget
  change NormalizedPairBound S.family.metric K s T 64 B
  exact monotone_prefactor_bound_of_halving hB
    (fun {Z W} hZW hvalid => normalizedPairBound_mono hZW hvalid) ⟨W₀, hW₀, hstart⟩ hhalf

/-- A dimension-and-scaled-scalar pair Gaussian for the actual supplied kernel
of a compact closed Ricci flow. Its coefficient is the fixed numerical function
of dimension and scalar deficit, independent of both poles, times, volume and
all geometric starting constants. The distance and entropy use the ORIGINAL
source metric and original reference time. -/
theorem closedRicciKernel_pair_le_entropy_scaled_gaussian
    {g : ℝ → SmoothRiemannianMetric I M} {a b s t : ℝ} {K : KernelFunction M}
    (hclosed : RicciFlow.Geometry.IsRicciFlowOn g (Icc a b)) (hab : a < b)
    (hK : IsEvolvingHeatKernel g a b K) (hdim : 2 ≤ Module.finrank ℝ E)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    {κ : ℝ} (hκ : 0 ≤ κ)
    (hR : ∀ y, -κ / (t - s) ≤ metricScalarAt (g s) y) (x y₁ y₂ : M) :
    K x t y₁ s * K x t y₂ s ≤
      coarsePairGaussianCoefficient (Module.finrank ℝ E) κ *
        Real.exp (-2 * pointedNashEntropy g K s t x) *
        (t - s) ^ (-(Module.finrank ℝ E : ℝ)) *
        Real.exp (-(riemannianEDistOf (g s) y₁ y₂).toReal ^ 2 / (64 * (t - s))) := by
  let D := RealTimeInterval.closed a b hab.le
  let S : SolutionOn (I := I) (M := M) D := { base := { metric := g } }
  have hg₀ : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g (Icc a b) :=
    hclosed.locallySmooth a ⟨le_rfl, hab.le⟩ b ⟨hab.le, le_rfl⟩ hab.le
  have hnew : RicciFlow.Geometry.Flow.IsRicciFlowOn g (Icc a b) := ⟨hg₀, hclosed.equation⟩
  have hS : IsSolutionOn S := hnew.isSolutionOn (uniqueDiffOn_Icc hab)
  have hg : MetricFamilyLocallySmoothOn S.family.metric a b := hg₀
  have hreg : Ioo a b ⊆ D.regular := Subset.rfl
  have hcar : Icc a b ⊆ D.carrier := Subset.rfl
  have hu := normalizedPairBound_uniform S hS hclosed hab hK hg hreg hcar
    has htb hdim hκ hR
  exact normalizedPairBound_raw hu t ⟨hst, le_rfl⟩ x y₁ y₂

end RicciFlow.VolumeDichotomy

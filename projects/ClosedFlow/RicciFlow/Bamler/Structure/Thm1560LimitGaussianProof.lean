/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560CutoffMassMoving

/-! # The limit Gaussian heat kernel upper bound (`Lem_limit_HK_bound`(a)), over row children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Lem_limit_HK_bound`(a) (TeX
l.4639–4647) and its proof (l.4650–4660): the Gaussian upper bound on the rows (Bamler I,
`Thm_HK_pointwise_Gaussian`, with the Nash floor of `Prop_NN_variation_bound`) passes to the
limit through the smooth convergence of the kernels on `ℛ` and the strict convergence of the
conjugate kernels (`Thm_ConvImpliesStrict`), with lower semicontinuity of `d_{W₁}`.

## The generic core (model-agnostic, proved)

`limitKernelGaussianUpper`: if row kernel values `kᵢ → k`, row time gaps `τᵢ → τ > 0`, row
transport distances `Lᵢ` with `L ≤ liminf Lᵢ`, row entropies with `liminf Nᵢ ≥ -Y` (in the
form `∀ Y' > Y, ∀ᶠ i, -Y' ≤ Nᵢ`), and the row bounds
`kᵢ ≤ C τᵢ^{-n/2} e^{-Nᵢ} e^{-d²/(w τᵢ)}` for `0 ≤ d ≤ Lᵢ`, then
`k ≤ C e^{Y} τ^{-n/2} e^{-d²/(w τ)}` for `0 ≤ d ≤ L`. Any width `w > 0` (`w = 8 + ε` in the
source); no limit-row type occurs. A Nash floor `-Y ≤ Nᵢ` and Nash convergence `Nᵢ → 𝒩`
(with `Y = -𝒩`) are both instances of the entropy hypothesis.

`exp_neg_sq_div_nine_le`: the real step turning the centred width-`9` row bound of Bamler I
(`kernel_gaussian_bounds` with `ε = 1`, distance from an `H_n`-centre) into the width-`10`
bound in `d_{W₁}(ν, δ_y) ≤ d(centre, y) + √(H_n τ)`.

## The children for `Thm1560LimitGaussianUpperStatement`

* `LimitRowSlabGaussianStatement` (row level): one `C(n)` such that on every limit row, on
  the slab pair, for `b` at time `≥ shiftStart / 2` and `d ≤ d_{W₁}(ν_{a;𝔱b}, δ_b)`,
  `K(a; b) ≤ C τ^{-n/2} e^{-𝒩_a(τ)} e^{-d²/(10 τ)}`.
* `Thm1560RowApproximationStatement` (limit level): row points `aₖ → z` with a Nash floor
  for `τ ≤ 𝔱z - t₁ + 1`, and for each `x` row points `bₖ` with `𝔱bₖ → 𝔱x`,
  `Kₖ(aₖ; bₖ) → K(z; x)` and `d_{W₁}(ν_{z;𝔱x}, δ_x) ≤ liminf d_{W₁}(ν_{aₖ;𝔱bₖ}, δ_{bₖ})`.

* `Thm1560RowApproximationPStarStatement`: the same with one Nash floor `Y'` for all
  `z ∈ ℛ ∩ P*(x₀; A, -Tm)` (`Lem_limit_HK_bound`, `C = C(Y₀, τ₀, A, Tm, ε)`).

`limitGaussianUpper_of_rowData` is the composition at one pair; it gives
`thm1560LimitGaussianUpper_of_children` and the uniform
`thm1560LimitGaussianUpperPStar_of_children` (`Thm1560LimitGaussianUpperPStarStatement` of
`Thm1560CutoffMassMoving.lean`), whence `thm1560LimitGaussianUpper_of_pStarChildren`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## The generic core -/

/-- **Generic core: a row Gaussian bound passes to the limit.** Model-agnostic: only real
row data enter. See the module docstring. -/
theorem limitKernelGaussianUpper {n w C Y τ k : ℝ} {L : ℝ≥0∞}
    {k' τ' N : ℕ → ℝ} {L' : ℕ → ℝ≥0∞}
    (hw : 0 < w) (hτ : 0 < τ) (hC : 0 ≤ C)
    (hk : Tendsto k' atTop (𝓝 k)) (hτ' : Tendsto τ' atTop (𝓝 τ))
    (hL : L ≤ liminf L' atTop)
    (hN : ∀ Y' > Y, ∀ᶠ i in atTop, -Y' ≤ N i)
    (hrow : ∀ᶠ i in atTop, ∀ d : ℝ, 0 ≤ d → ENNReal.ofReal d ≤ L' i →
      k' i ≤ C * τ' i ^ (-n / 2) * Real.exp (-N i) * Real.exp (-(d ^ 2 / (w * τ' i))))
    {d : ℝ} (hd : 0 ≤ d) (hdL : ENNReal.ofReal d ≤ L) :
    k ≤ C * Real.exp Y * τ ^ (-n / 2) * Real.exp (-(d ^ 2 / (w * τ))) := by
  set G : ℝ → ℝ → ℝ → ℝ := fun Y' d' t =>
    C * Real.exp Y' * t ^ (-n / 2) * Real.exp (-(d' ^ 2 / (w * t))) with hG
  -- step 1: for `Y' > Y` and admissible `d'`, the bound at the limit
  have hstep : ∀ Y' > Y, ∀ d' : ℝ, 0 ≤ d' → (d' < d ∨ d' = 0) → k ≤ G Y' d' τ := by
    intro Y' hY' d' hd' hdd
    have hLd : ∀ᶠ i in atTop, ENNReal.ofReal d' ≤ L' i := by
      rcases hdd with hlt | h0
      · have hlt' : ENNReal.ofReal d' < liminf L' atTop :=
          ((ENNReal.ofReal_lt_ofReal_iff (hd'.trans_lt hlt)).2 hlt).trans_le (hdL.trans hL)
        exact (eventually_lt_of_lt_liminf hlt').mono fun i hi => hi.le
      · exact Eventually.of_forall fun i => by simp [h0]
    have hτpos : ∀ᶠ i in atTop, 0 < τ' i := hτ'.eventually (lt_mem_nhds hτ)
    have hev : ∀ᶠ i in atTop, k' i ≤ G Y' d' (τ' i) := by
      filter_upwards [hrow, hLd, hN Y' hY', hτpos] with i hi hLi hNi hτi
      refine (hi d' hd' hLi).trans ?_
      have hexp : Real.exp (-N i) ≤ Real.exp Y' := Real.exp_le_exp.2 (by linarith)
      have h0 : 0 ≤ C * τ' i ^ (-n / 2) := mul_nonneg hC (Real.rpow_nonneg hτi.le _)
      calc C * τ' i ^ (-n / 2) * Real.exp (-N i) * Real.exp (-(d' ^ 2 / (w * τ' i)))
          ≤ C * τ' i ^ (-n / 2) * Real.exp Y' * Real.exp (-(d' ^ 2 / (w * τ' i))) := by
            gcongr
        _ = G Y' d' (τ' i) := by simp only [hG]; ring
    have hlim : Tendsto (fun i => G Y' d' (τ' i)) atTop (𝓝 (G Y' d' τ)) := by
      simp only [hG]
      have hwτ : w * τ ≠ 0 := (mul_pos hw hτ).ne'
      refine ((tendsto_const_nhds.mul (hτ'.rpow_const (Or.inl hτ.ne'))).mul ?_)
      exact (((tendsto_const_nhds.div (tendsto_const_nhds.mul hτ') hwτ).neg).rexp)
    exact le_of_tendsto_of_tendsto hk hlim hev
  -- step 2: remove the slack in `Y'` and `d'`
  have hcont : Continuous fun p : ℝ × ℝ => G p.1 p.2 τ := by
    simp only [hG]
    fun_prop
  rcases hd.eq_or_lt with h0 | hpos
  · subst h0
    have hT : Tendsto (fun Y' => G Y' 0 τ) (𝓝[>] Y) (𝓝 (G Y 0 τ)) :=
      ((hcont.comp (continuous_id.prodMk continuous_const)).tendsto Y).mono_left
        nhdsWithin_le_nhds
    exact ge_of_tendsto hT (eventually_nhdsWithin_of_forall fun Y' hY' =>
      hstep Y' hY' 0 le_rfl (Or.inr rfl))
  · have hT : Tendsto (fun p : ℝ × ℝ => G p.1 p.2 τ) (𝓝[>] Y ×ˢ 𝓝[<] d)
        (𝓝 (G Y d τ)) := by
      refine (hcont.tendsto (Y, d)).mono_left ?_
      rw [nhds_prod_eq]
      exact Filter.prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds
    refine ge_of_tendsto hT ?_
    filter_upwards [prod_mem_prod self_mem_nhdsWithin (Ioo_mem_nhdsLT hpos)] with p hp
    exact hstep p.1 hp.1 p.2 hp.2.1.le (Or.inl hp.2.2)

/-- **Width absorption.** If `D ≤ a + b` with `b² ≤ H τ`, then the centred width-`9`
Gaussian factor is at most `e^{H}` times the width-`10` factor in `D`. -/
theorem exp_neg_sq_div_nine_le {a b D τ H : ℝ} (hτ : 0 < τ) (hD0 : 0 ≤ D)
    (hD : D ≤ a + b) (hbH : b ^ 2 ≤ H * τ) :
    Real.exp (-(a ^ 2 / (9 * τ))) ≤ Real.exp H * Real.exp (-(D ^ 2 / (10 * τ))) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  have hsq : 9 * D ^ 2 ≤ 10 * a ^ 2 + 90 * (H * τ) := by
    have h1 : D ^ 2 ≤ (a + b) ^ 2 := pow_le_pow_left₀ hD0 hD 2
    nlinarith [sq_nonneg (a - 9 * b)]
  have h1 : D ^ 2 / (10 * τ) ≤ a ^ 2 / (9 * τ) + H := by
    rw [div_add' _ _ _ (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

/-! ## The children -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child (row level): the width-`10` Gaussian bound on the rows, in `d_{W₁}` form.**
Source: Bamler I, arXiv:2008.07093v3, `Thm_HK_pointwise_Gaussian` (`eq_Gaussian_HK_bound_1`),
on the translated slab pair of a limit row. There is `C(n)` such that for every limit row `X`,
points `a, b` of its slab flow with `shiftStart / 2 ≤ 𝔱(b) < 𝔱(a)`, `τ = 𝔱(a) - 𝔱(b)`, and
`0 ≤ d ≤ d_{W₁}(ν_{a;𝔱(b)}, δ_b)`:
`K(a; b) ≤ C τ^{-n/2} exp(-𝒩_a(τ)) exp(-d²/(10 τ))`.

*Why true.* `kernel_gaussian_bounds` (proved, `RicciFlow.Bamler.Entropy`) with `ε = 1` gives
the bound with width `9` in the distance `d(c, b)` from an `H_n`-centre `c` of `ν_{a;𝔱(b)}`.
`d_{W₁}(ν, δ_b) ≤ d(c, b) + d_{W₁}(ν, δ_c) ≤ d(c, b) + √(H_n τ)` (variance bound and
Cauchy–Schwarz), and `exp_neg_sq_div_nine_le` turns width `9` into width `10` at the cost
`e^{H_n}`. The coefficient `gaussianKernelBound n (R_min τ) 1` is uniform: the row starts at
`shiftStart = -tolerance⁻¹`, so by the maximum principle `R ≥ -n/(2(𝔱(b) - shiftStart))
≥ -n · tolerance` at time `𝔱(b)` and `τ ≤ -𝔱(b) ≤ tolerance⁻¹ / 2`, whence `R_min τ ≥ -n/2`.
The row is connected (`LimitRow.connectedSpace`), its slab-pair slices are the full manifold,
and `regularPartHeatKernel`, `limitPointedNash` read the smooth kernel and its Nash entropy. -/
def LimitRowSlabGaussianStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∃ C : ℝ, 0 ≤ C ∧
  ∀ (Y : ℝ) (X : LimitRow.{u} E Y) (a b : X.slabPair.flow.SpaceTime)
    (hba : b.time ≤ a.time),
    X.shiftStart / 2 ≤ (b.time : ℝ) → (b.time : ℝ) < (a.time : ℝ) →
    ∀ d : ℝ, 0 ≤ d →
    ENNReal.ofReal d ≤ wassersteinOnePrimal (X.slabPair.flow.kernelProbability _ _ hba a.point)
        (Measure.dirac b.point).toProbabilityMeasure →
    X.slabPair.flow.regularPartHeatKernel a b ≤
      C * ((a.time : ℝ) - (b.time : ℝ)) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-limitPointedNash X.slabPair.flow (Module.finrank ℝ E) a
          ((a.time : ℝ) - (b.time : ℝ))) *
        Real.exp (-(d ^ 2 / (10 * ((a.time : ℝ) - (b.time : ℝ)))))

variable (E) in
/-- **Child (limit level): row approximation of the limit kernel.** Source: proof of
`Lem_limit_HK_bound` (l.4650–4660): smooth convergence on `ℛ` (Bamler II, Theorem 9.31; the
kernel convergence of Theorem 9.12(f)), `Thm_ConvImpliesStrict`, and the Nash floor of
`Prop_NN_variation_bound`. For a limit-row slab limit, `z ∈ ℛ` and `t₁`, there are `Y'` and
row points `aₖ` of `(Z (φ k)).slabPair` with `𝔱(aₖ) → 𝔱(z)` and, eventually,
`𝒩_{aₖ}(τ) ≥ -Y'` for `0 < τ ≤ 𝔱(z) - t₁ + 1`; and for every `x ∈ ℛ` with
`t₁ ≤ 𝔱(x) < 𝔱(z)` there are row points `bₖ` (with `𝔱(bₖ) ≤ 𝔱(aₖ)`) with `𝔱(bₖ) → 𝔱(x)`,
`Kₖ(aₖ; bₖ) → K(z; x)` and `d_{W₁}(ν_{z;𝔱(x)}, δ_x) ≤ liminf d_{W₁}(ν_{aₖ;𝔱(bₖ)}, δ_{bₖ})`.

*Why true.* Take `aₖ → z`, `bₖ → x` along the regular-part convergence (both are in `ℛ`; the
`aₖ` depend on `z` only). The two-point kernels converge locally smoothly on `ℛ`; the
conjugate kernels `ν_{aₖ;𝔱(bₖ)}` converge strictly to `ν_{z;𝔱(x)}` within the correspondence,
and `δ_{bₖ} → δ_x`, so the `d_{W₁}` distances converge (in particular the `liminf` bound).
The Nash floor: `𝒩_{aₖ}` is nonincreasing in `τ`, and at `τ = 𝔱(z) - t₁ + 1` it is bounded
below by the pole bound `𝒩_{p}(1) ≥ -Y` and `Prop_NN_variation_bound`, since
`d_{W₁}` between the pole kernel and `ν_{aₖ}` stays bounded (`H_n`-concentration; cf.
`NoncollapsedRFLimit.eventually_interior_nashFloor`); the junk value `0` for `τ` outside the
slab is above `-Y'` once `Y' ≥ 0`. -/
def Thm1560RowApproximationStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (z : R.flow.regularPart) (t₁ : ℝ), ∃ (Y' : ℝ)
        (a : ∀ k, (Z (φ k)).slabPair.flow.SpaceTime),
        Tendsto (fun k => ((a k).time : ℝ)) atTop (𝓝 ((z : R.flow.SpaceTime).time : ℝ)) ∧
        (∀ᶠ k in atTop, ∀ τ ∈ Ioc (0 : ℝ) (((z : R.flow.SpaceTime).time : ℝ) - t₁ + 1),
          -Y' ≤ limitPointedNash (Z (φ k)).slabPair.flow (Module.finrank ℝ E) (a k) τ) ∧
        ∀ (x : R.flow.regularPart)
          (hxz : (x : R.flow.SpaceTime).time ≤ (z : R.flow.SpaceTime).time),
          t₁ ≤ ((x : R.flow.SpaceTime).time : ℝ) →
          ((x : R.flow.SpaceTime).time : ℝ) < ((z : R.flow.SpaceTime).time : ℝ) →
          ∃ (b : ∀ k, (Z (φ k)).slabPair.flow.SpaceTime) (hab : ∀ k, (b k).time ≤ (a k).time),
            Tendsto (fun k => ((b k).time : ℝ)) atTop
              (𝓝 ((x : R.flow.SpaceTime).time : ℝ)) ∧
            Tendsto (fun k => (Z (φ k)).slabPair.flow.regularPartHeatKernel (a k) (b k)) atTop
              (𝓝 (R.flow.regularPartHeatKernel z x)) ∧
            wassersteinOnePrimal
                (R.flow.kernelProbability _ _ hxz (z : R.flow.SpaceTime).point)
                (Measure.dirac (x : R.flow.SpaceTime).point).toProbabilityMeasure ≤
              liminf (fun k => wassersteinOnePrimal
                ((Z (φ k)).slabPair.flow.kernelProbability _ _ (hab k) (a k).point)
                (Measure.dirac (b k).point).toProbabilityMeasure) atTop

/-! ## The composition -/

/-- The row start `shiftStart / 2` is eventually below any sequence of times converging to a
finite limit, since the tolerances tend to `0`. -/
theorem eventually_shiftStart_half_le [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {s : ℕ → ℝ} {s₀ : ℝ} (hs : Tendsto s atTop (𝓝 s₀)) :
    ∀ᶠ k in atTop, (Z (φ k)).shiftStart / 2 ≤ s k := by
  have htol : Tendsto (fun k => (Z (φ k)).tolerance) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim.comp hφ.tendsto_atTop,
      Eventually.of_forall fun k => (Z (φ k)).tolerance_mem.1⟩
  have hinv := (tendsto_inv_nhdsGT_zero.comp htol).eventually_ge_atTop (2 * (1 - s₀))
  filter_upwards [hinv, hs.eventually (lt_mem_nhds (show s₀ - 1 < s₀ by linarith))]
    with k hk hsk
  simp only [Function.comp_apply] at hk
  simp only [LimitRow.shiftStart, splittingStart, one_pow, mul_one, zero_sub]
  linarith

/-- **The composition at one pair `(z, x)`, from row data.** Row points `aₖ → z`, `bₖ → x` (in
time), with kernel convergence, the `liminf` transport bound and a Nash floor `-Y'` for
`τ ≤ B` with `𝔱z - 𝔱x < B`, give the limit bound with `C₁ = C₀ e^{Y'}` through
`limitKernelGaussianUpper` (width `10`) and the row child. -/
theorem limitGaussianUpper_of_rowData [NeZero (Module.finrank ℝ E)]
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hrowb : ∀ (Y : ℝ) (X : LimitRow.{u} E Y) (a b : X.slabPair.flow.SpaceTime)
      (hba : b.time ≤ a.time),
      X.shiftStart / 2 ≤ (b.time : ℝ) → (b.time : ℝ) < (a.time : ℝ) →
      ∀ d : ℝ, 0 ≤ d →
      ENNReal.ofReal d ≤ wassersteinOnePrimal (X.slabPair.flow.kernelProbability _ _ hba a.point)
          (Measure.dirac b.point).toProbabilityMeasure →
      X.slabPair.flow.regularPartHeatKernel a b ≤
        C₀ * ((a.time : ℝ) - (b.time : ℝ)) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-limitPointedNash X.slabPair.flow (Module.finrank ℝ E) a
            ((a.time : ℝ) - (b.time : ℝ))) *
          Real.exp (-(d ^ 2 / (10 * ((a.time : ℝ) - (b.time : ℝ))))))
    {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {Y' B tz tx k₀ : ℝ} {W : ℝ≥0∞}
    (a b : ∀ k, (Z (φ k)).slabPair.flow.SpaceTime) (hab : ∀ k, (b k).time ≤ (a k).time)
    (ha : Tendsto (fun k => ((a k).time : ℝ)) atTop (𝓝 tz))
    (hb : Tendsto (fun k => ((b k).time : ℝ)) atTop (𝓝 tx))
    (hK : Tendsto (fun k => (Z (φ k)).slabPair.flow.regularPartHeatKernel (a k) (b k)) atTop
      (𝓝 k₀))
    (hW : W ≤ liminf (fun k => wassersteinOnePrimal
      ((Z (φ k)).slabPair.flow.kernelProbability _ _ (hab k) (a k).point)
      (Measure.dirac (b k).point).toProbabilityMeasure) atTop)
    (hNash : ∀ᶠ k in atTop, ∀ τ ∈ Ioc (0 : ℝ) B,
      -Y' ≤ limitPointedNash (Z (φ k)).slabPair.flow (Module.finrank ℝ E) (a k) τ)
    (hτ : 0 < tz - tx) (hB : tz - tx < B) {d : ℝ} (hd : 0 ≤ d) (hdL : ENNReal.ofReal d ≤ W) :
    k₀ ≤ C₀ * Real.exp Y' * (tz - tx) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      Real.exp (-(d ^ 2 / (10 * (tz - tx)))) := by
  have hτ' := ha.sub hb
  have hlt : ∀ᶠ k in atTop, ((b k).time : ℝ) < ((a k).time : ℝ) :=
    (hτ'.eventually (lt_mem_nhds hτ)).mono fun k hk => sub_pos.1 hk
  have hle : ∀ᶠ k in atTop, ((a k).time : ℝ) - ((b k).time : ℝ) ≤ B :=
    (hτ'.eventually (gt_mem_nhds hB)).mono fun k hk => hk.le
  refine limitKernelGaussianUpper (w := 10)
    (N := fun k => limitPointedNash (Z (φ k)).slabPair.flow (Module.finrank ℝ E) (a k)
      (((a k).time : ℝ) - ((b k).time : ℝ)))
    (by norm_num) hτ hC₀ hK hτ' hW ?_ ?_ hd hdL
  · intro Y'' hY''
    filter_upwards [hNash, hlt, hle] with k hk hltk hlek
    have := hk _ ⟨sub_pos.2 hltk, hlek⟩
    linarith
  · filter_upwards [eventually_shiftStart_half_le hlim hφ hb, hlt] with k h1 h2 d hd' hdk
    exact hrowb Y (Z (φ k)) (a k) (b k) (hab k) h1 h2 d hd' hdk

/-- **`Thm1560LimitGaussianUpperStatement` over the two children**, with `C₁ = C e^{Y'}`. -/
theorem thm1560LimitGaussianUpper_of_children (hrow : LimitRowSlabGaussianStatement.{u} E)
    (happrox : Thm1560RowApproximationStatement.{u} E) :
    Thm1560LimitGaussianUpperStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ z t₁
  obtain ⟨C₀, hC₀, hrowb⟩ := hrow
  obtain ⟨Y', a, ha, hNash, hx⟩ := happrox Y Z hlim φ R C hZ z t₁
  refine ⟨C₀ * Real.exp Y', fun x hxz hx1 hx2 d hd hdL => ?_⟩
  obtain ⟨b, hab, hb, hK, hW⟩ := hx x hxz hx1 hx2
  exact limitGaussianUpper_of_rowData hC₀ hrowb hlim hZ.1 a b hab ha hb hK hW hNash
    (sub_pos.2 hx2) (by linarith) hd hdL

variable (E) in
/-- **Child (limit level, uniform on `P*`): row approximation with a uniform Nash floor.**
As `Thm1560RowApproximationStatement`, but for `x₀` at time `0` and `A, Tm ≥ 0` one `Y'`
serves every `z ∈ ℛ ∩ P*(x₀; A, -Tm)`, with the floor for `0 < τ ≤ Tm + 1`, and `x` ranges
over `-Tm ≤ 𝔱(x) < 𝔱(z)`.

*Why true.* The row points and the convergences are those of `Thm1560RowApproximationStatement`.
Uniformity of the floor: `z ∈ P*(x₀; A, -Tm)` bounds `d_{W₁}(ν_{x₀;-Tm}, ν_{z;-Tm}) ≤ A`, and for
the approximating `aₖ` the row distances to the pole kernel at time `-Tm - 1` are eventually
`≤ A + 1` (strict convergence, monotonicity of `d_{W₁}` under the kernels); then
`Prop_NN_variation_bound` from the pole bound `𝒩_p(1) ≥ -Y` gives `𝒩_{aₖ}(Tm + 1) ≥ -Y'` with
`Y' = Y'(n, Y, A, Tm)`, and `𝒩_{aₖ}` is nonincreasing in `τ` (`Lem_limit_HK_bound`, l.4641:
`C = C(Y₀, τ₀, A, Tm, ε)`). -/
def Thm1560RowApproximationPStarStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (x₀ : R.flow.SpaceTime), (x₀.time : ℝ) = 0 → ∀ (A Tm : ℝ≥0)
        (hbase : (x₀.time : ℝ) - (Tm : ℝ) ∈ R.times), ∃ Y' : ℝ,
        ∀ z : R.flow.regularPart,
          (z : R.flow.SpaceTime) ∈ R.flow.parabolicNeighborhood x₀ A Tm 0 hbase →
        ∃ a : ∀ k, (Z (φ k)).slabPair.flow.SpaceTime,
        Tendsto (fun k => ((a k).time : ℝ)) atTop (𝓝 ((z : R.flow.SpaceTime).time : ℝ)) ∧
        (∀ᶠ k in atTop, ∀ τ ∈ Ioc (0 : ℝ) ((Tm : ℝ) + 1),
          -Y' ≤ limitPointedNash (Z (φ k)).slabPair.flow (Module.finrank ℝ E) (a k) τ) ∧
        ∀ (x : R.flow.regularPart)
          (hxz : (x : R.flow.SpaceTime).time ≤ (z : R.flow.SpaceTime).time),
          (x₀.time : ℝ) - (Tm : ℝ) ≤ ((x : R.flow.SpaceTime).time : ℝ) →
          ((x : R.flow.SpaceTime).time : ℝ) < ((z : R.flow.SpaceTime).time : ℝ) →
          ∃ (b : ∀ k, (Z (φ k)).slabPair.flow.SpaceTime) (hab : ∀ k, (b k).time ≤ (a k).time),
            Tendsto (fun k => ((b k).time : ℝ)) atTop
              (𝓝 ((x : R.flow.SpaceTime).time : ℝ)) ∧
            Tendsto (fun k => (Z (φ k)).slabPair.flow.regularPartHeatKernel (a k) (b k)) atTop
              (𝓝 (R.flow.regularPartHeatKernel z x)) ∧
            wassersteinOnePrimal
                (R.flow.kernelProbability _ _ hxz (z : R.flow.SpaceTime).point)
                (Measure.dirac (x : R.flow.SpaceTime).point).toProbabilityMeasure ≤
              liminf (fun k => wassersteinOnePrimal
                ((Z (φ k)).slabPair.flow.kernelProbability _ _ (hab k) (a k).point)
                (Measure.dirac (b k).point).toProbabilityMeasure) atTop

/-- **`Thm1560LimitGaussianUpperPStarStatement` (uniform on `P*`) over the row child and the
`P*` approximation child**, with `C₁ = C e^{Y'}`. -/
theorem thm1560LimitGaussianUpperPStar_of_children (hrow : LimitRowSlabGaussianStatement.{u} E)
    (happrox : Thm1560RowApproximationPStarStatement.{u} E) :
    Thm1560LimitGaussianUpperPStarStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ x₀ hx₀ A Tm hbase
  obtain ⟨C₀, hC₀, hrowb⟩ := hrow
  obtain ⟨Y', hz⟩ := happrox Y Z hlim φ R C hZ x₀ hx₀ A Tm hbase
  refine ⟨C₀ * Real.exp Y', fun z hzP x hxz hx1 hx2 d hd hdL => ?_⟩
  obtain ⟨a, ha, hNash, hx⟩ := hz z hzP
  obtain ⟨b, hab, hb, hK, hW⟩ := hx x hxz hx1 hx2
  have hzt0 : ((z : R.flow.SpaceTime).time : ℝ) ≤ 0 :=
    (Set.ext_iff.1 hZ.2.1 _).1 ((z : R.flow.SpaceTime).time).2
  exact limitGaussianUpper_of_rowData hC₀ hrowb hlim hZ.1 a b hab ha hb hK hW hNash
    (sub_pos.2 hx2) (by linarith) hd hdL

/-- **`Thm1560LimitGaussianUpperStatement` via the uniform statement** (through
`thm1560LimitGaussianUpper_of_pStar`). -/
theorem thm1560LimitGaussianUpper_of_pStarChildren (hrow : LimitRowSlabGaussianStatement.{u} E)
    (happrox : Thm1560RowApproximationPStarStatement.{u} E) :
    Thm1560LimitGaussianUpperStatement.{u} E :=
  thm1560LimitGaussianUpper_of_pStar (thm1560LimitGaussianUpperPStar_of_children hrow happrox)

end RicciFlow.Bamler.Structure

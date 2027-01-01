/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenChargedStop
import RicciFlow.Bamler.Structure.BadCenterChargeAnnulus
import RicciFlow.Bamler.Structure.BadCenterChargeDepth
import RicciFlow.Bamler.Structure.BadCenterChargeWeightSum
import RicciFlow.Bamler.Structure.SplittingGramRelativeGrowth
import RicciFlow.Analysis.Matrix.EuclideanMatrixEntry

/-! # The charged radius at the stop for `k` coordinates, over three children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Prop_Slicing`:
`Cl_splitting_x_pp` and the charge estimate (lines 6903–6940).

This file proves the frozen child `SplitChargedRadiusAtStopStatementGen E n` of
`Prop173FloorSelectionGenChargedStop` (`splitChargedRadiusAtStopGen_of_children`) over three
named children, porting the dimension-four proof `chargedRadiusAtStopStatement`
(`BadCenterChargeRadius`) from `Fin 2` to `k = n - 2` coordinates:

* `SplitChargedRadiusCostChargeStatementGen` (regularization): the stopping cost on a window
  is at most the pole-kernel integral of the charge density plus `(k + 1) β` (dimension four:
  `stopping_cost_le_slicing_charge_add_two_mul`);
* `SplitChargedRadiusDominationStatementGen` (annulus domination): `ρⁿ` times that integral
  is at most `C` times the dyadic Gaussian-weighted charges of the balls `P(q, t; 2ʲ L₀ ρ)`
  plus the `N`-th weight times the total charge (dimension four:
  `uniform_annulus_charge_domination`);
* `SplitChargedRadiusBoxStatementGen` (projected box): a strong normalizer `B` at radius `5R`
  bounds the projected fivefold ball by `Cb (5R)ⁿ / det B` (dimension four:
  `volume_projected_pstar_ball_le_of_branch`).

The determinant growth along the branch is proved here for every `k` from
`positiveLowerSplittingGramNormalizer_relative_growth_of_strong_branch`, and the algebra
(saturation `σ (1 - η)^k / (4 det Aρ) ≤ cost`, `det Aρ ρ^{kη} ≤ 10^k`, the dyadic share)
is the dimension-four algebra with `ρ⁴` replaced by `ρⁿ` and `ρ^{2η}` by `ρ^{kη}`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open scoped Manifold ContDiff ENNReal NNReal Topology Matrix
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## The three children -/

/-- **Child (regularization).** On an original row with `δ ≤ 1/512`, at every pole `(q, t)`,
`t ∈ [-2, -1]`, radius `ρ ∈ (0, 1/10]`, `σ ∈ (0, 1)` and `β > 0`, the stopping cost on
`[t - ρ², t - σρ²]` is at most the pole-kernel integral of the charge density
`splitStoppingChargeDensityGen` plus `(k + 1) β`.

Why true: as `stopping_cost_le_slicing_charge_add_two_mul` in dimension four. The window lies
inside the open band `(-4, -1/2)`, where the charge density is continuous. The scalar term
increases since `|ω_k| ≤ u_{k,β}`; the Hessian term `4 W_l ≤ 8 W_l` since `W_l ≥ 0`; and by
the window identity (`splitPrefixRegularized_window_gen`, the two time derivatives agree in
the interior) `-∫∫ □ u_{l,β} = ∫ u_{l,β} dν_s - ∫ u_{l,β} dν_d`, which differs from the drop
of `∫ |ω_l|` by at most `β` since `|ω_l| ≤ u_{l,β} ≤ |ω_l| + β` and `ν` is a probability.

Size: 250–400 lines. -/
def SplitChargedRadiusCostChargeStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ (A : ℝ) (X : ClosedUnitRicciSource.{u} E) (δ : ℝ) {k : ℕ}
    (y : Fin k → ℝ → X.data.M → ℝ),
    SplitStoppingRowGen A X δ y → δ ≤ 1 / 512 →
    ∀ t ∈ Icc (-2 : ℝ) (-1), ∀ q : X.data.M, ∀ ρ ∈ Ioc (0 : ℝ) (1 / 10),
    ∀ σ ∈ Ioo (0 : ℝ) 1, ∀ β : ℝ, 0 < β →
    splitStoppingCostGen X y t q (t - ρ ^ 2) (t - σ * ρ ^ 2) ≤
      (∫ s in (t - ρ ^ 2)..(t - σ * ρ ^ 2), ∫ x, splitStoppingChargeDensityGen X y β s x
        ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t q s) + ((k : ℝ) + 1) * β

/-- **Child (annulus domination).** For an entropy budget `A` and a potential cutoff `G` there
is a weight threshold `α₀ > 0`; for `σ ∈ (0, 1/2]` and `α ∈ (0, α₀]` there are `C > 0`, a
Gaussian rate `κ > 0`, a base ratio `L₀ ≥ 1` and a row threshold `δ₀ > 0` such that on every
original row with `δ ≤ δ₀`, at every pole `(q, t)`, `t ∈ [-2, -1]`, of potential `≤ G`, every
radius `ρ ∈ (0, 1/10]`, depth `N` with `t - (2^N L₀ ρ)²` in the kernel range and `β > 0` with
finite charge,
`ρⁿ ∫∫_{[t-ρ², t-σρ²]} Q_β dν_{q,t} ≤ C (Σ_{j<N} w_j charge(P(q, t; 2ʲ L₀ ρ)) + w_N charge)`
with the dyadic Gaussian weights `w_j = dyadicGaussianWeight κ L₀ j`.

Why true: the dimension-four proof `uniform_annulus_charge_domination` with `n` in place of
`4`. On the window the time cutoff is `1`; the pole kernel satisfies the Gaussian bound
`ρⁿ K(q, t; x, s) ≤ C e^{-d²/(Cρ²)} K(p, 0; x, s)^λ` at potential `≤ G` (the kernel power and
Gaussian localization bounds, `StoppingWindowKernelPower`, `StoppingWindowGaussian*`), which is
dominated by `C e^{α f}` times the density of `ν_{0,p}` for `α` small (fixing `α₀`); points of
the window outside `P(q, t; 2ʲ L₀ ρ)` have `d ≳ 2ʲ L₀ ρ`, giving the annulus weights, and the
points outside the last ball are charged with the full mass.

Size: 800–1200 lines (dimension four: `BadCenterChargeDomination`, `StoppingWindow*` and the
uniform sections of `BadCenterChargeRadius`, ~1.2k lines over `finrank = 4`). -/
def SplitChargedRadiusDominationStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (A G : ℝ), ∃ α₀ : ℝ, 0 < α₀ ∧
  ∀ σ ∈ Ioc (0 : ℝ) (1 / 2), ∀ α ∈ Ioc (0 : ℝ) α₀,
  ∃ C κ L₀ δ₀ : ℝ, 0 < C ∧ 0 < κ ∧ 1 ≤ L₀ ∧ 0 < δ₀ ∧
  ∀ (X : ClosedUnitRicciSource.{u} E) (δ : ℝ) (y : Fin (n - 2) → ℝ → X.data.M → ℝ),
    SplitStoppingRowGen A X δ y → δ ≤ δ₀ →
    ∀ t ∈ Icc (-2 : ℝ) (-1), ∀ q : X.data.M,
    kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint q ≤ G →
    ∀ ρ ∈ Ioc (0 : ℝ) (1 / 10), ∀ N : ℕ, X.kernelStart ≤ t - (2 ^ N * L₀ * ρ) ^ 2 →
    ∀ β : ℝ, 0 < β → X.splitStoppingChargeMeasureGen y α β univ ≠ ⊤ →
    ρ ^ n * (∫ s in (t - ρ ^ 2)..(t - σ * ρ ^ 2), ∫ x, splitStoppingChargeDensityGen X y β s x
        ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t q s) ≤
      C * (∑ j ∈ Finset.range N, dyadicGaussianWeight κ L₀ j *
          (X.splitStoppingChargeMeasureGen y α β
            (kernelParabolicBall X.isKernel (q, t) (2 ^ j * L₀ * ρ).toNNReal)).toReal +
        dyadicGaussianWeight κ L₀ N * (X.splitStoppingChargeMeasureGen y α β univ).toReal)

/-- **Child (projected box).** For an entropy budget `A` and a potential cutoff `G` there is a
tolerance `η₂ > 0`; for `η ∈ (0, η₂]` there are `Cb ≥ 0`, a physical radius `D > 0` and a row
threshold `δ₀ > 0` such that on every original row with `δ ≤ δ₀`, at every pole `(q, t)`,
`t ∈ [-2, -1]`, of potential `≤ G`, every `R > 0` with `5R ≤ D` and every positive lower
normalizer `B` of the `η`-band Gram matrix of `z = y - y(q, t)` at radius `5R` with `B z`
strong, the image of `P(q, t; 5R)` under `φ = (t, y)` has measure `≤ Cb (5R)ⁿ / det B`.

Why true: the dimension-four proof `volume_projected_pstar_ball_le_of_branch`
(`OriginalPstarCoordinateBox`, `OriginalPstarProjectedBox`) with `n` in place of `4`. The time
projection of `P(q, t; 5R)` has length `≤ 2 (5R)²`; by heat reproduction on the P-star ball
and the `L²` kernel transfer at potential `≤ G`, the strong map `B z` takes `P(q, t; 5R)` into
a cube of side `C · 5R`, so `z` takes it into `B⁻¹` of that cube, of measure
`(C · 5R)^k / det B`; and `k + 2 = n`.

Size: 400–600 lines (dimension four: `OriginalPstarCoordinateBox`, `OriginalPstarProjectedBox`,
`PstarKernelL2Transfer`, `BadCenterChargeBranchBox`, ~510 lines over `finrank = 4`). -/
def SplitChargedRadiusBoxStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (A G : ℝ), ∃ η₂ : ℝ, 0 < η₂ ∧ ∀ η ∈ Ioc (0 : ℝ) η₂,
  ∃ Cb D δ₀ : ℝ, 0 ≤ Cb ∧ 0 < D ∧ 0 < δ₀ ∧
  ∀ (X : ClosedUnitRicciSource.{u} E) (δ : ℝ) (y : Fin (n - 2) → ℝ → X.data.M → ℝ),
    SplitStoppingRowGen A X δ y → δ ≤ δ₀ →
    ∀ t ∈ Icc (-2 : ℝ) (-1), ∀ q : X.data.M,
    kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint q ≤ G →
    ∀ R : ℝ≥0, 0 < R → 5 * (R : ℝ) ≤ D →
    ∀ B : Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ,
    IsPositiveLowerGramNormalizer (averagedSplittingGram X.data.S.base.metric X.kernel
      t η (5 * (R : ℝ)) q (poleShiftedCoordinates y t q)) B →
    IsStrongSplittingMap X.data.S.base.metric X.kernel t η (5 * (R : ℝ)) q
      (splittingLinearAction B (poleShiftedCoordinates y t q)) →
    volume ((fun z : X.data.M × ℝ => (z.2, fun j => y j z.2 z.1)) ''
        kernelParabolicBall X.isKernel (q, t) (5 * R)) ≤
      ENNReal.ofReal (Cb * (5 * (R : ℝ)) ^ n / B.det)

/-! ## Algebra for `k` coordinates -/

/-- A lower-triangular matrix has determinant at most the `k`-th power of its Euclidean
operator norm. -/
private theorem chargedRadius_det_le_opNorm_pow {k : ℕ} (C : Matrix (Fin k) (Fin k) ℝ)
    (hC : C.IsLowerTriangular) :
    C.det ≤ ‖Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) C‖ ^ k := by
  rw [Matrix.det_of_isLowerTriangular C hC]
  calc ∏ i, C i i ≤ |∏ i, C i i| := le_abs_self _
    _ = ∏ i, |C i i| := Finset.abs_prod _ _
    _ ≤ ∏ _i : Fin k, ‖Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) C‖ :=
        Finset.prod_le_prod₀ (fun i _ => abs_nonneg _)
          (fun i _ => abs_entry_le_toEuclideanCLM_norm C i i)
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- For lower-triangular `A, B` with `B` of positive diagonal,
`det A ≤ ‖A B⁻¹‖^k det B`. -/
private theorem chargedRadius_det_le_opNorm_pow_mul_det {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℝ)
    (hA : A.IsLowerTriangular) (hB : B.IsLowerTriangular) (hBd : ∀ i, 0 < B i i) :
    A.det ≤ ‖Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) (A * B⁻¹)‖ ^ k * B.det := by
  classical
  have hBdet : 0 < B.det := by
    rw [Matrix.det_of_isLowerTriangular B hB]
    exact Finset.prod_pos fun i _ => hBd i
  let : Invertible B := Matrix.invertibleOfIsUnitDet B (isUnit_iff_ne_zero.mpr hBdet.ne')
  have hC : (A * B⁻¹).IsLowerTriangular :=
    hA.mul (Matrix.blockTriangular_inv_of_blockTriangular hB)
  have hCB : A * B⁻¹ * B = A := Matrix.inv_mul_cancel_right_of_invertible B A
  calc A.det = (A * B⁻¹).det * B.det := by rw [← Matrix.det_mul, hCB]
    _ ≤ _ := mul_le_mul_of_nonneg_right (chargedRadius_det_le_opNorm_pow _ hC) hBdet.le

/-- **Saturation for `k` coordinates.** If the diagonal of the lower-triangular `A` exceeds
`1 - η > 0` and `ρ²/4 ≤ (∏_{i<l} Aᵢᵢ) M_l` for every `l`, then
`(σ/ρ²) min_l M_l ≥ σ (1 - η)^k / (4 det A)`. -/
private theorem chargedRadius_cost_ge_of_prefix {k : ℕ} {σ η ρ D : ℝ}
    (A : Matrix (Fin k) (Fin k) ℝ) (M : Fin (k + 1) → ℝ) (hσ : 0 < σ) (hρ : 0 < ρ)
    (hη0 : 0 ≤ η) (hη : η < 1) (hAl : A.IsLowerTriangular) (hdiag : ∀ i, 1 - η < A i i)
    (hpref : ∀ l : Fin (k + 1), ρ ^ 2 / 4 ≤
      (∏ i ∈ Finset.univ.filter (fun i : Fin k => i.val < l.val), A i i) * M l)
    (hstop : (σ / ρ ^ 2) * ⨅ l, M l ≤ D) :
    0 < A.det ∧ σ * (1 - η) ^ k / (4 * A.det) ≤ D := by
  have hη1 : 0 < 1 - η := by linarith only [hη]
  have hpos : ∀ i, 0 < A i i := fun i => hη1.trans (hdiag i)
  have hdet : A.det = ∏ i, A i i := Matrix.det_of_isLowerTriangular A hAl
  have hdp : 0 < A.det := by rw [hdet]; exact Finset.prod_pos fun i _ => hpos i
  refine ⟨hdp, ?_⟩
  have hM : ∀ l, ρ ^ 2 * (1 - η) ^ k / (4 * A.det) ≤ M l := by
    intro l
    have hPQ : (∏ i ∈ Finset.univ.filter (fun i : Fin k => i.val < l.val), A i i) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin k => ¬ i.val < l.val), A i i) = A.det := by
      rw [hdet]
      exact Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin k => i.val < l.val)
        (fun i => A i i)
    have hP : 0 < ∏ i ∈ Finset.univ.filter (fun i : Fin k => i.val < l.val), A i i :=
      Finset.prod_pos fun i _ => hpos i
    have hQ : (1 - η) ^ k ≤
        ∏ i ∈ Finset.univ.filter (fun i : Fin k => ¬ i.val < l.val), A i i := by
      have h1 : (1 - η) ^ (Finset.univ.filter (fun i : Fin k => ¬ i.val < l.val)).card ≤
          ∏ i ∈ Finset.univ.filter (fun i : Fin k => ¬ i.val < l.val), A i i := by
        rw [← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun _ _ => hη1.le) (fun i _ => (hdiag i).le)
      refine le_trans (pow_le_pow_of_le_one hη1.le (by linarith only [hη0]) ?_) h1
      exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, Fintype.card_fin])
    have h := hpref l
    have hMl : 0 < M l := by
      by_contra hneg
      have := mul_nonpos_of_nonneg_of_nonpos hP.le (not_lt.mp hneg)
      nlinarith only [this, h, pow_pos hρ 2]
    rw [div_le_iff₀ (by positivity)]
    set P := ∏ i ∈ Finset.univ.filter (fun i : Fin k => i.val < l.val), A i i
    set Q := ∏ i ∈ Finset.univ.filter (fun i : Fin k => ¬ i.val < l.val), A i i
    calc ρ ^ 2 * (1 - η) ^ k ≤ 4 * (P * M l) * (1 - η) ^ k :=
          mul_le_mul_of_nonneg_right (by linarith only [h]) (pow_nonneg hη1.le _)
      _ ≤ 4 * (P * M l) * Q := mul_le_mul_of_nonneg_left hQ (by positivity)
      _ = M l * (4 * A.det) := by rw [← hPQ]; ring
  have hinf : ρ ^ 2 * (1 - η) ^ k / (4 * A.det) ≤ ⨅ l, M l := le_ciInf hM
  calc σ * (1 - η) ^ k / (4 * A.det) = σ / ρ ^ 2 * (ρ ^ 2 * (1 - η) ^ k / (4 * A.det)) := by
        field_simp
    _ ≤ σ / ρ ^ 2 * ⨅ l, M l := mul_le_mul_of_nonneg_left hinf (by positivity)
    _ ≤ D := hstop

/-- `y^{n + ηk} = yⁿ (y^η)^k`. -/
private theorem chargedRadius_rpow_split {y η : ℝ} (hy : 0 < y) (n k : ℕ) :
    y ^ ((n : ℝ) + η * k) = y ^ n * (y ^ η) ^ k := by
  rw [Real.rpow_add hy, Real.rpow_natCast, Real.rpow_mul_natCast hy.le]

/-- The final comparison of the projected box with the charge. -/
private theorem chargedRadius_box_le {Cb c dA dB V m F G Q Z : ℝ} (hCb : 0 ≤ Cb) (hc : 0 < c)
    (hdA : 0 < dA) (hdB : 0 < dB) (hF : 0 ≤ F) (hZ : 0 ≤ Z) (hV : V ≤ Cb * F / dB)
    (hgrow : dA ≤ Q * dB) (hFG : F * Q = Z * G) (hm : c * G / dA ≤ m) :
    V ≤ Cb * Z / c * m := by
  have h1 : Cb * F / dB ≤ Cb * F * Q / dA := by
    rw [div_le_div_iff₀ hdB hdA]
    calc Cb * F * dA ≤ Cb * F * (Q * dB) := mul_le_mul_of_nonneg_left hgrow (mul_nonneg hCb hF)
      _ = Cb * F * Q * dB := by ring
  have h2 : Cb * F * Q / dA = Cb * Z / c * (c * G / dA) := by
    rw [mul_assoc Cb F Q, hFG]
    field_simp
  have h3 : Cb * Z / c * (c * G / dA) ≤ Cb * Z / c * m :=
    mul_le_mul_of_nonneg_left hm (div_nonneg (mul_nonneg hCb hZ) hc.le)
  linarith only [hV, h1, h2, h3]

/-! ## The assembly -/

/-- **The charged radius at the stop over the three children** (dimension four:
`chargedRadiusAtStopStatement`). The prefix bounds saturate the cost at
`σ (1 - η)^k / (4 det Aρ)`, and `det Aρ ρ^{kη} ≤ 10^k` with `kη ≤ 2` lets `β ≤ βc ρ²` absorb
the regularization error `(k + 1) β`. The annulus domination with the Gaussian tail below the
physical radius `Dp` (absorbed by `mstar`) leaves one dyadic ball `P(R)`,
`R = 2ʲ L₀ ρ`, of charge `≥ c Rⁿ (R/ρ)^{kη} / det Aρ`; the branch normalizer `B` at `5R`
bounds the box by `Cb (5R)ⁿ / det B`, and the relative growth of the normalizers gives
`det Aρ ≤ (2^η (5R/ρ)^η)^k det B`. -/
theorem splitChargedRadiusAtStopGen_of_children {n : ℕ}
    (hcost : SplitChargedRadiusCostChargeStatementGen.{u} E)
    (hdom : SplitChargedRadiusDominationStatementGen.{u} E n)
    (hbox : SplitChargedRadiusBoxStatementGen.{u} E n) :
    SplitChargedRadiusAtStopStatementGen.{u} E n := by
  intro hdim hn A G
  obtain ⟨α₀, hα₀, hdomA⟩ := hdom hdim hn A G
  obtain ⟨η₂, hη₂, hboxA⟩ := hbox hdim hn A G
  obtain ⟨η₀, hη₀, hη₀10, hgrowth⟩ :=
    positiveLowerSplittingGramNormalizer_relative_growth_of_strong_branch.{uE, uE, u} (n - 2)
  have hk1 : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) + 1 := by positivity
  refine ⟨α₀, hα₀, min (min η₀ η₂) (min (1 / 2) (2 / (((n - 2 : ℕ) : ℝ) + 1))),
    lt_min (lt_min hη₀ hη₂) (lt_min (by norm_num) (by positivity)), ?_⟩
  intro η hη σ hσ α hα
  have hηη₀ : η ≤ η₀ := hη.2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hηη₂ : η ≤ η₂ := hη.2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hηhalf : η ≤ 1 / 2 := hη.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηk' : η ≤ 2 / (((n - 2 : ℕ) : ℝ) + 1) :=
    hη.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hηk : η * ((n - 2 : ℕ) : ℝ) ≤ 2 := by
    rw [le_div_iff₀ hk1] at hηk'
    nlinarith only [hηk', hη.1]
  have hη1 : 0 < 1 - η := by linarith only [hηhalf]
  have hσ0 : 0 < σ := hσ.1
  obtain ⟨C, κ, L₀, δ₁, hC, hκ, hL₀, hδ₁, hdomσ⟩ := hdomA σ hσ α hα
  obtain ⟨Cb, Dbox, δ₂, hCb, hDbox, hδ₂, hboxη⟩ := hboxA η ⟨hη.1, hηη₂⟩
  obtain ⟨S, hS, hSsum⟩ := exists_dyadicGaussianWeight_sum_bound
    (p := (n : ℝ) + η * ((n - 2 : ℕ) : ℝ)) hκ hL₀
  obtain ⟨Dp, hDpdef⟩ : ∃ D : ℝ, D = min Dbox 1 := ⟨_, rfl⟩
  have hDp : 0 < Dp := by rw [hDpdef]; exact lt_min hDbox one_pos
  have hDpbox : Dp ≤ Dbox := by rw [hDpdef]; exact min_le_left _ _
  have hDp1 : Dp ≤ 1 := by rw [hDpdef]; exact min_le_right _ _
  obtain ⟨Λ, hΛ, hΛb⟩ := exists_exp_neg_div_sq_le_rpow (κ := κ * Dp ^ 2 / 100)
    (by positivity) ((n : ℝ) + η * ((n - 2 : ℕ) : ℝ))
  have hE0 : 0 < Real.exp (κ * L₀ ^ 2) := Real.exp_pos _
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = σ * (1 - η) ^ (n - 2) / (16 * C * S) := ⟨_, rfl⟩
  have hc : 0 < c := by rw [hcdef]; positivity
  obtain ⟨mstar, hmdef⟩ : ∃ m : ℝ, m = σ * (1 - η) ^ (n - 2) /
      (16 * 10 ^ (n - 2) * C * Real.exp (κ * L₀ ^ 2) * Λ) := ⟨_, rfl⟩
  have hmstar : 0 < mstar := by rw [hmdef]; positivity
  obtain ⟨βc, hβcdef⟩ : ∃ b : ℝ,
      b = σ * (1 - η) ^ (n - 2) / (8 * (((n - 2 : ℕ) : ℝ) + 1) * 10 ^ (n - 2)) := ⟨_, rfl⟩
  have hβc : 0 < βc := by rw [hβcdef]; positivity
  obtain ⟨Z, hZdef⟩ : ∃ z : ℝ, z = 5 ^ n * ((2 : ℝ) ^ η * (5 : ℝ) ^ η) ^ (n - 2) := ⟨_, rfl⟩
  have hZ : 0 ≤ Z := by rw [hZdef]; positivity
  have hLD : 0 < 2 + (L₀ + Dp) ^ 2 := by positivity
  obtain ⟨δ₀, hδ₀def⟩ : ∃ d : ℝ, d = min (min δ₁ δ₂)
      (min (η / 32) (min (1 / 512) (1 / (2 + (L₀ + Dp) ^ 2)))) := ⟨_, rfl⟩
  have hδ₀ : 0 < δ₀ := by
    rw [hδ₀def]
    exact lt_min (lt_min hδ₁ hδ₂) (lt_min (by linarith only [hη.1])
      (lt_min (by norm_num) (by positivity)))
  refine ⟨(Cb * Z / c).toNNReal, (Dp / 5).toNNReal, mstar, βc, δ₀,
    Real.toNNReal_pos.mpr (by positivity), hmstar, hβc, hδ₀, ?_⟩
  intro X δ y hrow hδ t ht q hq ρ hρ hstop Aρ hA hAs hdiag hnorm hpref hbranch β hβ hmass
  have hrow' := hrow
  obtain ⟨htime, hδpos, -, ha, hJ, -, hy, -, -⟩ := hrow'
  rw [hδ₀def] at hδ
  simp only [le_min_iff] at hδ
  obtain ⟨⟨hδ1, hδ2⟩, hδη, hδ512, hδL⟩ := hδ
  have hρ0 : 0 < ρ := hρ.1
  have hρ1 : ρ ≤ 1 := hρ.2.trans (by norm_num)
  -- time bookkeeping
  have ha' : X.kernelStart ≤ -δ⁻¹ := by
    simpa only [splittingStart, one_pow, mul_one, zero_sub] using ha
  have hδinv : 2 + (L₀ + Dp) ^ 2 ≤ δ⁻¹ := by
    rw [le_inv_comm₀ hLD hδpos]
    rwa [one_div] at hδL
  have hstartLD : ∀ r : ℝ, 0 ≤ r → r ≤ L₀ + Dp → X.kernelStart ≤ t - r ^ 2 := by
    intro r hr0 hr
    have hsq : r ^ 2 ≤ (L₀ + Dp) ^ 2 := pow_le_pow_left₀ hr0 hr 2
    linarith only [ha', hδinv, hsq, ht.1]
  -- saturation and the determinant
  obtain ⟨hdA, hsat⟩ := chargedRadius_cost_ge_of_prefix Aρ
    (fun l => splitChargedStopDenominatorGen X y t q l ρ) hσ0 hρ0 hη.1.le
    (by linarith only [hηhalf]) hA.1 hdiag hpref hstop
  have ha0 : 0 < ρ ^ η := Real.rpow_pos_of_pos hρ0 η
  have hrneg : Real.rpow ρ (-η) = (ρ ^ η)⁻¹ := Real.rpow_neg hρ0.le η
  have hdetr : Aρ.det * (ρ ^ η) ^ (n - 2) ≤ 10 ^ (n - 2) := by
    have h1 := chargedRadius_det_le_opNorm_pow Aρ hA.1
    have h2 : ‖Matrix.toEuclideanCLM (n := Fin (n - 2)) (𝕜 := ℝ) Aρ‖ ^ (n - 2) ≤
        (10 * (ρ ^ η)⁻¹) ^ (n - 2) :=
      pow_le_pow_left₀ (norm_nonneg _) (by rw [← hrneg]; exact hnorm.le) _
    calc Aρ.det * (ρ ^ η) ^ (n - 2) ≤ (10 * (ρ ^ η)⁻¹) ^ (n - 2) * (ρ ^ η) ^ (n - 2) :=
          mul_le_mul_of_nonneg_right (h1.trans h2) (pow_nonneg ha0.le _)
      _ = 10 ^ (n - 2) := by rw [← mul_pow, mul_assoc, inv_mul_cancel₀ ha0.ne', mul_one]
  have hinvdA : (ρ ^ η) ^ (n - 2) / 10 ^ (n - 2) ≤ 1 / Aρ.det := by
    rw [div_le_div_iff₀ (by positivity) hdA, one_mul, mul_comm]
    exact hdetr
  have hρ2a : ρ ^ 2 ≤ (ρ ^ η) ^ (n - 2) := by
    have h := Real.rpow_le_rpow_of_exponent_ge hρ0 hρ1 hηk
    rwa [Real.rpow_two, Real.rpow_mul_natCast hρ0.le] at h
  -- the regularization error
  have hβ' : (((n - 2 : ℕ) : ℝ) + 1) * β ≤ σ * (1 - η) ^ (n - 2) / (8 * Aρ.det) := by
    calc (((n - 2 : ℕ) : ℝ) + 1) * β ≤ (((n - 2 : ℕ) : ℝ) + 1) * (βc * ρ ^ 2) :=
          mul_le_mul_of_nonneg_left hβ.2 hk1.le
      _ = σ * (1 - η) ^ (n - 2) / 8 * (ρ ^ 2 / 10 ^ (n - 2)) := by
          rw [hβcdef]
          field_simp
      _ ≤ σ * (1 - η) ^ (n - 2) / 8 * ((ρ ^ η) ^ (n - 2) / 10 ^ (n - 2)) := by gcongr
      _ ≤ σ * (1 - η) ^ (n - 2) / 8 * (1 / Aρ.det) := by gcongr
      _ = σ * (1 - η) ^ (n - 2) / (8 * Aρ.det) := by field_simp
  have hcostI := hcost A X δ y hrow hδ512 t ht q ρ hρ σ
    ⟨hσ0, by linarith only [hσ.2]⟩ β hβ.1
  set I := ∫ s in (t - ρ ^ 2)..(t - σ * ρ ^ 2), ∫ x, splitStoppingChargeDensityGen X y β s x
    ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t q s with hIdef
  have hI : σ * (1 - η) ^ (n - 2) / (8 * Aρ.det) ≤ I := by
    have e : σ * (1 - η) ^ (n - 2) / (4 * Aρ.det) =
        2 * (σ * (1 - η) ^ (n - 2) / (8 * Aρ.det)) := by
      field_simp
      ring
    linarith only [hsat, hcostI, hβ', e]
  -- the dyadic depth
  obtain ⟨N, hNsmall, hNw⟩ := exists_dyadic_depth (κ := κ) (L₀ := L₀) hκ.le
    (by linarith only [hL₀]) hρ0 hDp
  have hL₀0 : 0 < L₀ := by linarith only [hL₀]
  have hNrad : 2 ^ N * L₀ * ρ ≤ L₀ + Dp := by
    cases N with
    | zero =>
      simp only [pow_zero, one_mul]
      nlinarith only [hL₀, hρ1, hρ0, hDp]
    | succ m =>
      have h := hNsmall m (Nat.lt_succ_self m)
      have e : 2 ^ (m + 1) * L₀ * ρ = 2 * (2 ^ m * L₀ * ρ) := by ring
      have h0 : 0 ≤ 2 ^ m * L₀ * ρ := by positivity
      linarith only [h, e, hL₀, h0]
  have hstartN := hstartLD _ (by positivity) hNrad
  have hfin : X.splitStoppingChargeMeasureGen y α β univ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hmass
  have hdomN := hdomσ X δ y hrow hδ1 t ht q hq ρ hρ N hstartN β hβ.1 hfin
  -- weights, masses and the share
  let b : ℕ → ℝ := dyadicGaussianWeight κ L₀
  let m : ℕ → ℝ := fun j => (X.splitStoppingChargeMeasureGen y α β
    (kernelParabolicBall X.isKernel (q, t) (2 ^ j * L₀ * ρ).toNNReal)).toReal
  let w : ℕ → ℝ := fun j => (2 ^ j * L₀) ^ ((n : ℝ) + η * ((n - 2 : ℕ) : ℝ)) / S
  let U := (X.splitStoppingChargeMeasureGen y α β univ).toReal
  have hU0 : 0 ≤ U := ENNReal.toReal_nonneg
  have hUm : U ≤ mstar := ENNReal.toReal_le_of_le_ofReal hmstar.le hmass
  have hw : ∑ j ∈ Finset.range N, b j * w j ≤ 1 := by
    have heq : ∑ j ∈ Finset.range N, b j * w j = (∑ j ∈ Finset.range N,
        dyadicGaussianWeight κ L₀ j * (2 ^ j * L₀) ^ ((n : ℝ) + η * ((n - 2 : ℕ) : ℝ))) / S := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [b, w]
      ring
    rw [heq, div_le_one hS]
    exact hSsum N
  have htail : C * (b N * U) ≤ ρ ^ n * (σ * (1 - η) ^ (n - 2) / (8 * Aρ.det)) / 2 := by
    have hbN : b N ≤ Real.exp (κ * L₀ ^ 2) * (Λ * (ρ ^ n * (ρ ^ η) ^ (n - 2))) := by
      refine hNw.trans (mul_le_mul_of_nonneg_left ?_ hE0.le)
      have he : -κ * Dp ^ 2 / (100 * ρ ^ 2) = -(κ * Dp ^ 2 / 100) / ρ ^ 2 := by
        field_simp
      rw [he, ← chargedRadius_rpow_split hρ0 n (n - 2)]
      exact hΛb ρ hρ0 hρ1
    have hb0 : 0 ≤ b N := dyadicGaussianWeight_nonneg κ L₀ N
    have h1 : C * (b N * U) ≤
        C * ((Real.exp (κ * L₀ ^ 2) * (Λ * (ρ ^ n * (ρ ^ η) ^ (n - 2)))) * mstar) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hbN hUm hU0 (by positivity)) hC.le
    have h2 : C * ((Real.exp (κ * L₀ ^ 2) * (Λ * (ρ ^ n * (ρ ^ η) ^ (n - 2)))) * mstar) =
        ρ ^ n * (σ * (1 - η) ^ (n - 2)) / 16 * ((ρ ^ η) ^ (n - 2) / 10 ^ (n - 2)) := by
      rw [hmdef]
      field_simp
    have h3 : ρ ^ n * (σ * (1 - η) ^ (n - 2)) / 16 * ((ρ ^ η) ^ (n - 2) / 10 ^ (n - 2)) ≤
        ρ ^ n * (σ * (1 - η) ^ (n - 2)) / 16 * (1 / Aρ.det) :=
      mul_le_mul_of_nonneg_left hinvdA (by positivity)
    have h4 : ρ ^ n * (σ * (1 - η) ^ (n - 2)) / 16 * (1 / Aρ.det) =
        ρ ^ n * (σ * (1 - η) ^ (n - 2) / (8 * Aρ.det)) / 2 := by
      field_simp
      ring
    linarith only [h1, h2, h3, h4]
  have hint : ρ ^ n * (σ * (1 - η) ^ (n - 2) / (8 * Aρ.det)) ≤
      C * (∑ j ∈ Finset.range N, b j * m j + b N * U) :=
    (mul_le_mul_of_nonneg_left hI (pow_nonneg hρ0.le n)).trans hdomN
  obtain ⟨j, hj, hshare⟩ := exists_index_mass_ge_of_weighted_sum_add_tail b w m
    (fun j _ => dyadicGaussianWeight_nonneg κ L₀ j) hw (by positivity) hC hint htail
  -- the charged radius
  have hjN : j < N := Finset.mem_range.mp hj
  have h5R : 5 * (2 ^ j * L₀ * ρ) ≤ Dp := hNsmall j hjN
  have hRr : 0 < 2 ^ j * L₀ * ρ := by positivity
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ≥0, R = (2 ^ j * L₀ * ρ).toNNReal := ⟨_, rfl⟩
  have hRc : (R : ℝ) = 2 ^ j * L₀ * ρ := by rw [hRdef]; exact Real.coe_toNNReal _ hRr.le
  have hRpos : 0 < (R : ℝ) := by rw [hRc]; exact hRr
  have hρ5R : ρ ≤ 5 * (R : ℝ) := by
    have h2j : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have h1 : ρ ≤ 2 ^ j * L₀ * ρ := by
      nlinarith only [h2j, hL₀, hρ0, mul_le_mul_of_nonneg_right
        (one_le_mul_of_one_le_of_one_le h2j hL₀) hρ0.le]
    rw [hRc]
    linarith only [h1, hRr]
  have h5R1 : 5 * (R : ℝ) ≤ 1 := by rw [hRc]; linarith only [h5R, hDp1]
  have hRatio : (R : ℝ) / ρ = 2 ^ j * L₀ := by rw [hRc]; field_simp
  have hmjR : m j = (X.splitStoppingChargeMeasureGen y α β
      (kernelParabolicBall X.isKernel (q, t) R)).toReal := by
    simp only [m, hRdef]
  have hmassj : c * ((R : ℝ) ^ n * (((R : ℝ) / ρ) ^ η) ^ (n - 2)) / Aρ.det ≤ m j := by
    refine le_trans (le_of_eq ?_) hshare
    have hpos : 0 < 2 ^ j * L₀ := by positivity
    simp only [w]
    rw [chargedRadius_rpow_split hpos n (n - 2), hRatio, hRc, hcdef]
    field_simp
    ring
  have hmj : 0 < m j := lt_of_lt_of_le (by positivity) hmassj
  have hball_ne : X.splitStoppingChargeMeasureGen y α β
      (kernelParabolicBall X.isKernel (q, t) R) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (measure_mono (subset_univ _))
  have hballpos : 0 < X.splitStoppingChargeMeasureGen y α β
      (kernelParabolicBall X.isKernel (q, t) R) := by
    rw [hmjR] at hmj
    exact (ENNReal.toReal_pos_iff.mp hmj).1
  -- the branch normalizer at `5R`, the box and the determinant growth
  obtain ⟨B, hB, hBs, -, -, -⟩ := hbranch (5 * (R : ℝ)) ⟨hρ5R, h5R1⟩
  have hdB : 0 < B.det := by
    rw [Matrix.det_of_isLowerTriangular B hB.1]
    exact Finset.prod_pos fun i _ => hB.2.1 i
  have hboxR := hboxη X δ y hrow hδ2 t ht q hq R (NNReal.coe_pos.mp hRpos)
    (by rw [hRc]; exact h5R.trans hDpbox) B hB hBs
  have hinvη : 32 * η⁻¹ ≤ δ⁻¹ := by
    have h := inv_anti₀ hδpos hδη
    rwa [inv_div, div_eq_mul_inv] at h
  have hu : 10 ≤ η⁻¹ := by
    have h := inv_anti₀ hη.1 (hηη₀.trans hη₀10)
    norm_num at h
    exact h
  have h4 : (η / 4)⁻¹ = 4 * η⁻¹ := by rw [inv_div, div_eq_mul_inv]
  have hstart : X.kernelStart ≤ splittingStart t (η / 4) 1 := by
    simp only [splittingStart, one_pow, mul_one, h4]
    linarith only [ha', hinvη, hu, ht.1]
  have hT : t ≤ X.time := by rw [htime]; linarith only [ht.2]
  have hsmooth : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (poleShiftedCoordinates y t q i))
      (Icc (splittingStart t (η / 4) 1) t ×ˢ univ) := by
    intro i
    have hsub : Icc (splittingStart t (η / 4) 1) t ⊆
        Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) := by
      intro s hs
      simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub, h4, mem_Icc] at hs ⊢
      constructor
      · linarith only [hs.1, hinvη, hu, ht.1]
      · linarith only [hs.2, ht.2, hδ512]
    exact ((hy.smooth i).mono (prod_mono hsub Subset.rfl)).sub
      (contMDiffOn_const (c := y i t q))
  have hK : IsEvolvingHeatKernel X.data.S.base.metric X.kernelStart X.time X.kernel :=
    X.isKernel
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular
    (show Icc X.kernelStart X.time ⊆ X.domain.regular by rw [htime]; exact hJ)
  have hbr : ∀ r ∈ Icc ρ (5 * (R : ℝ)), ∃ Q : Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ,
      IsPositiveLowerGramNormalizer (averagedSplittingGram X.data.S.base.metric X.kernel
        t η r q (poleShiftedCoordinates y t q)) Q ∧
      IsStrongSplittingMap X.data.S.base.metric X.kernel t η r q
        (splittingLinearAction Q (poleShiftedCoordinates y t q)) := by
    intro r hr
    obtain ⟨Q, h1, h2, -⟩ := hbranch r ⟨hr.1, hr.2.trans h5R1⟩
    exact ⟨Q, h1, h2⟩
  have hgr := (hgrowth η hη.1 hηη₀ (η / 4) (by linarith only [hη.1]) le_rfl E E X.data.M 𝓘(ℝ, E)
    X.data.S.base.metric X.kernel X.kernelStart X.time t 1 hK hg hstart hT one_pos q
    (n - 2) le_rfl (poleShiftedCoordinates y t q) hsmooth ρ (5 * (R : ℝ)) hρ0 hρ5R h5R1
    Aρ B hA hB hbr).1
  have hgrow : Aρ.det ≤ ((2 : ℝ) ^ η * (5 * (R : ℝ) / ρ) ^ η) ^ (n - 2) * B.det :=
    (chargedRadius_det_le_opNorm_pow_mul_det Aρ B hA.1 hB.1 hB.2.1).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hgr _) hdB.le)
  have hFG : (5 * (R : ℝ)) ^ n * ((2 : ℝ) ^ η * (5 * (R : ℝ) / ρ) ^ η) ^ (n - 2) =
      Z * ((R : ℝ) ^ n * (((R : ℝ) / ρ) ^ η) ^ (n - 2)) := by
    have h5 : (5 * (R : ℝ) / ρ) ^ η = (5 : ℝ) ^ η * ((R : ℝ) / ρ) ^ η := by
      rw [mul_div_assoc, Real.mul_rpow (by norm_num) (div_nonneg hRpos.le hρ0.le)]
    rw [h5, hZdef]
    ring
  set V := volume ((fun z : X.data.M × ℝ => (z.2, fun j => y j z.2 z.1)) ''
    kernelParabolicBall X.isKernel (q, t) (5 * R)) with hVdef
  have hVfin : V ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hboxR
  have hVr : V.toReal ≤ Cb * (5 * (R : ℝ)) ^ n / B.det :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hboxR
  have hfinal := chargedRadius_box_le hCb hc hdA hdB (by positivity) hZ hVr hgrow hFG hmassj
  refine ⟨R, NNReal.coe_pos.mp hRpos, ?_, ?_, hballpos, ?_⟩
  · rw [hRdef]
    exact Real.toNNReal_le_toNNReal (by linarith only [h5R])
  · push_cast
    exact hstartLD _ (by positivity) (by linarith only [h5R, hRc, hL₀])
  · have hmj' : ENNReal.ofReal (m j) = X.splitStoppingChargeMeasureGen y α β
        (kernelParabolicBall X.isKernel (q, t) R) := by
      rw [hmjR]
      exact ENNReal.ofReal_toReal hball_ne
    calc V = ENNReal.ofReal V.toReal := (ENNReal.ofReal_toReal hVfin).symm
      _ ≤ ENNReal.ofReal (Cb * Z / c * m j) := ENNReal.ofReal_le_ofReal hfinal
      _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity), hmj']
        rfl

end RicciFlow.Bamler.Structure

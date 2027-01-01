/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenJoint

/-! # Weighted `Prop_Slicing_c` at small scales, over two children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Prop_Slicing`, lines
6954–6975 (`C(Y) r'^{1/2 - nε/4}`, line 6973), with `Lem_almost_eucl_slice_loc`.

This file proves the frozen `SplitFiberSmallScaleOscillationWeightedStatementGen E n`
(`Prop173FloorSelectionGenJoint`) from two named children
(`splitFiberSmallScaleOscillationWeightedGen_of_children`):

* `SplitFiberGramFloorStatementGen`: for a strong splitting map `y' = B(y - y(x))`, the
  original Jacobian `J = |ω_k|` satisfies `1/2 ≤ |det B| J ≤ 2` on an open neighbourhood of
  the intrinsic fiber ball `B^Σ(x, .9h)` (`Lem_almost_eucl_slice_loc` and `Gram(y') =
  B Gram(y) Bᵀ`);
* `SplitFiberLocalOscillationStatementGen`: the two-dimensional Morrey estimate on the
  intrinsic fiber ball, against the *localized unweighted* fiber energy
  `splitFiberEnergyOnGen` over any open neighbourhood of `B^Σ(x, .9h)`.

Proved here:

* **Jacobian bounds.** The quantitative passing data give `(3/4)^k ≤ det B` and
  `det B · h^{kη} ≤ 10^k` (`det_bounds_of_quant`); with the Gram child this is
  `c(n) h^{kη} J ≤ min(J², 1)` on the neighbourhood (`weight_floor_of_gram`), i.e.
  `min(J, J⁻¹) ≥ c(n) h^{kη}` wherever `J > 0`, with `c(n) = 1 / (2 · 10^k)`.
* **Weighted-to-unweighted comparison.** If `w J ≤ min(J², 1)` on an open `U`, the localized
  unweighted energy on `U` is at most `w⁻¹` times the weighted fiber energy
  (`splitFiberEnergyOnGen_le_weighted`).
* **The choice of `η`.** `η = min(η₁, η₂, 1/4, 1/(k+1))`, so `kη ≤ 1` and
  `C₂ (L/(c h^{kη}))^{1/4} h^{1/2} ≤ C₂ (L/c)^{1/4} h^{1/4}` for `h ≤ 1`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## Objects -/

/-- The intrinsic ball `B^Σ(x, r)` of the fiber `Σ = y(t, ·)⁻¹(a)`: the fiber points at
intrinsic (path) distance `< r` from `x` inside `Σ`. -/
def splitFiberIntrinsicBallGen {k : ℕ} (X : ClosedUnitRicciSource.{u} E)
    (y : Fin k → ℝ → X.data.M → ℝ) (t : ℝ) (a : Fin k → ℝ) (x : X.data.M) (r : ℝ) :
    Set X.data.M :=
  {z | z ∈ splitFiber y t a ∧
    subsetPathEDist (X.data.S.base.metric t) (splitFiber y t a) x z < ENNReal.ofReal r}

/-- **The localized unweighted fiber energy** on an `M`-subset `U`: the lower density at `a`,
over cubes of side `2ρ`, of `∫_U |∇f|⁴ |ω_k| dν_t`. For open `U` and a regular value `a`, by
the coarea formula it is at least `∫_{Σ ∩ U} |∇f|⁴ dν_t/dg · dH²`. With `U = univ` it is
`splitFiberEnergyGen`. -/
def splitFiberEnergyOnGen {k : ℕ} (X : ClosedUnitRicciSource.{u} E)
    (y : Fin k → ℝ → X.data.M → ℝ) (t : ℝ) (a : Fin k → ℝ) (U : Set X.data.M) : ℝ≥0∞ :=
  Filter.liminf (fun ρ : ℝ => ENNReal.ofReal (((2 * ρ) ^ k)⁻¹) *
    ∫⁻ x in U ∩ {x | ∀ j, |y j t x - a j| < ρ}, ENNReal.ofReal
      (normGradSqFun (X.data.S.base.metric t)
        (kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint) x ^ 2 *
        splitPrefixJacobianGen X y (Fin.last k) t x)
      ∂conjugateKernelMeasure X.data.S.base.metric X.kernel 0 X.data.basepoint t)
    (𝓝[>] 0)

/-! ## The two children -/

/-- **Child: the Gram floor on the fiber ball.** Bamler III, `Lem_almost_eucl_slice_loc`.
For an entropy floor `Y` there is `η₁ > 0` such that for every `η ≤ η₁`, on a normalized
source, at a point `x` of a regular fiber `Σ = y(t, ·)⁻¹(a)`, `t ∈ [-2,-1]`, with
`h ≤ min(1/10, r_Rm(x, t))`, the windows of the unit map, and the pointed Nash entropy at age
`η⁻¹ h²` at least `-Y`: for every matrix `B` such that `y' = B(y - y(x))` is a strong
`(k, η, h)`-splitting map at `(x, t)` with `(η, h)`-staticity, there is an open
`U ⊇ B^Σ(x, .9h)` on which `1/2 ≤ |det B| |ω_k| ≤ 2`.

Why true: `Lem_almost_eucl_slice_loc` (`η ≤ η̄(Y, β)`, `β = 1/(10 k)`, say) gives
`|∇y'_i · ∇y'_j - δ_ij| ≤ β` on `B(x, t, .95h)`, inside the curvature scale `r_Rm ≥ h`, so the
Gram determinant of `y'` lies in `[1/4, 4]` there; since `∇y'_i = Σ_j B_ij ∇y_j`,
`Gram(y') = B Gram(y) Bᵀ`, so `|ω'_k| = |det B| |ω_k| ∈ [1/2, 2]`. The fiber ball
`B^Σ(x, .9h)` lies in the open ambient ball `U = B(x, t, .95h)` (intrinsic distance dominates
the ambient one). No entry bound on `B` is used.

Size: 400–900 lines (the four-dimensional `SliceChartC1ApproximationGramPoint` family is the
model; the Gram identity is `gradientFun_sum_smul` and `Matrix.det_mul`). -/
def SplitFiberGramFloorStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n → ∀ Y : ℝ,
  ∃ η₁ : ℝ, 0 < η₁ ∧ ∀ η ∈ Ioc (0 : ℝ) η₁,
  ∀ (X : ClosedUnitRicciSource.{u} E) (δ : ℝ) (y : Fin (n - 2) → ℝ → X.data.M → ℝ),
    X.time = 0 → δ ∈ Ioc (0 : ℝ) (1 / 4) → X.kernelStart ≤ splittingStart 0 δ 1 →
    Icc X.kernelStart 0 ⊆ X.domain.regular →
    IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y →
    X.almostStatic δ →
    ∀ t ∈ Icc (-2 : ℝ) (-1), ∀ a : Fin (n - 2) → ℝ,
    RegularSplitFiber X y t a →
    ∀ x ∈ splitFiber y t a, ∀ h ∈ Ioc (0 : ℝ) (1 / 10),
    X.kernelStart ≤ splittingStart t η h →
    splittingStart 0 δ 1 ≤ splittingStart t η h →
    t + h ^ 2 ≤ splittingEnd 0 δ 1 →
    h ≤ (curvatureRadius X.data.S x t).toReal →
    -Y ≤ pointedNashEntropy X.data.S.base.metric X.kernel (splittingStart t η h) t x →
    ∀ B : Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ,
    IsStrongSplittingMap X.data.S.base.metric X.kernel t η h x
      (splittingLinearAction B (poleShiftedCoordinates y t x)) →
    IsScaleNormalizedAlmostStatic X.data.S X.kernel t η h x →
    ∃ U : Set X.data.M, IsOpen U ∧ splitFiberIntrinsicBallGen X y t a x (9 * h / 10) ⊆ U ∧
      ∀ z ∈ U, 1 / 2 ≤ |B.det| * splitPrefixJacobianGen X y (Fin.last (n - 2)) t z ∧
        |B.det| * splitPrefixJacobianGen X y (Fin.last (n - 2)) t z ≤ 2

/-- **Child: two-dimensional Morrey on the fiber ball against the local energy.** Bamler III,
proof of `Prop_Slicing`, lines 6954–6975, with `Lem_almost_eucl_slice_loc`. For an entropy
floor `Y` there are `η₂ > 0` and `C ≥ 0` such that for every `η ≤ η₂`, under the hypotheses
of `SplitFiberSmallScaleOscillationStatementGen` (passing data at `η` and scale `h`), for
every open `U ⊇ B^Σ(x, .9h)` whose localized unweighted energy is `≤ L'` (`L' ≥ 0`),
`e^{-f/4}` oscillates by at most `C L'^{1/4} h^{1/2}` on the intrinsic `h/10`-ball of `x`.

Why true: this is the unweighted child's argument, localized. `Lem_almost_eucl_slice_loc`
(`η ≤ η̄(Y)`) makes `B^Σ(x, .9h)` a disk with principal curvatures `≤ 10⁻³ h⁻¹` and
injectivity radius `≥ c(Y) h`. For open `U` and the regular value `a` (compact fiber), the
coarea formula and lower semicontinuity give
`∫_{Σ ∩ U} |∇f|⁴ (4π|t|)^{-n/2} e^{-f} dH² ≤ splitFiberEnergyOnGen ≤ L'`, so
`∫_{B^Σ(x,.9h)} |∇^Σ e^{-f/4}|⁴ dH² ≤ 4⁻⁴ (8π)^{n/2} L'`, and the two-dimensional Morrey
inequality with `p = 4` (`intrinsic_ball_oscillation_le_of_local_chart_energy`) gives the
oscillation `≤ C(Y) L'^{1/4} h^{1/2}`. Taking `U = univ` gives the unweighted child.

Size: 1.2–2.5k lines (the Morrey scout plan: the `k`-scalar fiber atlas from DG
`regularFiberChartedSpace`, `subsetPathEDist` against the induced distance, the
general-`n` fiber chart, and the existing Morrey chain). -/
def SplitFiberLocalOscillationStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n → ∀ Y : ℝ,
  ∃ η₂ C : ℝ, 0 < η₂ ∧ 0 ≤ C ∧ ∀ η ∈ Ioc (0 : ℝ) η₂,
  ∀ (X : ClosedUnitRicciSource.{u} E) (δ : ℝ) (y : Fin (n - 2) → ℝ → X.data.M → ℝ),
    X.time = 0 → δ ∈ Ioc (0 : ℝ) (1 / 4) → X.kernelStart ≤ splittingStart 0 δ 1 →
    Icc X.kernelStart 0 ⊆ X.domain.regular →
    IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y →
    X.almostStatic δ →
    ∀ t ∈ Icc (-2 : ℝ) (-1), ∀ a : Fin (n - 2) → ℝ,
    RegularSplitFiber X y t a →
    ∀ x ∈ splitFiber y t a, ∀ x' ∈ splitFiber y t a, ∀ h ∈ Ioc (0 : ℝ) (1 / 10),
    X.kernelStart ≤ splittingStart t η h →
    splittingStart 0 δ 1 ≤ splittingStart t η h →
    t + h ^ 2 ≤ splittingEnd 0 δ 1 →
    h ≤ (curvatureRadius X.data.S x t).toReal →
    -Y ≤ pointedNashEntropy X.data.S.base.metric X.kernel (splittingStart t η h) t x →
    SplitPassingAtScaleGen X y t x η h →
    ∀ U : Set X.data.M, IsOpen U → splitFiberIntrinsicBallGen X y t a x (9 * h / 10) ⊆ U →
    ∀ L' : ℝ, 0 ≤ L' → splitFiberEnergyOnGen X y t a U ≤ ENNReal.ofReal L' →
    subsetPathEDist (X.data.S.base.metric t) (splitFiber y t a) x x' <
      ENNReal.ofReal (h / 10) →
    |Real.exp (-kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint x / 4) -
      Real.exp (-kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint x' / 4)| ≤
      C * L' ^ (1 / 4 : ℝ) * h ^ (1 / 2 : ℝ)

/-! ## The Jacobian bounds -/

/-- **The determinant bounds of the quantitative passing data.** A lower triangular `B` with
diagonal `≥ 1 - η ≥ 3/4` and entries `|B_ij| ≤ 10 h^{-η}` has `(3/4)^k ≤ det B` and
`det B · h^{kη} ≤ 10^k`. -/
theorem det_bounds_of_quant {k : ℕ} {B : Matrix (Fin k) (Fin k) ℝ} {η h : ℝ}
    (hBl : B.IsLowerTriangular) (hBd : ∀ j, 1 - η ≤ B j j)
    (hBn : ∀ i j, |B i j| ≤ 10 * h ^ (-η)) (hη : η ≤ 1 / 4) (hh : 0 < h) :
    (3 / 4 : ℝ) ^ k ≤ B.det ∧ B.det * h ^ ((k : ℝ) * η) ≤ 10 ^ k := by
  rw [Matrix.det_of_isLowerTriangular B hBl]
  have hd : ∀ j, (3 / 4 : ℝ) ≤ B j j := fun j => by linarith only [hBd j, hη]
  constructor
  · calc (3 / 4 : ℝ) ^ k = ∏ _j : Fin k, (3 / 4 : ℝ) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ j, B j j := Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun j _ => hd j
  · have hup : ∏ j, B j j ≤ ∏ _j : Fin k, 10 * h ^ (-η) :=
      Finset.prod_le_prod₀ (fun j _ => by linarith only [hd j])
        fun j _ => (le_abs_self _).trans (hBn j j)
    have hpow : (∏ _j : Fin k, 10 * h ^ (-η)) * h ^ ((k : ℝ) * η) = 10 ^ k := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, mul_assoc,
        ← Real.rpow_natCast (h ^ (-η)), ← Real.rpow_mul hh.le, ← Real.rpow_add hh]
      have : -η * (k : ℝ) + (k : ℝ) * η = 0 := by ring
      rw [this, Real.rpow_zero, mul_one]
    calc (∏ j, B j j) * h ^ ((k : ℝ) * η)
        ≤ (∏ _j : Fin k, 10 * h ^ (-η)) * h ^ ((k : ℝ) * η) :=
          mul_le_mul_of_nonneg_right hup (Real.rpow_nonneg hh.le _)
      _ = 10 ^ k := hpow

/-- **The capped weight floor.** If `1/2 ≤ D J ≤ 2` with `(3/4)^k ≤ D` and
`D h^{kη} ≤ 10^k`, `0 < h ≤ 1`, `0 ≤ kη`, then `h^{kη} J / (2 · 10^k) ≤ min(J², 1)`. -/
theorem weight_floor_of_gram {k : ℕ} {D J h e : ℝ} (hD : (3 / 4 : ℝ) ^ k ≤ D)
    (hDh : D * h ^ e ≤ 10 ^ k) (h1 : 1 / 2 ≤ D * J) (h2 : D * J ≤ 2) (hh : 0 < h)
    (hh1 : h ≤ 1) (he : 0 ≤ e) :
    1 / (2 * 10 ^ k) * h ^ e * J ≤ min (J ^ 2) 1 := by
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hD
  have hs0 : 0 < h ^ e := Real.rpow_pos_of_pos hh e
  have hs1 : h ^ e ≤ 1 := Real.rpow_le_one hh.le hh1 he
  have hJ0 : 0 < J := by
    by_contra hJ
    have : D * J ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hD0.le (not_lt.mp hJ)
    linarith only [this, h1]
  have hT : (0 : ℝ) < 10 ^ k := by positivity
  have h34 : (3 / 4 : ℝ) ^ k * (4 / 3) ^ k = 1 := by
    rw [← mul_pow]; norm_num
  have h43 : (4 / 3 : ℝ) ^ k ≤ 10 ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
  -- the lower bound `J ≥ h^e / (2 · 10^k)`
  have hJlow : 1 / (2 * 10 ^ k) * h ^ e ≤ J := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    have : h ^ e * D ≤ 10 ^ k := by linarith only [hDh]
    nlinarith only [h1, this, hs0, hJ0, hD0]
  -- the upper bound `J ≤ 2 (4/3)^k`
  have hJup : J ≤ 2 * (4 / 3) ^ k := by
    have h43p : (0 : ℝ) < (4 / 3) ^ k := by positivity
    have : (3 / 4 : ℝ) ^ k * J ≤ 2 := (mul_le_mul_of_nonneg_right hD hJ0.le).trans h2
    nlinarith only [this, h34, h43p]
  refine le_min ?_ ?_
  · rw [sq]
    exact mul_le_mul_of_nonneg_right hJlow hJ0.le
  · have hc : 1 / (2 * 10 ^ k) * J ≤ 1 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
      linarith only [hJup, h43]
    calc 1 / (2 * 10 ^ k) * h ^ e * J = h ^ e * (1 / (2 * 10 ^ k) * J) := by ring
      _ ≤ 1 * 1 := mul_le_mul hs1 hc (by positivity) zero_le_one
      _ = 1 := one_mul 1

/-! ## The weighted-to-unweighted comparison -/

/-- **Weighted-to-unweighted comparison.** If `w |ω_k| ≤ min(|ω_k|², 1)` on a measurable
`U`, `w > 0`, then the localized unweighted energy on `U` is at most `w⁻¹` times the weighted
fiber energy. -/
theorem splitFiberEnergyOnGen_le_weighted {k : ℕ} (X : ClosedUnitRicciSource.{u} E)
    (y : Fin k → ℝ → X.data.M → ℝ) (t : ℝ) (a : Fin k → ℝ) {U : Set X.data.M}
    (hU : MeasurableSet U) {w : ℝ} (hw : 0 < w)
    (hfloor : ∀ z ∈ U,
      w * splitPrefixJacobianGen X y (Fin.last k) t z ≤ splitFiberWeightGen X y t z) :
    splitFiberEnergyOnGen X y t a U ≤
      ENNReal.ofReal w⁻¹ * splitFiberEnergyWeightedGen X y t a := by
  unfold splitFiberEnergyOnGen splitFiberEnergyWeightedGen
  rw [← ENNReal.liminf_const_mul_of_ne_zero_of_ne_top
    (by simpa only [ne_eq, ENNReal.ofReal_eq_zero, not_le] using inv_pos.mpr hw)
    ENNReal.ofReal_ne_top]
  refine Filter.liminf_le_liminf (Filter.Eventually.of_forall fun ρ => ?_)
  set μ := conjugateKernelMeasure X.data.S.base.metric X.kernel 0 X.data.basepoint t
  set S : Set X.data.M := {x | ∀ j, |y j t x - a j| < ρ}
  set F : X.data.M → ℝ := fun x => normGradSqFun (X.data.S.base.metric t)
    (kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint) x ^ 2
  have hF : ∀ x, 0 ≤ F x := fun x => sq_nonneg _
  have hpt : ∀ z ∈ U, ENNReal.ofReal (F z * splitPrefixJacobianGen X y (Fin.last k) t z) ≤
      ENNReal.ofReal w⁻¹ * ENNReal.ofReal (splitWeightedGradientIntegrandGen X y t z) := by
    intro z hz
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hw.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := mul_le_mul_of_nonneg_left (hfloor z hz) (hF z)
    have h2 : F z * splitPrefixJacobianGen X y (Fin.last k) t z =
        w⁻¹ * (F z * (w * splitPrefixJacobianGen X y (Fin.last k) t z)) := by
      field_simp
    rw [h2]
    exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hw.le)
  have hint : ∫⁻ x in U ∩ S, ENNReal.ofReal (F x * splitPrefixJacobianGen X y (Fin.last k) t x)
      ∂μ ≤ ENNReal.ofReal w⁻¹ *
        ∫⁻ x in S, ENNReal.ofReal (splitWeightedGradientIntegrandGen X y t x) ∂μ := by
    rw [← Measure.restrict_restrict hU, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc _ ≤ ∫⁻ x in U, ENNReal.ofReal w⁻¹ *
          ENNReal.ofReal (splitWeightedGradientIntegrandGen X y t x) ∂(μ.restrict S) :=
          setLIntegral_mono' hU hpt
      _ ≤ _ := setLIntegral_le_lintegral _ _
  calc ENNReal.ofReal (((2 * ρ) ^ k)⁻¹) *
        ∫⁻ x in U ∩ S, ENNReal.ofReal (F x * splitPrefixJacobianGen X y (Fin.last k) t x) ∂μ
      ≤ ENNReal.ofReal (((2 * ρ) ^ k)⁻¹) * (ENNReal.ofReal w⁻¹ *
        ∫⁻ x in S, ENNReal.ofReal (splitWeightedGradientIntegrandGen X y t x) ∂μ) := by
        gcongr
    _ = _ := mul_left_comm _ _ _

/-! ## Assembly -/

/-- The final arithmetic: with `s = h^e`, `e ≤ 1`, `0 < h ≤ 1`,
`(M s⁻¹)^{1/4} h^{1/2} ≤ M^{1/4} h^{1/4}`. -/
theorem rpow_quarter_arith {M h e : ℝ} (hM : 0 ≤ M) (hh : 0 < h) (hh1 : h ≤ 1)
    (he : e ≤ 1) :
    (M * (h ^ e)⁻¹) ^ (1 / 4 : ℝ) * h ^ (1 / 2 : ℝ) ≤ M ^ (1 / 4 : ℝ) * h ^ (1 / 4 : ℝ) := by
  have hs0 : 0 < h ^ e := Real.rpow_pos_of_pos hh e
  rw [Real.mul_rpow hM (inv_nonneg.mpr hs0.le), Real.inv_rpow hs0.le, ← Real.rpow_mul hh.le,
    mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hM _)
  have hq : 0 < h ^ (e * (1 / 4)) := Real.rpow_pos_of_pos hh _
  rw [inv_mul_le_iff₀ hq, ← Real.rpow_add hh]
  exact Real.rpow_le_rpow_of_exponent_ge hh hh1 (by linarith only [he])

/-- **Weighted `Prop_Slicing_c` at small scales over its two children.** -/
theorem splitFiberSmallScaleOscillationWeightedGen_of_children {n : ℕ}
    (hG : SplitFiberGramFloorStatementGen.{u} E n)
    (hM : SplitFiberLocalOscillationStatementGen.{u} E n) :
    SplitFiberSmallScaleOscillationWeightedStatementGen.{u} E n := by
  intro hdim hn Y L
  obtain ⟨η₁, hη₁, hgram⟩ := hG hdim hn Y
  obtain ⟨η₂, C₂, hη₂, hC₂, hmor⟩ := hM hdim hn Y
  set k : ℕ := n - 2 with hkdef
  set c : ℝ := 1 / (2 * 10 ^ k) with hcdef
  have hc : 0 < c := by positivity
  set Lp : ℝ := max L 0 with hLpdef
  have hLp : 0 ≤ Lp := le_max_right _ _
  set η : ℝ := min (min η₁ η₂) (min (1 / 4) (1 / ((k : ℝ) + 1))) with hηdef
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hηpos : 0 < η := lt_min (lt_min hη₁ hη₂) (lt_min (by norm_num) (by positivity))
  have hη14 : η ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hηη₁ : η ≤ η₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hηη₂ : η ≤ η₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hkη : (k : ℝ) * η ≤ 1 := by
    have h1 : η ≤ 1 / ((k : ℝ) + 1) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : (k : ℝ) * η ≤ (k : ℝ) * (1 / ((k : ℝ) + 1)) := mul_le_mul_of_nonneg_left h1 hk0
    have h3 : (k : ℝ) * (1 / ((k : ℝ) + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]
      linarith only
    linarith only [h2, h3]
  refine ⟨η, C₂ * (Lp / c) ^ (1 / 4 : ℝ), ⟨hηpos, hη14⟩,
    mul_nonneg hC₂ (Real.rpow_nonneg (div_nonneg hLp hc.le) _), ?_⟩
  intro X δ y htime hδ hks hJ hsplit hst t ht a hreg hen x hx x' hx' h hh hW1 hW2 hW3 hr hN
    hpass hd
  have hh1 : h ≤ 1 := hh.2.trans (by norm_num)
  have hpass' := hpass
  obtain ⟨B, hBl, hBd, hBn, hsB, hstB⟩ := hpass'
  obtain ⟨U, hUo, hUball, hUJ⟩ := hgram η ⟨hηpos, hηη₁⟩ X δ y htime hδ hks hJ
    hsplit hst t ht a hreg x hx h hh hW1 hW2 hW3 hr hN B hsB hstB
  obtain ⟨hdet1, hdet2⟩ := det_bounds_of_quant hBl hBd hBn hη14 hh.1
  have hdetabs : |B.det| = B.det := abs_of_pos (lt_of_lt_of_le (by positivity) hdet1)
  set s : ℝ := h ^ ((k : ℝ) * η) with hsdef
  have hs0 : 0 < s := Real.rpow_pos_of_pos hh.1 _
  have hfloor : ∀ z ∈ U,
      c * s * splitPrefixJacobianGen X y (Fin.last k) t z ≤ splitFiberWeightGen X y t z := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := hUJ z hz
    rw [hdetabs] at hz1 hz2
    exact weight_floor_of_gram hdet1 hdet2 hz1 hz2 hh.1 hh1 (mul_nonneg hk0 hηpos.le)
  have hloc : splitFiberEnergyOnGen X y t a U ≤ ENNReal.ofReal (Lp / c * s⁻¹) := by
    calc splitFiberEnergyOnGen X y t a U
        ≤ ENNReal.ofReal (c * s)⁻¹ * splitFiberEnergyWeightedGen X y t a :=
          splitFiberEnergyOnGen_le_weighted X y t a hUo.measurableSet (mul_pos hc hs0) hfloor
      _ ≤ ENNReal.ofReal (c * s)⁻¹ * ENNReal.ofReal Lp :=
          by gcongr; exact hen.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
      _ = ENNReal.ofReal (Lp / c * s⁻¹) := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (mul_pos hc hs0).le)]
          congr 1
          field_simp
  have hosc := hmor η ⟨hηpos, hηη₂⟩ X δ y htime hδ hks hJ hsplit hst t ht a hreg
    x hx x' hx' h hh hW1 hW2 hW3 hr hN (hpass.toPassing (by linarith only [hη14])) U hUo
    hUball (Lp / c * s⁻¹) (mul_nonneg (div_nonneg hLp hc.le) (inv_nonneg.mpr hs0.le)) hloc hd
  refine hosc.trans ?_
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (rpow_quarter_arith (div_nonneg hLp hc.le) hh.1 hh1 hkη) hC₂

end RicciFlow.Bamler.Structure

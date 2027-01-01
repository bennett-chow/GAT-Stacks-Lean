/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenFullPassing

/-! # Staticity at a passing radius for `k = n - 2` coordinates over two children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Cl_rprime_A_b` (line 6774ff.). This
file proves `SplitPassingScaleStaticStatementGen E n` of `Prop173FloorSelectionGenFullPassing`
(`splitPassingScaleStaticGen_of_children`) over two named children, the `k`-coordinate forms
of the two halves of the dimension-four proof `passingScaleStatic`:

* `SplitScaleStaticCostWindowStatementGen` (cost windows): the scalar term `∫∫ |R| |ω_k|` on
  `[t - ε r², t - ε r² / 2]` is at most the stopping cost `splitStoppingCostGen` on
  `[t - r², t - σ r²]` (dimension four: `stopping_cost_mono_subwindow` and
  `scalar_stopping_integral_le_stopping_cost` of `SlicingStoppingCostWindows`);
* `SplitScaleStaticScalarStoppingStatementGen` (rescaled unit staticity): the scalar stopping
  inequality at the physical scale `r` with factor `(ε² / 4) r⁻²` gives scale-normalized
  `(ε, r)`-staticity (dimension four: the rescaling part of `passingScaleStatic` with
  `exists_unit_static_tolerance_of_two_coordinate_scalar_stopping_general`).

The assembly bounds the infimum of the prefix denominators by the top one (`l = k`), uses
`σ ≤ ε² / 4 ≤ ε / 2`, and takes the minimum of the two row thresholds.

The staticity conclusion is the scale-normalized `IsScaleNormalizedAlmostStatic` at radius
`r` (`r² ∫ R ≤ ε`); no literal `IsAlmostStatic` at radius `r ≠ 1` is used anywhere.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.Evolving
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Bamler.Entropy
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

/-! ## The two children -/

/-- **Child (cost windows).** There is a row threshold `δ₀` such that on an original row with
tolerance `δ ≤ δ₀`, at `(x, t)`, `t ∈ [-2, -1]`, a radius `r ≤ 1/10`, `ε ∈ (0, 1)` and
`σ ∈ (0, ε / 2]`, the scalar term `∫∫ |R| |ω_k|` of the conjugate kernel based at `(x, t)` on
`[t - ε r², t - ε r² / 2]` is at most the stopping cost `splitStoppingCostGen` on
`[t - r², t - σ r²]`.

Why true: as `stopping_cost_mono_subwindow` and `scalar_stopping_integral_le_stopping_cost`
(dimension four, `Fin 2`, regularized two-Jacobian). All windows lie in
`[-4, -1/2] ⊆ [-δ⁻¹, -δ]`, where `y` is smooth and the row is regular, so every integrand is
continuous and every integral is finite. The scalar term and the Hessian term have
nonnegative integrands, so they only grow with the window. For the endpoint drops,
`d/dt ∫ |ω_l| dν_t = ∫ □ |ω_l| dν_t` (conjugate heat kernel) and, by Kato,
`□ |ω_l| ≤ |□ ω_l|` weakly (regularize `(|ω_l|² + b²)^{1/2}`, `b → 0`, as in dimension four);
`□ ω_l = -2 Σ_{i<j<l} (∇² y_i ∧ ∇² y_j terms)` (the `dy_i` are heat flows of closed forms
under Ricci flow), and AM-GM (`Π_{m≠i,j} |∇y_m| ≤ (l-2)⁻¹ Σ_m |∇y_m|^{l-2}`,
`Σ_{i<j} |a_i||a_j| ≤ (l-1)/2 Σ a_i²`) gives `|□ ω_l| ≤ 2 ×` the `l`-th summand of
`splitHessianWeightGen` (`□|ω_1| ≤ 0`, `ω_0 = 1`). So each piece of drop of `∫ |ω_l|` on a
subinterval is `≥ -2 ×` the majorant integral there, and the cost on the big window
(drops add over subintervals, the Hessian weight carries the factor `4`) dominates the cost on
`[t - ε r², t - ε r² / 2]`, which dominates its scalar term.

Size: 400–700 lines (dimension four: `SlicingStoppingCostWindows` and its Jacobian evolution
inputs, ~600 lines over `Fin 2`, plus the `k`-form wedge estimate). -/
def SplitScaleStaticCostWindowStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n →
  ∃ δ₀ : ℝ, 0 < δ₀ ∧
  ∀ (X : ClosedUnitRicciSource.{u} E), X.time = 0 →
  ∀ δ ∈ Ioc (0 : ℝ) δ₀,
  X.kernelStart ≤ splittingStart 0 δ 1 →
  Icc X.kernelStart 0 ⊆ X.domain.regular →
  ∀ (y : Fin (n - 2) → ℝ → X.data.M → ℝ),
  IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y →
  ∀ t ∈ Icc (-2 : ℝ) (-1), ∀ x : X.data.M, ∀ r ∈ Ioc (0 : ℝ) (1 / 10),
  ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ σ ∈ Ioc (0 : ℝ) (ε / 2),
  (∫ v in (t - ε * r ^ 2)..(t - ε * r ^ 2 / 2), ∫ z,
      |metricScalarAt (X.data.S.base.metric v) z| *
        splitPrefixJacobianGen X y (Fin.last (n - 2)) v z
      ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t x v) ≤
    splitStoppingCostGen X y t x (t - r ^ 2) (t - σ * r ^ 2)

/-- **Child (rescaled unit staticity).** For `ε ∈ (0, 1)` there is a branch ceiling `η₀`; for
`η ≤ η₀` a row threshold `δ₀`, such that on an original row with tolerance `δ ≤ δ₀`: at
`(x, t)`, `t ∈ [-2, -1]`, a radius `r ≤ 1/10`, and a lower triangular `B` with positive
diagonal making `B(y - y(x))` a strong `(k, η, r)`-splitting map, the scalar stopping
inequality `∫_{t-εr²}^{t-εr²/2} ∫ |R| |ω_k| ≤ (ε²/4) r⁻² ∫_{t-r²}^{t-r²/2} ∫ |ω_k|` makes
`(x, t)` scale-normalized `(ε, r)`-static.

Why true: as the second half of `passingScaleStatic` (dimension four). Rescale
parabolically by `c = r⁻²` at the pole (`ClosedUnitRicciSource.unitRescaling_contract`); the
rescaled `B(y - y(x))` is strong `(k, η, 1)`-splitting at the unit pole
(`IsStrongSplittingMap.unitRescaled`); its top Jacobian is `det B · |ω_k(y)|` at the
corresponding physical time (Gram of `B∇y` is `B (Gram ∇y) Bᵀ`, the rescaled gradients and
inner products cancel), and `|R|` scales by `c⁻¹`, so the inequality becomes the unit
inequality `∫_{-ε}^{-ε/2} ∫ |R'| |ω'_k| ≤ (ε²/4) ∫_{-1}^{-1/2} ∫ |ω'_k|`. The row's
`δ`-staticity gives the unit scalar floor `R' ≥ -ε` on `[-ε⁻¹, -ε]` (`δ r² ≤ ε`). The unit
lemma for `k` coordinates (dimension four:
`exists_unit_static_tolerance_of_two_coordinate_scalar_stopping_general`) uses only the
`L²` closeness `∫ (|ω'_k| - 1)² dν ≤ κ` of a strong `(k, η, 1)`-splitting map (Bamler III,
splitting estimates; for `k = 0`, `|ω'_0| = 1`), the scalar square energy bound on the short
band (dimension `n` form of `scalar_sq_integrable_and_le_on_short_unit_band`, constant
`n²/(2ε) + nε/2` instead of `8/ε + 2ε`; the budget `λ` adjusts) and the monotonicity of the
conjugate scalar mean; it gives literal `(ε, 1)`-staticity of the rescaled flow, which is
scale-normalized `(ε, r)`-staticity of the original (`isScaleNormalizedAlmostStatic_one_iff`,
`isScaleNormalizedAlmostStatic_rescaled_iff`).

Size: 500–800 lines (dimension four: the rescaling half of `passingScaleStatic`, ~250 lines,
`ScalarStoppingStaticityGeneral`, ~300 lines, the `Fin 2` Jacobian error and rescaling lemmas
`OrderedTwoJacobianError`, `JacobianParabolicScaling`, `OrderedJacobianAffineAction`, to be
ported to `k` coordinates, and a dimension-`n` scalar square bound). -/
def SplitScaleStaticScalarStoppingStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n →
  ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ η₀ : ℝ, 0 < η₀ ∧
  ∀ η ∈ Ioc (0 : ℝ) η₀, ∃ δ₀ : ℝ, 0 < δ₀ ∧
  ∀ (X : ClosedUnitRicciSource.{u} E), X.time = 0 →
  ∀ δ ∈ Ioc (0 : ℝ) δ₀,
  X.kernelStart ≤ splittingStart 0 δ 1 →
  Icc X.kernelStart 0 ⊆ X.domain.regular → X.almostStatic δ →
  ∀ (y : Fin (n - 2) → ℝ → X.data.M → ℝ),
  IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y →
  ∀ t ∈ Icc (-2 : ℝ) (-1), ∀ x : X.data.M, ∀ r ∈ Ioc (0 : ℝ) (1 / 10),
  ∀ B : Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ, B.IsLowerTriangular → (∀ j, 0 < B j j) →
  IsStrongSplittingMap X.data.S.base.metric X.kernel t η r x
    (splittingLinearAction B (poleShiftedCoordinates y t x)) →
  (∫ v in (t - ε * r ^ 2)..(t - ε * r ^ 2 / 2), ∫ z,
      |metricScalarAt (X.data.S.base.metric v) z| *
        splitPrefixJacobianGen X y (Fin.last (n - 2)) v z
      ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t x v) ≤
    (ε ^ 2 / 4) * (r ^ 2)⁻¹ * ∫ v in (t - r ^ 2)..(t - r ^ 2 / 2), ∫ z,
      splitPrefixJacobianGen X y (Fin.last (n - 2)) v z
      ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t x v →
  IsScaleNormalizedAlmostStatic X.data.S X.kernel t ε r x

/-! ## Assembly -/

/-- **Staticity at a passing radius for `k = n - 2` coordinates over its two children.** -/
theorem splitPassingScaleStaticGen_of_children {n : ℕ}
    (hwin : SplitScaleStaticCostWindowStatementGen.{u} E n)
    (hstop : SplitScaleStaticScalarStoppingStatementGen.{u} E n) :
    SplitPassingScaleStaticStatementGen.{u} E n := by
  intro hdim hn ε hε
  obtain ⟨δW, hδW, hW⟩ := hwin hdim hn
  obtain ⟨η₀, hη₀, hS⟩ := hstop hdim hn ε hε
  refine ⟨η₀, hη₀, fun η hη => ?_⟩
  obtain ⟨δS, hδS, hS⟩ := hS η hη
  refine ⟨min δW δS, lt_min hδW hδS, ?_⟩
  intro X htime δ hδ ha hJ hst y hy t ht x r hr σ hσ hdef B hBl hBd hw
  have hδW' : δ ∈ Ioc (0 : ℝ) δW := ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩
  have hδS' : δ ∈ Ioc (0 : ℝ) δS := ⟨hδ.1, hδ.2.trans (min_le_right _ _)⟩
  have hr2 : 0 < r ^ 2 := pow_pos hr.1 2
  have hσε : σ ≤ ε / 2 := by nlinarith only [hσ.2, hε.1, hε.2]
  have hcost := hW X htime δ hδW' ha hJ y hy t ht x r hr ε hε σ ⟨hσ.1, hσε⟩
  refine hS X htime δ hδS' ha hJ hst y hy t ht x r hr B hBl hBd hw (hcost.trans ?_)
  -- the stopping test at `r` and the top prefix denominator
  set D : Fin (n - 2 + 1) → ℝ := fun l => ∫ v in (t - r ^ 2)..(t - r ^ 2 / 2), ∫ z,
    splitPrefixJacobianGen X y l v z
      ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t x v
  have htest : splitStoppingCostGen X y t x (t - r ^ 2) (t - σ * r ^ 2) ≤
      (σ / r ^ 2) * ⨅ l, D l := by
    have h := hdef
    unfold splitStoppingDefectGen at h
    linarith only [h]
  have hinf : (⨅ l, D l) ≤ D (Fin.last (n - 2)) := ciInf_le (Finite.bddBelow_range D) _
  have hDtop : 0 ≤ D (Fin.last (n - 2)) :=
    intervalIntegral.integral_nonneg (by linarith only [hr2])
      (fun v _ => integral_nonneg (fun z => Real.sqrt_nonneg _))
  have hσr : 0 ≤ σ / r ^ 2 := div_nonneg hσ.1.le hr2.le
  calc splitStoppingCostGen X y t x (t - r ^ 2) (t - σ * r ^ 2)
      ≤ (σ / r ^ 2) * ⨅ l, D l := htest
    _ ≤ (σ / r ^ 2) * D (Fin.last (n - 2)) := mul_le_mul_of_nonneg_left hinf hσr
    _ ≤ (ε ^ 2 / 4) * (r ^ 2)⁻¹ * D (Fin.last (n - 2)) := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hσ.2 (inv_nonneg.mpr hr2.le)) hDtop

end RicciFlow.Bamler.Structure

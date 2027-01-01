/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop171StepThreeOrientedRowsChildren
import RicciFlow.Bamler.Structure.Prop173NormalizationGen

/-! # The carrier-preserving selfsimilar-scale step for `Δ = 3`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Prop_eps_reg_codim_4_weaker` (line 7302, "without loss of generality `r = 1` and `t_0 = 0`"),
as used in the `Δ = 3` cone contradiction of `Prop_reg_codim_4` (line 6026,
`Prop_NN_almost_constant_selfsimilar`).

`scaledOrientedRowThree` proves the frozen `ScaledOrientedRowThreeStatement`
(`Prop171StepThreeOrientedRowsChildren.lean`). The proof is the selfsimilar-scale step of
`Prop173NormalizationGen.lean` (private there, so copied): a selfsimilar scale
`ρ ∈ [θ, 1]`, `θ = (1/2)^{selfsimilarBadScaleBound n B ε (1/2)}`, is rescaled to one by
`ClosedUnitRicciSource.parabolicAtPole`, with `η₀ = ε θ²`. The rescaled row keeps the carrier,
topology and charts of the original (`PointedFlowData.parabolicAt`), so the carrier equality is
`rfl` and every orientation of the original row is one of the rescaled row.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- The uniform selfsimilar-scale fraction at entropy budget `B` and tolerance `ε`
(a copy of the private `normalizationScaleFractionGen`). -/
def scaledOrientedRowScaleFraction (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (B ε : ℝ) : ℝ :=
  (1 / 2 : ℝ) ^ selfsimilarBadScaleBound (Module.finrank ℝ E) B ε (1 / 2)

/-- **Selfsimilar-scale step, carrier-preserving** (a copy of the private
`exists_normalized_row_of_regularGen`, with the carrier and orientation kept). On a source with
regular kernel slab, budget `B`, `k` strong coordinates and staticity at tolerance `η`, and
radius below `η`, every tolerance `ε ∈ (0,1)` with `η ≤ ε θ²` yields a normalized source at pole
time `0` with all three tests at tolerance `ε` and radius below `ε`, on the same carrier and
with every orientation of the original. -/
theorem exists_scaled_oriented_row [NeZero (Module.finrank ℝ E)] {k m : ℕ} {B η ε : ℝ}
    (W : ClosedUnitRicciSource.{u} E) (hη : 0 < η) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hbudget₀ : η ≤ ε * scaledOrientedRowScaleFraction E B ε ^ 2)
    (ha : W.kernelStart ≤ splittingStart W.time η 1)
    (hJ : Icc W.kernelStart W.time ⊆ W.domain.regular)
    (hN : -B ≤ W.entropy) (hsplit : W.kSplit k η) (hstatic : W.almostStatic η)
    (hR : W.radius < ENNReal.ofReal η)
    (ho : Nonempty (ManifoldOrientation 𝓘(ℝ, E) W.data.M m)) :
    ∃ (X : ClosedUnitRicciSource.{u} E) (y : Fin k → ℝ → X.data.M → ℝ),
      X.data.M = W.data.M ∧ Nonempty (ManifoldOrientation 𝓘(ℝ, E) X.data.M m) ∧
      X.time = 0 ∧ X.kernelStart ≤ splittingStart 0 ε 1 ∧
      Icc X.kernelStart 0 ⊆ X.domain.regular ∧ -B ≤ X.entropy ∧
      IsStrongSplittingMap X.data.S.base.metric X.kernel 0 ε 1 X.data.basepoint y ∧
      IsAlmostSelfsimilar X.data.S X.kernel 0 ε 1 X.data.basepoint ∧
      X.almostStatic ε ∧ X.radius < ENNReal.ofReal ε := by
  let θ := scaledOrientedRowScaleFraction E B ε
  have hθ : 0 < θ := pow_pos (by norm_num) _
  have hη1 : η < 1 := hstatic.epsilon_lt_one
  have hunit : W.kernelStart ≤ W.time - 1 := by
    refine ha.trans ?_
    have hi : 1 ≤ η⁻¹ := (one_le_inv₀ hη).mpr hη1.le
    simp only [splittingStart, one_pow, mul_one]
    linarith only [hi]
  have hab : W.kernelStart < W.time := hunit.trans_lt (sub_lt_self _ one_pos)
  have hT : W.time ∈ W.domain.carrier := W.domain.regular_subset (hJ ⟨hab.le, le_rfl⟩)
  have hg := W.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  obtain ⟨ρ, hρ, hss⟩ := exists_selfsimilar_scale_in_uniform_interval W.data.S
    W.data.isSolution W.isKernel hg le_rfl (Ioo_subset_Icc_self.trans hJ)
    (hJ.trans W.domain.regular_subset) (by simpa only [one_pow] using hunit) hε one_pos
    (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1) W.data.basepoint
    (by simpa only [ClosedUnitRicciSource.entropy, one_pow] using hN)
  rw [mul_one] at hρ
  change θ ≤ ρ ∧ ρ ≤ 1 at hρ
  have hρ0 : 0 < ρ := hθ.trans_le hρ.1
  have hρI : ρ ∈ Ioc (0 : ℝ) 1 := ⟨hρ0, hρ.2⟩
  have hbudget : η ≤ ε * ρ ^ 2 := hbudget₀.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hθ.le hρ.1 2) hε.1.le)
  have hband := splitting_band_subset_of_unit_radius_budget (T := W.time) hη hε.1 hρI hbudget
  have hstart : W.kernelStart ≤ splittingStart W.time ε ρ :=
    ha.trans ((hband ⟨le_rfl, (splitting_time_order (T := W.time) hε.1 hε.2 hρ0).1.le⟩).1)
  let c := ρ⁻¹ ^ 2
  have hc : 0 < c := pow_pos (inv_pos.mpr hρ0) 2
  have hsqrt : Real.sqrt c = ρ⁻¹ := Real.sqrt_sq (inv_nonneg.mpr hρ0.le)
  have hscale : Real.sqrt c * ρ = 1 := by rw [hsqrt, inv_mul_cancel₀ hρ0.ne']
  let Z := W.parabolicAtPole c hc hT hab hg
  have hnewstart : Z.kernelStart ≤ splittingStart Z.time ε 1 := by
    have hh := mul_le_mul_of_nonneg_left (sub_le_sub_right hstart W.time) hc.le
    have he := splittingStart_rescaled hc W.time W.time ε ρ
    simpa only [sub_self, mul_zero, hscale, ClosedUnitRicciSource.parabolicAtPole,
      Z] using (hh.trans_eq he.symm)
  have hρsq : W.time - 1 ≤ W.time - ρ ^ 2 := by nlinarith only [hρ0, hρ.2]
  have hNold : -B ≤ pointedNashEntropy W.data.S.base.metric W.kernel
      (W.time - ρ ^ 2) W.time W.data.basepoint :=
    pointedNashEntropy_ge_of_reference_le W.data.S W.data.isSolution W.isKernel hg le_rfl
      (Ioo_subset_Icc_self.trans hJ) (hJ.trans W.domain.regular_subset) (NeZero.pos _)
      hunit hρsq (sub_lt_self _ (sq_pos_of_pos hρ0)) W.data.basepoint hN
  have hclock : c * (W.time - ρ ^ 2 - W.time) = -1 := by
    calc
      c * (W.time - ρ ^ 2 - W.time) = -((ρ⁻¹ * ρ) ^ 2) := by dsimp only [c]; ring
      _ = -1 := by rw [inv_mul_cancel₀ hρ0.ne']; norm_num
  have hNZ : -B ≤ Z.entropy := by
    rw [W.parabolicAtPole_entropy_eq c hc hT hab hg (hunit.trans hρsq)
      (sub_lt_self _ (sq_pos_of_pos hρ0)) hclock]
    exact hNold
  have hsplitρ : IsStronglySplit W.data.S.base.metric W.kernel W.time ε ρ W.data.basepoint
      (k : ℤ) :=
    IsStronglySplit.restrict_unit_radius hsplit hη hρI hbudget
  have hsplitZ : Z.kSplit k ε := by
    change IsStronglySplit (rescaledMetricFamily W.data.S.base.metric c hc W.time)
      (rescaledKernel (Module.finrank ℝ E) W.kernel c W.time) 0 ε 1 W.data.basepoint (k : ℤ)
    simpa only [sub_self, mul_zero, hscale] using hsplitρ.rescaled hc W.time hε hρ0
  have hstaticZ : Z.almostStatic ε :=
    W.parabolicAtPole_almostStatic c hc hT hab hg hρ.2 rfl
      (IsAlmostStatic.restrict_radius hstatic hρ0 hρ.2
        (by simpa only [one_pow, mul_one] using hbudget) hε.2)
  have hssZ : Z.almostSelfsimilar ε := by
    change IsAlmostSelfsimilar (parabolicSolution W.data.S W.time c hc hT)
      (rescaledKernel (Module.finrank ℝ E) W.kernel c W.time) 0 ε 1 W.data.basepoint
    simpa only [sub_self, mul_zero, hscale] using
      hss.rescaled W.isKernel hstart le_rfl hc W.time hT
  have hηρ : η ≤ ε * ρ := by
    have hh := mul_le_mul_of_nonneg_left hρ.2 (mul_pos hε.1 hρ0).le
    nlinarith only [hh, hbudget]
  have hbadZ : Z.radius < ENNReal.ofReal ε := by
    rw [(W.parabolicAtPoleComparison c hc hT hab hg).radius]
    change ENNReal.ofReal (Real.sqrt c) * W.radius < ENNReal.ofReal ε
    rw [hsqrt]
    have hh : ENNReal.ofReal ρ⁻¹ * W.radius < ENNReal.ofReal ρ⁻¹ * ENNReal.ofReal η := by
      simpa only [mul_comm] using ENNReal.mul_lt_mul_left
        (ENNReal.ofReal_pos.mpr (inv_pos.mpr hρ0)).ne' ENNReal.ofReal_ne_top hR
    apply hh.trans_le
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hρ0.le)]
    apply ENNReal.ofReal_le_ofReal
    rw [inv_mul_le_iff₀ hρ0]
    linarith only [hηρ]
  have hoZ : Nonempty (ManifoldOrientation 𝓘(ℝ, E) Z.data.M m) := ho
  obtain ⟨y, hy⟩ := hsplitZ
  exact ⟨Z, y, rfl, hoZ, rfl, hnewstart, W.parabolicAtPole_regular_slab c hc hT hab hg hJ, hNZ,
    hy, hssZ, hstaticZ, hbadZ⟩

/-- **The carrier-preserving selfsimilar-scale step for `Δ = 3`**
(`ScaledOrientedRowThreeStatement`, line 7302): `η₀ = ε θ²` with
`θ = (1/2)^{selfsimilarBadScaleBound n B ε (1/2)}`. -/
theorem scaledOrientedRowThree : ScaledOrientedRowThreeStatement.{u} := by
  intro n hn B ε hε
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  refine ⟨ε * scaledOrientedRowScaleFraction (EuclideanSpace ℝ (Fin n)) B ε ^ 2,
    mul_pos hε.1 (pow_pos (pow_pos (by norm_num) _) 2), ?_⟩
  intro η hη hη₀ W ha hJ hN hsplit hstatic hR ho
  exact exists_scaled_oriented_row W hη hε hη₀ ha hJ hN hsplit hstatic hR ho

end RicciFlow.Bamler.Structure

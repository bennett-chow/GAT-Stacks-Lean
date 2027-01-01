/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceGenRadial
import RicciFlow.Bamler.Structure.RowSliceRadialDefectsAveragedProof

/-! # Dimension-`n` siblings of the averaged radial defects (drafts)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Prop_construction_almost_radial`
(lines 4010–4032) and its proof (lines 4034–4130).

The pointwise integrands of `RowSliceRadialDefectsAveragedProof` are restated with `k`
coordinates, the drift integrand with radial dimension `m` (`2(n - k)` in the statements).
Constants: in the pointwise drift bound
`|Δ_f q - 2(n - k) + q/τ| ≤ √n √H + 2 Σⱼ ||∇yⱼ|² - 1| + ||∇q|² - 4q| + Σⱼ |yⱼ| |⟨∇q, ∇yⱼ⟩|`
the factor `2 = √4` of the trace bound `|tr B| ≤ √n |B|` becomes `√n`; the Gram factor `2`,
from `Δq - 2(n - k) = tr(∇²q - 2(g - Σ dyⱼ ⊗ dyⱼ)) + 2Σ(1 - |∇yⱼ|²)`, stays.

Each `…Gen'` statement is a **draft (Lane A); Lane C reviews and freezes**; the bridges
`…Gen'_four` identify the instance `n = 4`, `k = 2` with the frozen statement.

Proved in dimension `n` for every `k`: `rowSliceGradientDefectAveragedGen'` (no children:
clause `Eq` at `α = 0`), and `rowSliceDriftDefectAveragedGen'_of_children` over the pointwise
bound and the pairing moment child. The Gram term is now bounded by `k δᵢ`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Transport
open DifferentialGeometry.Tensor0SBundle RicciFlow.Geometry.Operator
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## Bridges at `n = 4`, `k = 2` -/

theorem sqrt_natCast_four_eq_two : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
  rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem rowSliceDriftPointwiseLevelTwoStatementGen'_four :
    RowSliceDriftPointwiseLevelTwoStatementGen'.{u} E 4 2 ↔
      RowSliceDriftPointwiseLevelTwoStatement.{u} E := by
  constructor
  · intro h hdim A X δ y hrows i t ht x
    have := h hdim A X δ y hrows i t ht x
    rw [radialDimGen_four, sqrt_natCast_four_eq_two] at this
    exact this
  · intro h hdim A X δ y hrows i t ht x
    rw [radialDimGen_four, sqrt_natCast_four_eq_two]
    exact h hdim A X δ y hrows i t ht x

theorem rowSlicePairingMomentAveragedLevelTwoStatementGen'_four :
    RowSlicePairingMomentAveragedLevelTwoStatementGen'.{u} E 4 2 ↔
      RowSlicePairingMomentAveragedLevelTwoStatement.{u} E :=
  Iff.rfl

/-! ## Row facts with `k` coordinates -/

section Continuity
variable {k : ℕ} {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E} {δ : ℕ → ℝ}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ}

theorem SplitStaticRows.continuousOn_hessDefectGen (hrows : SplitStaticRows k A X δ y)
    (i : ℕ) :
    ContinuousOn (Function.uncurry (rowBandHessDefectGen (X i) (y i)))
      (Icc ((X i).time - 2) ((X i).time - 1) ×ˢ univ) :=
  almostRadialPotential_hessian_error_sq_continuousOn (X i).data.S (X i).data.isSolution
    (X i).isKernel (hrows.locallySmooth i) (hrows.ageBand_subset_kernel i ⟨le_rfl, by linarith⟩).1
    (by linarith) (by linarith) le_rfl
    (fun t ht => (X i).domain.regular_subset (hrows.regular i
      ⟨(hrows.ageBand_subset_kernel i ht).1, (hrows.ageBand_subset_kernel i ht).2.le⟩))
    (fun j => hrows.ageBand_coord i j) 1 _

theorem SplitStaticRows.continuousOn_gramEntryGen (hrows : SplitStaticRows k A X δ y)
    (i : ℕ) (j : Fin k) :
    ContinuousOn (Function.uncurry (rowBandGramEntryGen (X i) (y i) j))
      (Icc ((X i).time - 2) ((X i).time - 1) ×ˢ univ) :=
  ((gradient_norm_sq_continuousOn_family _ (hrows.ageBand_metric i) (y i j)
    (hrows.ageBand_coord i j)).sub continuousOn_const).abs

theorem SplitStaticRows.continuousOn_gramDefectGen (hrows : SplitStaticRows k A X δ y)
    (i : ℕ) :
    ContinuousOn (Function.uncurry (rowBandGramDefectGen (X i) (y i)))
      (Icc ((X i).time - 2) ((X i).time - 1) ×ˢ univ) := by
  change ContinuousOn (fun z : ℝ × (X i).data.M =>
    ∑ j : Fin k, rowBandGramEntryGen (X i) (y i) j z.1 z.2) _
  exact continuousOn_finsetSum _ fun j _ => hrows.continuousOn_gramEntryGen i j

theorem SplitStaticRows.continuousOn_energyDefectGen (hrows : SplitStaticRows k A X δ y)
    (i : ℕ) :
    ContinuousOn (Function.uncurry (rowBandEnergyDefectGen (X i) (y i)))
      (Icc ((X i).time - 2) ((X i).time - 1) ×ˢ univ) :=
  ((gradient_norm_sq_continuousOn_family _ (hrows.ageBand_metric i) _
    (hrows.ageBand_potential i)).sub
    (continuousOn_const.mul (hrows.ageBand_potential i).continuousOn)).abs

theorem SplitStaticRows.continuousOn_pairingDefectGen (hrows : SplitStaticRows k A X δ y)
    (i : ℕ) :
    ContinuousOn (Function.uncurry (rowBandPairingDefectGen (X i) (y i)))
      (Icc ((X i).time - 2) ((X i).time - 1) ×ˢ univ) := by
  change ContinuousOn (fun z : ℝ × (X i).data.M => ∑ j : Fin k, |y i j z.1 z.2| *
    |((X i).data.S.base.metric z.1).inner z.2
      (gradientFun ((X i).data.S.base.metric z.1)
        (almostRadialPotential (X i).data.S.base.metric (X i).kernel (X i).time 1
          (X i).data.basepoint (y i) z.1) z.2)
      (gradientFun ((X i).data.S.base.metric z.1) (y i j z.1) z.2)|) _
  exact continuousOn_finsetSum _ fun j _ =>
    (hrows.ageBand_coord i j).continuousOn.abs.mul
      (gradient_pairing_continuousOn_family _ (hrows.ageBand_metric i) _ (y i j)
        (hrows.ageBand_potential i) (hrows.ageBand_coord i j)).abs

theorem SplitStaticRows.continuousOn_driftIntegrandGen_abs (hrows : SplitStaticRows k A X δ y)
    (i : ℕ) (m : ℝ) :
    ContinuousOn (fun z : ℝ × (X i).data.M => |rowBandDriftIntegrandGen (X i) (y i) m z.1 z.2|)
      (Icc ((X i).time - 2) ((X i).time - 1) ×ˢ univ) := by
  have hq := hrows.ageBand_potential i
  have hm := hrows.ageBand_metric i
  have hL := (contMDiffOn_laplacian_of_joint_metric_within_normed _ hm hq).continuousOn
  have hP := gradient_pairing_continuousOn_family _ hm _ _ (hrows.ageBand_kernelPotential i) hq
  have hD : ContinuousOn (fun z : ℝ × (X i).data.M =>
      almostRadialPotential (X i).data.S.base.metric (X i).kernel (X i).time 1
        (X i).data.basepoint (y i) z.1 z.2 / ((X i).time - z.1))
      (Icc ((X i).time - 2) ((X i).time - 1) ×ˢ univ) :=
    hq.continuousOn.div (continuousOn_const.sub continuousOn_fst) fun z hz => by
      have := hz.1.2
      linarith
  exact (((hL.sub hP).sub continuousOn_const).add hD).abs

/-- Clauses `Hq` and `Eq` at `α = 0`, `r = 1`, `Y = A`, on the age band, with `k`
coordinates. -/
theorem SplitStaticRows.ageBand_radial_clausesGen [NeZero (Module.finrank ℝ E)]
    (hrows : SplitStaticRows k A X δ y)
    (hself : ∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
      (X i).data.basepoint) {e : ℝ} (he0 : 0 < e) (he : e ≤ 1 / 2) {i : ℕ}
    (hsm : δ i ≤ almostRadialThreshold (Module.finrank ℝ E) A e) :
    (∫ t in Icc ((X i).time - 2) ((X i).time - 1), ∫ x, rowBandHessDefectGen (X i) (y i) t x
        ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (X i).data.basepoint t) ≤ e ∧
      (∫ t in Icc ((X i).time - 2) ((X i).time - 1),
        ∫ x, rowBandEnergyDefectGen (X i) (y i) t x
        ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (X i).data.basepoint t) ≤ e := by
  have hanchor : -A ≤ pointedNashEntropy (X i).data.S.base.metric (X i).kernel
      ((X i).time - 1 ^ 2) (X i).time (X i).data.basepoint := by
    rw [one_pow]; exact hrows.entropy i
  have hR := (hrows.split i).almostRadial_homogeneous_estimates (hself i) (hrows.static i)
    (X i).data.isSolution (X i).isKernel (hrows.locallySmooth i) (hrows.kernel_start i) le_rfl
    (fun s hs => hrows.regular i ⟨hs.1.le, hs.2.le⟩) he0 hsm (α := 0)
    ⟨le_rfl, by positivity⟩ hanchor
  dsimp only at hR
  obtain ⟨-, hHi, -, hEi, -, hHb, -, hEb, -, -⟩ := hR
  simp only [zero_mul, Real.exp_zero, mul_one, inv_one, one_pow, one_mul] at hHi hHb hEi hEb
  exact ⟨(ageBand_integral_le he0 he
      (fun t => integral_nonneg fun x => normSq0S_nonneg _ _ _ _) hHi).trans hHb,
    (ageBand_integral_le he0 he (fun t => integral_nonneg fun x => abs_nonneg _) hEi).trans hEb⟩

/-- The strong splitting Gram bound for one diagonal entry, on the age band. -/
theorem SplitStaticRows.ageBand_gram_leGen (hrows : SplitStaticRows k A X δ y) (i : ℕ)
    (j : Fin k) :
    (∫ t in Icc ((X i).time - 2) ((X i).time - 1), ∫ x, rowBandGramEntryGen (X i) (y i) j t x
        ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (X i).data.basepoint t) ≤ δ i := by
  have hc := hrows.continuousOn_gramEntryGen i j
  have hint := hrows.ageBand_integrableOn i _ hc
  have hgram := (hrows.split i).gram j j
  have key : ENNReal.ofReal (∫ t in Icc ((X i).time - 2) ((X i).time - 1),
      ∫ x, rowBandGramEntryGen (X i) (y i) j t x
        ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (X i).data.basepoint t) ≤ ENNReal.ofReal (δ i) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun t => integral_nonneg fun x => abs_nonneg _)]
    refine le_trans ?_ hgram
    unfold splittingGramError
    simp only [↓reduceIte, inv_one, one_pow, ENNReal.ofReal_one, one_mul]
    calc _ = ∫⁻ t in Icc ((X i).time - 2) ((X i).time - 1), ∫⁻ x,
          ENNReal.ofReal (rowBandGramEntryGen (X i) (y i) j t x)
          ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
            (X i).data.basepoint t :=
          setLIntegral_congr_fun measurableSet_Icc fun t ht =>
            ofReal_integral_eq_lintegral_ofReal (hrows.ageBand_slice_integrable i _ hc ht)
              (Eventually.of_forall fun x => abs_nonneg _)
      _ ≤ _ := lintegral_mono_set (hrows.ageBand_subset_split i)
  exact (ENNReal.ofReal_le_ofReal_iff (hrows.tolerance_pos i).le).mp key

/-- The Gram defect on the age band is at most `k δᵢ`. -/
theorem SplitStaticRows.ageBand_gramDefect_leGen (hrows : SplitStaticRows k A X δ y)
    (i : ℕ) :
    (∫ t in Icc ((X i).time - 2) ((X i).time - 1), ∫ x, rowBandGramDefectGen (X i) (y i) t x
        ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (X i).data.basepoint t) ≤ k * δ i := by
  have hc := hrows.continuousOn_gramEntryGen i
  calc _ = ∫ t in Icc ((X i).time - 2) ((X i).time - 1), ∑ j : Fin k,
        ∫ x, rowBandGramEntryGen (X i) (y i) j t x
          ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
            (X i).data.basepoint t :=
        setIntegral_congr_fun measurableSet_Icc fun t ht => by
          simp only [rowBandGramDefectGen]
          exact integral_finsetSum _ fun j _ => hrows.ageBand_slice_integrable i _ (hc j) ht
    _ = ∑ j : Fin k, ∫ t in Icc ((X i).time - 2) ((X i).time - 1),
        ∫ x, rowBandGramEntryGen (X i) (y i) j t x
          ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
            (X i).data.basepoint t :=
        integral_finsetSum _ fun j _ => hrows.ageBand_integrableOn i _ (hc j)
    _ ≤ ∑ _j : Fin k, δ i := Finset.sum_le_sum fun j _ => hrows.ageBand_gram_leGen i j
    _ = k * δ i := by simp

end Continuity

/-! ## The gradient defect in dimension `n` -/

/-- **`RowSliceGradientDefectAveragedLevelTwoStatementGen'`** for every `n` and `k`: clause
`Eq` at `α = 0`, `r = 1`. -/
theorem rowSliceGradientDefectAveragedGen' {n k : ℕ} :
    RowSliceGradientDefectAveragedLevelTwoStatementGen'.{u} E n k := by
  intro hdim hn A X δ y hrows _htime hself
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  refine ⟨fun i => hrows.ageBand_integrableOn i _ (hrows.continuousOn_energyDefectGen i),
    tendsto_zero_of_eventually_le_small (fun i => setIntegral_nonneg measurableSet_Icc
      fun t _ => integral_nonneg fun x => abs_nonneg _) fun e he0 he => ?_⟩
  filter_upwards [hrows.tolerance_tendsto.eventually
    (ge_mem_nhds (almostRadialThreshold_spec (Module.finrank ℝ E) A he0).1)] with i hi
  exact (hrows.ageBand_radial_clausesGen hself he0 he hi).2

/-! ## The drift defect in dimension `n` over its two children -/

/-- `√c √H ≤ c H / (4 b) + b` for `c, H ≥ 0`, `b > 0`. -/
theorem sqrt_mul_sqrt_le_div_add {c H b : ℝ} (hc : 0 ≤ c) (hH : 0 ≤ H) (hb : 0 < b) :
    Real.sqrt c * Real.sqrt H ≤ c * H / (4 * b) + b := by
  have h3 : (Real.sqrt c * Real.sqrt H) ^ 2 = c * H := by
    rw [mul_pow, Real.sq_sqrt hc, Real.sq_sqrt hH]
  rw [div_add' _ _ _ (by positivity), le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (Real.sqrt c * Real.sqrt H - 2 * b)]

/-- **`RowSliceDriftDefectAveragedLevelTwoStatementGen'` over the pointwise bound and the
pairing moment child**, for every `n` and `k`. Slicewise,
`D ≤ n ∫H / (4b) + b + 2 ∫Gram + ∫E + ∫P` by `√n √H ≤ n H / (4b) + b`; integrate over the age
band (length one), let `δᵢ → 0` (the Gram term is `≤ 2 k δᵢ`), then `b → 0`. -/
theorem rowSliceDriftDefectAveragedGen'_of_children {n k : ℕ}
    (hpt : RowSliceDriftPointwiseLevelTwoStatementGen'.{u} E n k)
    (hpair : RowSlicePairingMomentAveragedLevelTwoStatementGen'.{u} E n k) :
    RowSliceDriftDefectAveragedLevelTwoStatementGen'.{u} E n k := by
  intro hdim hn A X δ y hrows htime hself
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  set m := radialDimGen n k with hm
  set ν := fun i t => conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
    (X i).data.basepoint t with hν
  set B := fun i => Icc ((X i).time - 2) ((X i).time - 1) with hB
  have hDint : ∀ i, IntegrableOn (rowSliceDriftDefectGen m (X i) (y i)) (B i) := fun i =>
    hrows.ageBand_integrableOn i (fun t x => |rowBandDriftIntegrandGen (X i) (y i) m t x|)
      (hrows.continuousOn_driftIntegrandGen_abs i m)
  refine ⟨hDint, ?_⟩
  set aH := fun i => ∫ t in B i, ∫ x, rowBandHessDefectGen (X i) (y i) t x ∂ν i t with haH
  set aG := fun i => ∫ t in B i, ∫ x, rowBandGramDefectGen (X i) (y i) t x ∂ν i t with haG
  set aE := fun i => ∫ t in B i, ∫ x, rowBandEnergyDefectGen (X i) (y i) t x ∂ν i t with haE
  set aP := fun i => ∫ t in B i, ∫ x, rowBandPairingDefectGen (X i) (y i) t x ∂ν i t with haP
  have hthr : ∀ e : ℝ, 0 < e → ∀ᶠ i in atTop,
      δ i ≤ almostRadialThreshold (Module.finrank ℝ E) A e := fun e he0 =>
    hrows.tolerance_tendsto.eventually
      (ge_mem_nhds (almostRadialThreshold_spec (Module.finrank ℝ E) A he0).1)
  have hH : Tendsto aH atTop (𝓝 0) :=
    tendsto_zero_of_eventually_le_small (fun i => setIntegral_nonneg measurableSet_Icc
      fun t _ => integral_nonneg fun x => normSq0S_nonneg _ _ _ _) fun e he0 he =>
      (hthr e he0).mono fun i hi => (hrows.ageBand_radial_clausesGen hself he0 he hi).1
  have hE : Tendsto aE atTop (𝓝 0) :=
    tendsto_zero_of_eventually_le_small (fun i => setIntegral_nonneg measurableSet_Icc
      fun t _ => integral_nonneg fun x => abs_nonneg _) fun e he0 he =>
      (hthr e he0).mono fun i hi => (hrows.ageBand_radial_clausesGen hself he0 he hi).2
  have hG : Tendsto aG atTop (𝓝 0) := by
    refine squeeze_zero (fun i => setIntegral_nonneg measurableSet_Icc fun t _ =>
      integral_nonneg fun x => Finset.sum_nonneg fun j _ => abs_nonneg _)
      (fun i => hrows.ageBand_gramDefect_leGen i) ?_
    simpa using hrows.tolerance_tendsto.const_mul (k : ℝ)
  have hP : Tendsto aP atTop (𝓝 0) := hpair hdim A X δ y hrows htime hself
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  -- the band bound for each `b > 0`
  have hband : ∀ b : ℝ, 0 < b → ∀ i,
      ∫ t in B i, rowSliceDriftDefectGen m (X i) (y i) t ≤
        n * aH i / (4 * b) + b + 2 * aG i + aE i + aP i := by
    intro b hb i
    have hHc := hrows.continuousOn_hessDefectGen i
    have hGc := hrows.continuousOn_gramDefectGen i
    have hEc := hrows.continuousOn_energyDefectGen i
    have hPc := hrows.continuousOn_pairingDefectGen i
    have hslice : ∀ t ∈ B i, rowSliceDriftDefectGen m (X i) (y i) t ≤
        n * (∫ x, rowBandHessDefectGen (X i) (y i) t x ∂ν i t) / (4 * b) + b +
          2 * (∫ x, rowBandGramDefectGen (X i) (y i) t x ∂ν i t) +
          (∫ x, rowBandEnergyDefectGen (X i) (y i) t x ∂ν i t) +
          ∫ x, rowBandPairingDefectGen (X i) (y i) t x ∂ν i t := by
      intro t ht
      have := hrows.ageBand_prob i ht
      have iH := hrows.ageBand_slice_integrable i _ hHc ht
      have iG := hrows.ageBand_slice_integrable i _ hGc ht
      have iE := hrows.ageBand_slice_integrable i _ hEc ht
      have iP := hrows.ageBand_slice_integrable i _ hPc ht
      have iD := hrows.ageBand_slice_integrable i
        (fun t x => |rowBandDriftIntegrandGen (X i) (y i) m t x|)
        (hrows.continuousOn_driftIntegrandGen_abs i m) ht
      have i1 : Integrable (fun x => n * rowBandHessDefectGen (X i) (y i) t x / (4 * b))
          (ν i t) := (iH.const_mul _).div_const _
      have i2 : Integrable (fun x => n * rowBandHessDefectGen (X i) (y i) t x / (4 * b) + b)
          (ν i t) := i1.add (integrable_const b)
      have i3 : Integrable (fun x => n * rowBandHessDefectGen (X i) (y i) t x / (4 * b) + b +
          2 * rowBandGramDefectGen (X i) (y i) t x) (ν i t) := i2.add (iG.const_mul 2)
      have i4 : Integrable (fun x => n * rowBandHessDefectGen (X i) (y i) t x / (4 * b) + b +
          2 * rowBandGramDefectGen (X i) (y i) t x + rowBandEnergyDefectGen (X i) (y i) t x)
          (ν i t) := i3.add iE
      have i5 : Integrable (fun x => n * rowBandHessDefectGen (X i) (y i) t x / (4 * b) + b +
          2 * rowBandGramDefectGen (X i) (y i) t x + rowBandEnergyDefectGen (X i) (y i) t x +
          rowBandPairingDefectGen (X i) (y i) t x) (ν i t) := i4.add iP
      have hmono : rowSliceDriftDefectGen m (X i) (y i) t ≤ ∫ x,
          (n * rowBandHessDefectGen (X i) (y i) t x / (4 * b) + b +
            2 * rowBandGramDefectGen (X i) (y i) t x +
            rowBandEnergyDefectGen (X i) (y i) t x + rowBandPairingDefectGen (X i) (y i) t x)
            ∂ν i t := by
        refine integral_mono iD i5 fun x => (hpt hdim A X δ y hrows i t ht x).trans ?_
        have h2 := sqrt_mul_sqrt_le_div_add hn0 (normSq0S_nonneg _ _ _ _) hb
          (H := rowBandHessDefectGen (X i) (y i) t x)
        linarith
      refine hmono.trans_eq ?_
      rw [integral_add i4 iP, integral_add i3 iE, integral_add i2 (iG.const_mul 2),
        integral_add i1 (integrable_const b), integral_div, integral_const_mul,
        integral_const_mul, integral_const, probReal_univ, one_smul]
    have hiH := hrows.ageBand_integrableOn i _ hHc
    have hiG := hrows.ageBand_integrableOn i _ hGc
    have hiE := hrows.ageBand_integrableOn i _ hEc
    have hiP := hrows.ageBand_integrableOn i _ hPc
    have j0 : IntegrableOn (fun _ : ℝ => b) (B i) := continuous_const.integrableOn_Icc
    have j1 : IntegrableOn
        (fun t => n * (∫ x, rowBandHessDefectGen (X i) (y i) t x ∂ν i t) / (4 * b))
        (B i) := (hiH.const_mul _).div_const _
    have j2 : IntegrableOn
        (fun t => n * (∫ x, rowBandHessDefectGen (X i) (y i) t x ∂ν i t) / (4 * b) + b)
        (B i) := j1.add j0
    have j3 : IntegrableOn
        (fun t => n * (∫ x, rowBandHessDefectGen (X i) (y i) t x ∂ν i t) / (4 * b) + b +
        2 * (∫ x, rowBandGramDefectGen (X i) (y i) t x ∂ν i t)) (B i) :=
      j2.add (hiG.const_mul 2)
    have j4 : IntegrableOn
        (fun t => n * (∫ x, rowBandHessDefectGen (X i) (y i) t x ∂ν i t) / (4 * b) + b +
        2 * (∫ x, rowBandGramDefectGen (X i) (y i) t x ∂ν i t) +
        (∫ x, rowBandEnergyDefectGen (X i) (y i) t x ∂ν i t)) (B i) := j3.add hiE
    have j5 : IntegrableOn
        (fun t => n * (∫ x, rowBandHessDefectGen (X i) (y i) t x ∂ν i t) / (4 * b) + b +
        2 * (∫ x, rowBandGramDefectGen (X i) (y i) t x ∂ν i t) +
        (∫ x, rowBandEnergyDefectGen (X i) (y i) t x ∂ν i t) +
        ∫ x, rowBandPairingDefectGen (X i) (y i) t x ∂ν i t) (B i) := j4.add hiP
    calc ∫ t in B i, rowSliceDriftDefectGen m (X i) (y i) t
        ≤ ∫ t in B i, (n * (∫ x, rowBandHessDefectGen (X i) (y i) t x ∂ν i t) / (4 * b) + b +
          2 * (∫ x, rowBandGramDefectGen (X i) (y i) t x ∂ν i t) +
          (∫ x, rowBandEnergyDefectGen (X i) (y i) t x ∂ν i t) +
          ∫ x, rowBandPairingDefectGen (X i) (y i) t x ∂ν i t) :=
        setIntegral_mono_on (hDint i) j5 measurableSet_Icc hslice
      _ = n * aH i / (4 * b) + b + 2 * aG i + aE i + aP i := by
        rw [integral_add j4 hiP, integral_add j3 hiE, integral_add j2 (hiG.const_mul 2),
          integral_add j1 j0, integral_div,
          integral_const_mul, integral_const_mul, setIntegral_const,
          Real.volume_real_Icc_of_le (by linarith)]
        simp only [smul_eq_mul, haH, haG, haE, haP]
        ring
  refine tendsto_zero_of_eventually_le_small (fun i => setIntegral_nonneg measurableSet_Icc
    fun t _ => integral_nonneg fun x => abs_nonneg _) fun e he0 _ => ?_
  have hS : Tendsto (fun i => n * aH i / (4 * (e / 2)) + 2 * aG i + aE i + aP i) atTop
      (𝓝 0) := by
    have := ((((hH.const_mul (n : ℝ)).div_const (4 * (e / 2))).add (hG.const_mul 2)).add
      hE).add hP
    simpa using this
  filter_upwards [hS.eventually (ge_mem_nhds (half_pos he0))] with i hi
  have := hband (e / 2) (half_pos he0) i
  linarith

end RicciFlow.Bamler.Structure

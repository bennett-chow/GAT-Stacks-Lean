/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceRadialDefectsAveragedProof
import RicciFlow.Geometry.Operator.Hessian.SplittingTrace

/-! # The two children of the time-averaged drift defect

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Prop_construction_almost_radial` (lines 4034–4130).

* `rowSliceDriftPointwise` proves `RowSliceDriftPointwiseLevelTwoStatement`: the gradient
  identity `∇q = 4τ∇f - 2Σ yⱼ∇yⱼ` (`almostRadialPotential_gradient`) and the trace bound
  `(Δq - 2(4 - Σ|∇yⱼ|²))² ≤ 4 |∇²q - 2(g - Σ dyⱼ ⊗ dyⱼ)|²`
  (`laplacian_splitting_defect_sq_le`), with `τ ≥ 1`.
* `rowSlicePairingMoment_of_child` proves `RowSlicePairingMomentAveragedLevelTwoStatement`
  over the weighted moment bound `RowSlicePairingWeightedMomentBoundStatement`
  (`eq_yi_nabq_naby`, lines 4100–4112): `|y| ≤ b⁻¹ + b y²`, clause `Pq` at `α = 0`.
* `rowSlicePairingWeightedMomentBound` proves that bound from
  `yⱼ²|⟨∇q, ∇yⱼ⟩| ≤ ¼ yⱼ⁴ + ¼ |∇q|⁴ + ½ yⱼ²|∇yⱼ|²`, the Gaussian fourth moment
  (`eq_yi_2m_bound`), the fourth moment of `∇q` (`eq_nabq2_bound_C`) and the
  coordinate-gradient energy, so `rowSlicePairingMoment` and `rowSliceDriftDefectAveraged`
  hold unconditionally.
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

/-! ## The pointwise drift bound -/

/-- The real algebra of the pointwise drift bound. -/
theorem drift_real_bound {Lap P0 N q τ y0 y1 S0 S1 n0 n1 H : ℝ} (hτ : 1 ≤ τ) (hH : 0 ≤ H)
    (hN : N = 4 * τ * P0 - 2 * (y0 * S0 + y1 * S1))
    (hL : (Lap - 2 * (4 - (n0 + n1))) ^ 2 ≤ 4 * H) :
    |Lap - P0 - 4 + q / τ| ≤
      2 * Real.sqrt H + 2 * (|n0 - 1| + |n1 - 1|) + |N - 4 * q| +
        (|y0| * |S0| + |y1| * |S1|) := by
  have hτ0 : 0 < τ := by linarith
  have hP0 : P0 = (N + 2 * (y0 * S0 + y1 * S1)) / (4 * τ) := by
    field_simp
    linarith
  have key : Lap - P0 - 4 + q / τ = (Lap - 2 * (4 - (n0 + n1))) + 2 * (1 - n0) +
      2 * (1 - n1) - (N - 4 * q) / (4 * τ) - (y0 * S0 + y1 * S1) / (2 * τ) := by
    rw [hP0]
    field_simp
    ring
  have h1 : |Lap - 2 * (4 - (n0 + n1))| ≤ 2 * Real.sqrt H := by
    have hsq : (Lap - 2 * (4 - (n0 + n1))) ^ 2 ≤ (2 * Real.sqrt H) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hH]
      linarith
    have := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt H)] at this
  have h2 : |(N - 4 * q) / (4 * τ)| ≤ |N - 4 * q| := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * τ)]
    exact div_le_self (abs_nonneg _) (by linarith)
  have h3 : |(y0 * S0 + y1 * S1) / (2 * τ)| ≤ |y0| * |S0| + |y1| * |S1| := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * τ)]
    refine (div_le_self (abs_nonneg _) (by linarith)).trans ?_
    rw [← abs_mul, ← abs_mul]
    exact abs_add_le _ _
  rw [key]
  have a1 := abs_le.mp h1
  have a2 := abs_le.mp h2
  have a3 := abs_le.mp h3
  have b0 := abs_le.mp (le_refl |n0 - 1|)
  have b1 := abs_le.mp (le_refl |n1 - 1|)
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, b0.1, b0.2, b1.1, b1.2]

omit [FiniteDimensional ℝ E] in
/-- A slice of a jointly smooth function on `U ×ˢ univ` is smooth. -/
theorem contMDiff_slice_of_contMDiffOn {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    {F : ℝ → M → ℝ} {U : Set ℝ}
    (h : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry F) (U ×ˢ univ))
    {t : ℝ} (ht : t ∈ U) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (F t) :=
  h.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) fun _ => ⟨ht, mem_univ _⟩

/-- **`RowSliceDriftPointwiseLevelTwoStatement`.** -/
theorem rowSliceDriftPointwise : RowSliceDriftPointwiseLevelTwoStatement.{u} E := by
  intro hdim A X δ y hrows i t ht x
  have htk := hrows.ageBand_subset_kernel i ht
  have hyt : ∀ j, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (y i j t) := fun j =>
    contMDiff_slice_of_contMDiffOn (hrows.ageBand_coord i j) ht
  have hqt := contMDiff_slice_of_contMDiffOn (hrows.ageBand_potential i) ht
  have hgrad := almostRadialPotential_gradient (X i).isKernel le_rfl htk hyt 1
    (X i).data.basepoint x
  have hL := laplacian_splitting_defect_sq_le ((X i).data.S.base.metric t) hqt
    (fun j => y i j t) 2 x
  rw [hdim] at hL
  simp only [Fin.sum_univ_two, Nat.cast_ofNat] at hL hgrad
  set g := (X i).data.S.base.metric t with hg
  set q := almostRadialPotential (X i).data.S.base.metric (X i).kernel (X i).time 1
    (X i).data.basepoint (y i) t with hq
  set f := kernelPotential (X i).data.S.base.metric (X i).kernel t (X i).time
    (X i).data.basepoint with hf
  have hN : g.inner x (gradientFun g q x) (gradientFun g q x) =
      4 * ((X i).time - t) * g.inner x (gradientFun g f x) (gradientFun g q x) -
        2 * (y i 0 t x * g.inner x (gradientFun g q x) (gradientFun g (y i 0 t) x) +
          y i 1 t x * g.inner x (gradientFun g q x) (gradientFun g (y i 1 t) x)) := by
    have h := congrArg (fun v => g.inner x v (gradientFun g q x)) hgrad
    simp only [map_sub, map_smul, map_add, sub_apply, smul_apply, add_apply,
      smul_eq_mul] at h
    rw [h, g.symm x (gradientFun g (y i 0 t) x), g.symm x (gradientFun g (y i 1 t) x)]
  have hτ : 1 ≤ (X i).time - t := by linarith [ht.2]
  unfold rowBandDriftIntegrand rowBandHessDefect rowBandGramDefect rowBandGramEntry
    rowBandEnergyDefect rowBandPairingDefect
  simp only [Fin.sum_univ_two]
  exact drift_real_bound hτ (normSq0S_nonneg _ _ _ _) hN hL

/-! ## The pairing moment over the weighted moment bound -/

/-- One pairing `|⟨∇q, ∇yⱼ⟩|`. -/
def rowBandPairingAbs (X : ClosedUnitRicciSource.{u} E) (y : Fin 2 → ℝ → X.data.M → ℝ)
    (j : Fin 2) (t : ℝ) (x : X.data.M) : ℝ :=
  |(X.data.S.base.metric t).inner x
    (gradientFun (X.data.S.base.metric t)
      (almostRadialPotential X.data.S.base.metric X.kernel X.time 1 X.data.basepoint y t) x)
    (gradientFun (X.data.S.base.metric t) (y j t) x)|

/-- The unweighted pairing `Σⱼ |⟨∇q, ∇yⱼ⟩|`. -/
def rowBandPairingAbsSum (X : ClosedUnitRicciSource.{u} E) (y : Fin 2 → ℝ → X.data.M → ℝ)
    (t : ℝ) (x : X.data.M) : ℝ :=
  ∑ j : Fin 2, rowBandPairingAbs X y j t x

/-- The square-weighted pairing `Σⱼ yⱼ² |⟨∇q, ∇yⱼ⟩|`. -/
def rowBandPairingWeight (X : ClosedUnitRicciSource.{u} E) (y : Fin 2 → ℝ → X.data.M → ℝ)
    (t : ℝ) (x : X.data.M) : ℝ :=
  ∑ j : Fin 2, y j t x ^ 2 * rowBandPairingAbs X y j t x

/-- **The weighted pairing moment is bounded** (Bamler III, `RF-30-arxiv-2.tex`,
`eq_yi_nabq_naby`, lines 4100–4112, the second factor). Along `(2, δᵢ, 1)`-split, static and
selfsimilar rows, `∫_{T-2}^{T-1} ∫ Σⱼ yⱼ² |⟨∇q, ∇yⱼ⟩| dν_t dt` is eventually bounded.

Why it is true. `yⱼ²|⟨∇q, ∇yⱼ⟩| ≤ ½ yⱼ²|∇q|² + ½ yⱼ²|∇yⱼ|² ≤ ¼ yⱼ⁴ + ¼ |∇q|⁴ + ½ yⱼ²|∇yⱼ|²`.
The three terms are bounded on the band `[T - 2, T - 1/2]` by the Gaussian fourth moment
(`eq_yi_2m_bound`), the fourth moment of `∇q` (`eq_nabq2_bound_C`, `p = 4`) and the
coordinate-gradient energy, once `δᵢ` is below a fixed threshold. -/
def RowSlicePairingWeightedMomentBoundStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ), SplitStaticRows 2 A X δ y →
  (∀ i, (X i).time = 0) →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  ∃ C : ℝ, ∀ᶠ i in atTop, (∫ t in Icc ((X i).time - 2) ((X i).time - 1),
      ∫ x, rowBandPairingWeight (X i) (y i) t x
        ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (X i).data.basepoint t) ≤ C

section Pairing
variable {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E} {δ : ℕ → ℝ}
  {y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ}

theorem SplitStaticRows.continuousOn_pairingAbs (hrows : SplitStaticRows 2 A X δ y) (i : ℕ)
    (j : Fin 2) :
    ContinuousOn (Function.uncurry (rowBandPairingAbs (X i) (y i) j))
      (Icc ((X i).time - 2) ((X i).time - 1) ×ˢ univ) :=
  (gradient_pairing_continuousOn_family _ (hrows.ageBand_metric i) _ (y i j)
    (hrows.ageBand_potential i) (hrows.ageBand_coord i j)).abs

theorem SplitStaticRows.continuousOn_pairingAbsSum (hrows : SplitStaticRows 2 A X δ y)
    (i : ℕ) :
    ContinuousOn (Function.uncurry (rowBandPairingAbsSum (X i) (y i)))
      (Icc ((X i).time - 2) ((X i).time - 1) ×ˢ univ) := by
  change ContinuousOn (fun z : ℝ × (X i).data.M =>
    ∑ j : Fin 2, rowBandPairingAbs (X i) (y i) j z.1 z.2) _
  exact continuousOn_finsetSum _ fun j _ => hrows.continuousOn_pairingAbs i j

theorem SplitStaticRows.continuousOn_pairingWeight (hrows : SplitStaticRows 2 A X δ y)
    (i : ℕ) :
    ContinuousOn (Function.uncurry (rowBandPairingWeight (X i) (y i)))
      (Icc ((X i).time - 2) ((X i).time - 1) ×ˢ univ) := by
  change ContinuousOn (fun z : ℝ × (X i).data.M =>
    ∑ j : Fin 2, y i j z.1 z.2 ^ 2 * rowBandPairingAbs (X i) (y i) j z.1 z.2) _
  exact continuousOn_finsetSum _ fun j _ =>
    ((hrows.ageBand_coord i j).continuousOn.pow 2).mul (hrows.continuousOn_pairingAbs i j)

/-- Clause `Pq` at `α = 0`, `r = 1`, `Y = A`, restricted to the age band. -/
theorem SplitStaticRows.ageBand_pairing_clause [NeZero (Module.finrank ℝ E)]
    (hrows : SplitStaticRows 2 A X δ y)
    (hself : ∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
      (X i).data.basepoint) {e : ℝ} (he0 : 0 < e) (he : e ≤ 1 / 2) {i : ℕ}
    (hsm : δ i ≤ almostRadialThreshold (Module.finrank ℝ E) A e) :
    (∫ t in Icc ((X i).time - 2) ((X i).time - 1), ∫ x, rowBandPairingAbsSum (X i) (y i) t x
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
  obtain ⟨-, -, hPi, -, -, -, hPb, -, -, -⟩ := hR
  simp only [zero_mul, Real.exp_zero, one_mul, inv_one, one_pow, Fin.sum_univ_two] at hPi hPb
  have hc := hrows.continuousOn_pairingAbs i
  have hsplit : (∫ t in Icc ((X i).time - 2) ((X i).time - 1),
      ∫ x, rowBandPairingAbsSum (X i) (y i) t x
        ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (X i).data.basepoint t) =
      (∫ t in Icc ((X i).time - 2) ((X i).time - 1), ∫ x, rowBandPairingAbs (X i) (y i) 0 t x
        ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (X i).data.basepoint t) +
      ∫ t in Icc ((X i).time - 2) ((X i).time - 1), ∫ x, rowBandPairingAbs (X i) (y i) 1 t x
        ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (X i).data.basepoint t := by
    rw [← integral_add (hrows.ageBand_integrableOn i _ (hc 0))
      (hrows.ageBand_integrableOn i _ (hc 1))]
    refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    simp only [rowBandPairingAbsSum, Fin.sum_univ_two]
    exact integral_add (hrows.ageBand_slice_integrable i _ (hc 0) ht)
      (hrows.ageBand_slice_integrable i _ (hc 1) ht)
  rw [hsplit]
  refine le_trans (add_le_add (ageBand_integral_le he0 he
    (fun t => integral_nonneg fun x => abs_nonneg _) (hPi 0))
    (ageBand_integral_le he0 he (fun t => integral_nonneg fun x => abs_nonneg _) (hPi 1))) ?_
  exact hPb

/-- `|y| P ≤ P / b + b y² P` for `P ≥ 0`, `b > 0`. -/
theorem abs_mul_le_div_add_mul_sq {y P b : ℝ} (hP : 0 ≤ P) (hb : 0 < b) :
    |y| * P ≤ P / b + b * (y ^ 2 * P) := by
  have hy : |y| ≤ 1 / b + b * y ^ 2 := by
    have h1 := sq_nonneg (b * |y| - 1)
    have h2 : (b * |y| - 1) ^ 2 = b ^ 2 * y ^ 2 - 2 * (b * |y|) + 1 := by
      rw [← sq_abs y]; ring
    have h3 : 0 ≤ b * |y| := mul_nonneg hb.le (abs_nonneg y)
    rw [div_add' _ _ _ hb.ne', le_div_iff₀ hb]
    nlinarith
  calc |y| * P ≤ (1 / b + b * y ^ 2) * P := mul_le_mul_of_nonneg_right hy hP
    _ = P / b + b * (y ^ 2 * P) := by ring

end Pairing

/-- **`RowSlicePairingMomentAveragedLevelTwoStatement` over the weighted moment bound.**
Slicewise `Σ |yⱼ| Pⱼ ≤ b⁻¹ Σ Pⱼ + b Σ yⱼ² Pⱼ`; clause `Pq` makes the first band integral small
and the child bounds the second. -/
theorem rowSlicePairingMoment_of_child
    (hw : RowSlicePairingWeightedMomentBoundStatement.{u} E) :
    RowSlicePairingMomentAveragedLevelTwoStatement.{u} E := by
  intro hdim A X δ y hrows htime hself
  have : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; norm_num⟩
  obtain ⟨C, hC⟩ := hw hdim A X δ y hrows htime hself
  set ν := fun i t => conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
    (X i).data.basepoint t with hν
  set B := fun i => Icc ((X i).time - 2) ((X i).time - 1) with hB
  set a0 := fun i => ∫ t in B i, ∫ x, rowBandPairingAbsSum (X i) (y i) t x ∂ν i t with ha0
  set aW := fun i => ∫ t in B i, ∫ x, rowBandPairingWeight (X i) (y i) t x ∂ν i t with haW
  have h0 : Tendsto a0 atTop (𝓝 0) :=
    tendsto_zero_of_eventually_le_small (fun i => setIntegral_nonneg measurableSet_Icc
      fun t _ => integral_nonneg fun x => Finset.sum_nonneg fun j _ => abs_nonneg _)
      fun e he0 he => (hrows.tolerance_tendsto.eventually
        (ge_mem_nhds (almostRadialThreshold_spec (Module.finrank ℝ E) A he0).1)).mono
        fun i hi => hrows.ageBand_pairing_clause hself he0 he hi
  have hband : ∀ b : ℝ, 0 < b → ∀ i,
      ∫ t in B i, ∫ x, rowBandPairingDefect (X i) (y i) t x ∂ν i t ≤ a0 i / b + b * aW i := by
    intro b hb i
    have hSc := hrows.continuousOn_pairingAbsSum i
    have hWc := hrows.continuousOn_pairingWeight i
    have hPc := hrows.continuousOn_pairingDefect i
    have hslice : ∀ t ∈ B i, ∫ x, rowBandPairingDefect (X i) (y i) t x ∂ν i t ≤
        (∫ x, rowBandPairingAbsSum (X i) (y i) t x ∂ν i t) / b +
          b * ∫ x, rowBandPairingWeight (X i) (y i) t x ∂ν i t := by
      intro t ht
      have iS := hrows.ageBand_slice_integrable i _ hSc ht
      have iW := hrows.ageBand_slice_integrable i _ hWc ht
      have iP := hrows.ageBand_slice_integrable i _ hPc ht
      have i1 : Integrable (fun x => rowBandPairingAbsSum (X i) (y i) t x / b +
          b * rowBandPairingWeight (X i) (y i) t x) (ν i t) :=
        (iS.div_const b).add (iW.const_mul b)
      refine (integral_mono iP i1 fun x => ?_).trans_eq ?_
      · simp only [rowBandPairingDefect, rowBandPairingAbsSum, rowBandPairingWeight,
          Fin.sum_univ_two]
        have e0 := abs_mul_le_div_add_mul_sq (y := y i 0 t x) (abs_nonneg
          (rowBandPairingAbs (X i) (y i) 0 t x)) hb
        have e1 := abs_mul_le_div_add_mul_sq (y := y i 1 t x) (abs_nonneg
          (rowBandPairingAbs (X i) (y i) 1 t x)) hb
        simp only [rowBandPairingAbs, abs_abs] at e0 e1 ⊢
        have : ∀ a c : ℝ, (a + c) / b = a / b + c / b := fun a c => add_div a c b
        rw [this]
        nlinarith [e0, e1]
      · rw [integral_add (iS.div_const b) (iW.const_mul b), integral_div, integral_const_mul]
    have j1 : IntegrableOn (fun t => (∫ x, rowBandPairingAbsSum (X i) (y i) t x ∂ν i t) / b)
        (B i) := (hrows.ageBand_integrableOn i _ hSc).div_const b
    have j2 : IntegrableOn (fun t => b * ∫ x, rowBandPairingWeight (X i) (y i) t x ∂ν i t)
        (B i) := (hrows.ageBand_integrableOn i _ hWc).const_mul b
    calc ∫ t in B i, ∫ x, rowBandPairingDefect (X i) (y i) t x ∂ν i t
        ≤ ∫ t in B i, ((∫ x, rowBandPairingAbsSum (X i) (y i) t x ∂ν i t) / b +
          b * ∫ x, rowBandPairingWeight (X i) (y i) t x ∂ν i t) :=
        setIntegral_mono_on (hrows.ageBand_integrableOn i _ hPc) (j1.add j2)
          measurableSet_Icc hslice
      _ = a0 i / b + b * aW i := by
        rw [integral_add j1 j2, integral_div, integral_const_mul]
  have hC' : 0 < |C| + 1 := by positivity
  refine tendsto_zero_of_eventually_le_small (fun i => setIntegral_nonneg measurableSet_Icc
    fun t _ => integral_nonneg fun x => Finset.sum_nonneg fun j _ =>
      mul_nonneg (abs_nonneg _) (abs_nonneg _)) fun e he0 _ => ?_
  set b := e / (2 * (|C| + 1)) with hbdef
  have hb : 0 < b := by positivity
  have hbC : b * C ≤ e / 2 := by
    have : b * C ≤ b * (|C| + 1) := mul_le_mul_of_nonneg_left
      ((le_abs_self C).trans (by linarith)) hb.le
    refine this.trans_eq ?_
    rw [hbdef]
    field_simp
  have h0b : Tendsto (fun i => a0 i / b) atTop (𝓝 0) := by simpa using h0.div_const b
  filter_upwards [hC, h0b.eventually (ge_mem_nhds (half_pos he0))] with i hi hi0
  have h := hband b hb i
  have hW : b * aW i ≤ b * C := mul_le_mul_of_nonneg_left hi hb.le
  linarith

/-! ## The weighted moment bound -/

/-- The coordinate fourth moment integrand `Σⱼ yⱼ⁴`. -/
def rowBandCoordFourth (X : ClosedUnitRicciSource.{u} E) (y : Fin 2 → ℝ → X.data.M → ℝ)
    (t : ℝ) (x : X.data.M) : ℝ :=
  ∑ j : Fin 2, y j t x ^ 4

/-- The fourth moment integrand `|∇q|⁴` of the almost-radial potential. -/
def rowBandGradFourth (X : ClosedUnitRicciSource.{u} E) (y : Fin 2 → ℝ → X.data.M → ℝ)
    (t : ℝ) (x : X.data.M) : ℝ :=
  normGradSqFun (X.data.S.base.metric t)
    (almostRadialPotential X.data.S.base.metric X.kernel X.time 1 X.data.basepoint y t) x ^ 2

/-- The coordinate-gradient energy integrand `(Σᵢ |∇yᵢ|²)(Σⱼ yⱼ²)`. -/
def rowBandCoordEnergy (X : ClosedUnitRicciSource.{u} E) (y : Fin 2 → ℝ → X.data.M → ℝ)
    (t : ℝ) (x : X.data.M) : ℝ :=
  (∑ i : Fin 2, normGradSqFun (X.data.S.base.metric t) (y i t) x) * ∑ j : Fin 2, y j t x ^ 2

omit [FiniteDimensional ℝ E] in
/-- `|g(u, v)| ≤ (g(u, u) + g(v, v)) / 2`. -/
theorem abs_metric_inner_le_half {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M)
    (v w : TangentSpace 𝓘(ℝ, E) x) :
    |g.inner x v w| ≤ (g.inner x v v + g.inner x w w) / 2 := by
  have hn : ∀ z : TangentSpace 𝓘(ℝ, E) x, 0 ≤ g.inner x z z := fun z => by
    by_cases h : z = 0
    · simp [h]
    · exact (g.pos x z h).le
  have h1 := hn (v - w)
  have h2 := hn (v + w)
  simp only [map_sub, map_add, sub_apply, add_apply] at h1 h2
  rw [g.symm x w v] at h1 h2
  rw [abs_le]
  constructor <;> linarith

/-- Pointwise, `Σⱼ yⱼ² |⟨∇q, ∇yⱼ⟩| ≤ ¼ Σⱼ yⱼ⁴ + ½ |∇q|⁴ + ½ (Σᵢ |∇yᵢ|²)(Σⱼ yⱼ²)`. -/
theorem rowBandPairingWeight_le (X : ClosedUnitRicciSource.{u} E)
    (y : Fin 2 → ℝ → X.data.M → ℝ) (t : ℝ) (x : X.data.M) :
    rowBandPairingWeight X y t x ≤ rowBandCoordFourth X y t x / 4 +
      rowBandGradFourth X y t x / 2 + rowBandCoordEnergy X y t x / 2 := by
  set g := X.data.S.base.metric t
  set q := almostRadialPotential X.data.S.base.metric X.kernel X.time 1 X.data.basepoint y t
  have c0 : |g.inner x (gradientFun g q x) (gradientFun g (y 0 t) x)| ≤
      (normGradSqFun g q x + normGradSqFun g (y 0 t) x) / 2 :=
    abs_metric_inner_le_half g x _ _
  have c1 : |g.inner x (gradientFun g q x) (gradientFun g (y 1 t) x)| ≤
      (normGradSqFun g q x + normGradSqFun g (y 1 t) x) / 2 :=
    abs_metric_inner_le_half g x _ _
  have hn0 := normGradSqFun_nonneg g (y 0 t) x
  have hn1 := normGradSqFun_nonneg g (y 1 t) x
  simp only [rowBandPairingWeight, rowBandPairingAbs, rowBandCoordFourth, rowBandGradFourth,
    rowBandCoordEnergy, Fin.sum_univ_two]
  nlinarith [mul_le_mul_of_nonneg_left c0 (sq_nonneg (y 0 t x)),
    mul_le_mul_of_nonneg_left c1 (sq_nonneg (y 1 t x)),
    sq_nonneg (y 0 t x ^ 2 - normGradSqFun g q x), sq_nonneg (y 1 t x ^ 2 - normGradSqFun g q x),
    mul_nonneg (sq_nonneg (y 0 t x)) hn1, mul_nonneg (sq_nonneg (y 1 t x)) hn0]

/-- `ageBand_integral_le` with integrability on the closed band. -/
theorem ageBand_integral_le_of_Icc {T e : ℝ} {F : ℝ → ℝ} (he0 : 0 < e) (he : e ≤ 1 / 2)
    (hF0 : ∀ t, 0 ≤ F t)
    (hi : IntegrableOn F (Icc (splittingStart T e 1) (splittingEnd T e 1))) :
    ∫ t in Icc (T - 2) (T - 1), F t ≤
      ∫ t in (splittingStart T e 1)..(splittingEnd T e 1), F t := by
  have h2 : (2 : ℝ) ≤ e⁻¹ := by
    have := one_div_le_one_div_of_le he0 he
    simpa using this
  have hsd : splittingStart T e 1 ≤ splittingEnd T e 1 := by
    simp only [splittingStart, splittingEnd, one_pow, mul_one]; linarith
  exact ageBand_integral_le he0 he hF0 (by rwa [uIcc_of_le hsd])

section Moment
variable {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E} {δ : ℕ → ℝ}
  {y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ}

theorem SplitStaticRows.continuousOn_coordFourth (hrows : SplitStaticRows 2 A X δ y)
    (i : ℕ) :
    ContinuousOn (Function.uncurry (rowBandCoordFourth (X i) (y i)))
      (Icc ((X i).time - 2) ((X i).time - 1) ×ˢ univ) := by
  change ContinuousOn (fun z : ℝ × (X i).data.M => ∑ j : Fin 2, y i j z.1 z.2 ^ 4) _
  exact continuousOn_finsetSum _ fun j _ => (hrows.ageBand_coord i j).continuousOn.pow 4

theorem SplitStaticRows.continuousOn_gradFourth (hrows : SplitStaticRows 2 A X δ y)
    (i : ℕ) :
    ContinuousOn (Function.uncurry (rowBandGradFourth (X i) (y i)))
      (Icc ((X i).time - 2) ((X i).time - 1) ×ˢ univ) :=
  (gradient_norm_sq_continuousOn_family _ (hrows.ageBand_metric i) _
    (hrows.ageBand_potential i)).pow 2

theorem SplitStaticRows.continuousOn_coordEnergy (hrows : SplitStaticRows 2 A X δ y)
    (i : ℕ) :
    ContinuousOn (Function.uncurry (rowBandCoordEnergy (X i) (y i)))
      (Icc ((X i).time - 2) ((X i).time - 1) ×ˢ univ) := by
  change ContinuousOn (fun z : ℝ × (X i).data.M =>
    (∑ j : Fin 2, normGradSqFun ((X i).data.S.base.metric z.1) (y i j z.1) z.2) *
      ∑ j : Fin 2, y i j z.1 z.2 ^ 2) _
  exact (continuousOn_finsetSum _ fun j _ => gradient_norm_sq_continuousOn_family _
    (hrows.ageBand_metric i) (y i j) (hrows.ageBand_coord i j)).mul
    (continuousOn_finsetSum _ fun j _ => (hrows.ageBand_coord i j).continuousOn.pow 2)

theorem SplitStaticRows.flow_regular (hrows : SplitStaticRows 2 A X δ y) (i : ℕ) :
    Ioo (splittingStart (X i).time (δ i) 1) (X i).time ⊆ (X i).domain.regular :=
  fun _ hs => hrows.regular i ⟨(hrows.kernel_start i).trans hs.1.le, hs.2.le⟩

theorem SplitStaticRows.band_carrier (hrows : SplitStaticRows 2 A X δ y) (i : ℕ) :
    Icc (splittingStart (X i).time (δ i) 1) (splittingEnd (X i).time (δ i) 1) ⊆
      (X i).domain.carrier := fun s hs =>
  (X i).domain.regular_subset (hrows.regular i ⟨(hrows.kernel_start i).trans hs.1,
    hs.2.trans (by
      simp only [splittingEnd, one_pow, mul_one]
      linarith [hrows.tolerance_pos i])⟩)

/-- The coordinate fourth moment on the age band is at most `98`. -/
theorem SplitStaticRows.ageBand_coordFourth_le (hrows : SplitStaticRows 2 A X δ y) {i : ℕ}
    (hsm : δ i ≤ strongSplittingGaussianThreshold (1 / 4)) :
    (∫ t in Icc ((X i).time - 2) ((X i).time - 1), ∫ x, rowBandCoordFourth (X i) (y i) t x
        ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (X i).data.basepoint t) ≤ 98 := by
  have hc := hrows.continuousOn_coordFourth i
  have hslice : ∀ t ∈ Icc ((X i).time - 2) ((X i).time - 1),
      ∫ x, rowBandCoordFourth (X i) (y i) t x
        ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (X i).data.basepoint t ≤ 98 := by
    intro t ht
    have hy4 : ∀ j : Fin 2, ContinuousOn (Function.uncurry (fun s x => y i j s x ^ 4))
        (Icc ((X i).time - 2) ((X i).time - 1) ×ˢ univ) := fun j =>
      (hrows.ageBand_coord i j).continuousOn.pow 4
    have hbound : ∀ j : Fin 2, ∫ x, y i j t x ^ 4
        ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (X i).data.basepoint t ≤ 49 := by
      intro j
      have hG := (hrows.split i).gaussian_even_moment_error_small (X i).data.isSolution
        (X i).isKernel (hrows.locallySmooth i) (hrows.kernel_start i) le_rfl
        (hrows.flow_regular i) (hrows.band_carrier i) (hrows.tolerance_pos i)
        (by norm_num : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1) one_pos hsm (m := 2) (by norm_num)
        (t := t) (by
          simp only [splittingStart, splittingEnd, one_pow, mul_one]
          constructor <;> norm_num <;> linarith [ht.1, ht.2]) j
      norm_num [Nat.factorial] at hG
      have h1 := (abs_le.mp hG).2
      have hτ1 : 1 ≤ (X i).time - t := by linarith [ht.2]
      have hτ2 : (X i).time - t ≤ 2 := by linarith [ht.1]
      nlinarith
    simp only [rowBandCoordFourth, Fin.sum_univ_two]
    rw [integral_add (hrows.ageBand_slice_integrable i _ (hy4 0) ht)
      (hrows.ageBand_slice_integrable i _ (hy4 1) ht)]
    linarith [hbound 0, hbound 1]
  calc _ ≤ ∫ t in Icc ((X i).time - 2) ((X i).time - 1), (98 : ℝ) :=
        setIntegral_mono_on (hrows.ageBand_integrableOn i _ hc)
          continuous_const.integrableOn_Icc measurableSet_Icc hslice
    _ = 98 := by
        rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith)]
        norm_num

/-- The fourth moment of `∇q` on the age band is bounded, for `δᵢ ≤ 1/128`. -/
theorem SplitStaticRows.ageBand_gradFourth_le (hrows : SplitStaticRows 2 A X δ y)
    (hdim : Module.finrank ℝ E = 4)
    (hself : ∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
      (X i).data.basepoint) {i : ℕ} (hsm : δ i ≤ 1 / 128) :
    (∫ t in Icc ((X i).time - 2) ((X i).time - 1), ∫ x, rowBandGradFourth (X i) (y i) t x
        ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (X i).data.basepoint t) ≤ 54001664 := by
  have h4 := (hrows.split i).almostRadial_gradient_fourth_integrable_and_le (hself i)
    (hrows.static i) (X i).data.isSolution (X i).isKernel (hrows.locallySmooth i)
    (hrows.kernel_start i) le_rfl (fun _ hs => hrows.regular i ⟨hs.1.le, hs.2.le⟩)
    (ε := 1 / 2) (by norm_num) (by norm_num; linarith)
  dsimp only at h4
  obtain ⟨hi4, hb4⟩ := h4
  refine (ageBand_integral_le_of_Icc (F := fun t => ∫ x, rowBandGradFourth (X i) (y i) t x
      ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
        (X i).data.basepoint t) (by norm_num) le_rfl
    (fun t => integral_nonneg fun x => sq_nonneg _) hi4).trans (hb4.trans ?_)
  rw [hdim]
  norm_num
  linarith [hrows.tolerance_pos i]

/-- The coordinate-gradient energy on the age band is at most `384`, for `δᵢ ≤ 1/32`. -/
theorem SplitStaticRows.ageBand_coordEnergy_le (hrows : SplitStaticRows 2 A X δ y) {i : ℕ}
    (hsm : δ i ≤ 1 / 32) :
    (∫ t in Icc ((X i).time - 2) ((X i).time - 1), ∫ x, rowBandCoordEnergy (X i) (y i) t x
        ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (X i).data.basepoint t) ≤ 384 := by
  have hW := (hrows.split i).coordinate_gradient_sum_energy_integrable_and_le
    (X i).data.isSolution (X i).isKernel (hrows.locallySmooth i) (hrows.kernel_start i) le_rfl
    (hrows.flow_regular i) (hrows.band_carrier i) (hrows.tolerance_pos i)
    (ε := 1 / 2) (by norm_num) one_pos (by norm_num; linarith)
  dsimp only at hW
  obtain ⟨hiW, hbW⟩ := hW
  refine (ageBand_integral_le_of_Icc (F := fun t => ∫ x, rowBandCoordEnergy (X i) (y i) t x
      ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
        (X i).data.basepoint t) (by norm_num) le_rfl
    (fun t => integral_nonneg fun x => mul_nonneg
      (Finset.sum_nonneg fun j _ => normGradSqFun_nonneg _ _ _)
      (Finset.sum_nonneg fun j _ => sq_nonneg _)) hiW).trans (hbW.trans ?_)
  norm_num

end Moment

/-- **`RowSlicePairingWeightedMomentBoundStatement`**: the pointwise bound
`rowBandPairingWeight_le` and the three band moment bounds. -/
theorem rowSlicePairingWeightedMomentBound :
    RowSlicePairingWeightedMomentBoundStatement.{u} E := by
  intro hdim A X δ y hrows _htime hself
  have hthr := (strongSplittingGaussianThreshold_spec (by norm_num : (0 : ℝ) < 1 / 4)).1
  have hc : (0 : ℝ) < min (strongSplittingGaussianThreshold (1 / 4)) (1 / 128) :=
    lt_min hthr (by norm_num)
  refine ⟨98 / 4 + 54001664 / 2 + 384 / 2, ?_⟩
  filter_upwards [hrows.tolerance_tendsto.eventually (ge_mem_nhds hc)] with i hi
  have h128 : δ i ≤ 1 / 128 := hi.trans (min_le_right _ _)
  have hG := hrows.ageBand_coordFourth_le (hi.trans (min_le_left _ _))
  have hF := hrows.ageBand_gradFourth_le hdim hself h128
  have hW := hrows.ageBand_coordEnergy_le (i := i) (by linarith)
  set ν := fun t => conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
    (X i).data.basepoint t with hν
  set B := Icc ((X i).time - 2) ((X i).time - 1) with hB
  have cG := hrows.continuousOn_coordFourth i
  have cF := hrows.continuousOn_gradFourth i
  have cW := hrows.continuousOn_coordEnergy i
  have cP := hrows.continuousOn_pairingWeight i
  have j1 : IntegrableOn (fun t => (∫ x, rowBandCoordFourth (X i) (y i) t x ∂ν t) / 4) B :=
    (hrows.ageBand_integrableOn i _ cG).div_const 4
  have j2 : IntegrableOn (fun t => (∫ x, rowBandGradFourth (X i) (y i) t x ∂ν t) / 2) B :=
    (hrows.ageBand_integrableOn i _ cF).div_const 2
  have j3 : IntegrableOn (fun t => (∫ x, rowBandCoordEnergy (X i) (y i) t x ∂ν t) / 2) B :=
    (hrows.ageBand_integrableOn i _ cW).div_const 2
  have j12 : IntegrableOn (fun t => (∫ x, rowBandCoordFourth (X i) (y i) t x ∂ν t) / 4 +
      (∫ x, rowBandGradFourth (X i) (y i) t x ∂ν t) / 2) B := j1.add j2
  have j123 : IntegrableOn (fun t => (∫ x, rowBandCoordFourth (X i) (y i) t x ∂ν t) / 4 +
      (∫ x, rowBandGradFourth (X i) (y i) t x ∂ν t) / 2 +
      (∫ x, rowBandCoordEnergy (X i) (y i) t x ∂ν t) / 2) B := j12.add j3
  have hslice : ∀ t ∈ B, ∫ x, rowBandPairingWeight (X i) (y i) t x ∂ν t ≤
      (∫ x, rowBandCoordFourth (X i) (y i) t x ∂ν t) / 4 +
        (∫ x, rowBandGradFourth (X i) (y i) t x ∂ν t) / 2 +
        (∫ x, rowBandCoordEnergy (X i) (y i) t x ∂ν t) / 2 := by
    intro t ht
    have iG := (hrows.ageBand_slice_integrable i _ cG ht).div_const 4
    have iF := (hrows.ageBand_slice_integrable i _ cF ht).div_const 2
    have iW := (hrows.ageBand_slice_integrable i _ cW ht).div_const 2
    have iGF : Integrable (fun x => rowBandCoordFourth (X i) (y i) t x / 4 +
        rowBandGradFourth (X i) (y i) t x / 2) (ν t) := iG.add iF
    have iGFW : Integrable (fun x => rowBandCoordFourth (X i) (y i) t x / 4 +
        rowBandGradFourth (X i) (y i) t x / 2 + rowBandCoordEnergy (X i) (y i) t x / 2)
        (ν t) := iGF.add iW
    refine (integral_mono (hrows.ageBand_slice_integrable i _ cP ht) iGFW
      fun x => rowBandPairingWeight_le (X i) (y i) t x).trans_eq ?_
    rw [integral_add iGF iW, integral_add iG iF, integral_div, integral_div,
      integral_div]
  calc ∫ t in B, ∫ x, rowBandPairingWeight (X i) (y i) t x ∂ν t
      ≤ ∫ t in B, ((∫ x, rowBandCoordFourth (X i) (y i) t x ∂ν t) / 4 +
        (∫ x, rowBandGradFourth (X i) (y i) t x ∂ν t) / 2 +
        (∫ x, rowBandCoordEnergy (X i) (y i) t x ∂ν t) / 2) :=
      setIntegral_mono_on (hrows.ageBand_integrableOn i _ cP) j123 measurableSet_Icc hslice
    _ = (∫ t in B, ∫ x, rowBandCoordFourth (X i) (y i) t x ∂ν t) / 4 +
        (∫ t in B, ∫ x, rowBandGradFourth (X i) (y i) t x ∂ν t) / 2 +
        (∫ t in B, ∫ x, rowBandCoordEnergy (X i) (y i) t x ∂ν t) / 2 := by
      rw [integral_add j12 j3, integral_add j1 j2, integral_div, integral_div,
        integral_div]
    _ ≤ 98 / 4 + 54001664 / 2 + 384 / 2 := by linarith

/-- **`RowSlicePairingMomentAveragedLevelTwoStatement`**, unconditionally. -/
theorem rowSlicePairingMoment : RowSlicePairingMomentAveragedLevelTwoStatement.{u} E :=
  rowSlicePairingMoment_of_child rowSlicePairingWeightedMomentBound

/-- **`RowSliceDriftDefectAveragedLevelTwoStatement`**, unconditionally. -/
theorem rowSliceDriftDefectAveraged : RowSliceDriftDefectAveragedLevelTwoStatement.{u} E :=
  rowSliceDriftDefectAveraged_of_children rowSliceDriftPointwise rowSlicePairingMoment

end RicciFlow.Bamler.Structure

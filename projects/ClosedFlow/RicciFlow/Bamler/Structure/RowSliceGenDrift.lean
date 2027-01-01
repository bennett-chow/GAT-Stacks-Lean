/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceGenBand
import RicciFlow.Geometry.Operator.Hessian.SplittingTrace
import RicciFlow.Bamler.Structure.AlmostRadialGradientFourth
import RicciFlow.Bamler.Structure.StrongSplittingGaussianMoments
import RicciFlow.Bamler.Structure.StrongSplittingCoordinateGradientEnergy

/-! # The drift children in dimension `n` (import-clean)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Prop_construction_almost_radial` (lines 4034–4130).

* `rowSliceDriftPointwiseGen'` proves `RowSliceDriftPointwiseLevelTwoStatementGen'`: the
  gradient identity `∇q = 4τ∇f - 2Σ yⱼ∇yⱼ` (`almostRadialPotential_gradient`) and the trace
  bound `(Δq - 2(n - Σ|∇yⱼ|²))² ≤ n |∇²q - 2(g - Σ dyⱼ ⊗ dyⱼ)|²`
  (`laplacian_splitting_defect_sq_le`), with `τ ≥ 1`.
* `rowSlicePairingMomentAveragedGen'` proves `RowSlicePairingMomentAveragedLevelTwoStatementGen'`
  (`eq_yi_nabq_naby`, lines 4100–4112): `|y| ≤ b⁻¹ + b y²`, clause `Pq` at `α = 0`, and the
  weighted bound `yⱼ²|⟨∇q, ∇yⱼ⟩| ≤ ¼ yⱼ⁴ + ¼ |∇q|⁴ + ½ yⱼ²|∇yⱼ|²` with the Gaussian fourth
  moment (`eq_yi_2m_bound`), the fourth moment of `∇q` (`eq_nabq2_bound_C`) and the
  coordinate-gradient energy.
* The averaged defect statements are assembled from these in `RowSliceGenSmallTailProof`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Transport
open DifferentialGeometry.Tensor0SBundle RicciFlow.Geometry.Operator RicciFlow.Analysis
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

/-- The real algebra of the pointwise drift bound in dimension `n` with `k` coordinates. -/
theorem drift_real_boundGn {Lap P0 N q τ H nn kk Sn Sg Gs Ps : ℝ} (hτ : 1 ≤ τ) (hnn : 0 ≤ nn)
    (hN : N = 4 * τ * P0 - 2 * Sg)
    (hL : (Lap - 2 * (nn - Sn)) ^ 2 ≤ nn * H) (hG : |Sn - kk| ≤ Gs) (hP : |Sg| ≤ Ps) :
    |Lap - P0 - 2 * (nn - kk) + q / τ| ≤
      Real.sqrt nn * Real.sqrt H + 2 * Gs + |N - 4 * q| + Ps := by
  have hτ0 : 0 < τ := by linarith
  have hP0 : P0 = (N + 2 * Sg) / (4 * τ) := by
    field_simp
    linarith
  have key : Lap - P0 - 2 * (nn - kk) + q / τ = (Lap - 2 * (nn - Sn)) - 2 * (Sn - kk) -
      (N - 4 * q) / (4 * τ) - Sg / (2 * τ) := by
    rw [hP0]
    field_simp
    ring
  have h1 : |Lap - 2 * (nn - Sn)| ≤ Real.sqrt nn * Real.sqrt H := by
    rw [← Real.sqrt_mul hnn]
    exact Real.abs_le_sqrt hL
  have h2 : |(N - 4 * q) / (4 * τ)| ≤ |N - 4 * q| := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * τ)]
    exact div_le_self (abs_nonneg _) (by linarith)
  have h3 : |Sg / (2 * τ)| ≤ Ps := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * τ)]
    exact (div_le_self (abs_nonneg _) (by linarith)).trans hP
  rw [key]
  have a1 := abs_le.mp h1
  have a2 := abs_le.mp h2
  have a3 := abs_le.mp h3
  have a4 := abs_le.mp hG
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]

/-- **`RowSliceDriftPointwiseLevelTwoStatementGen'`.** -/
theorem rowSliceDriftPointwiseGen' {n k : ℕ} :
    RowSliceDriftPointwiseLevelTwoStatementGen'.{u} E n k := by
  intro hdim A X δ y hrows i t ht x
  have htk := hrows.ageBand_subset_kernelGn i ht
  have hyt : ∀ j, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (y i j t) := fun j =>
    contMDiff_slice_of_contMDiffOnGn (hrows.ageBand_coordGn i j) ht
  have hqt := contMDiff_slice_of_contMDiffOnGn (hrows.ageBand_potentialGn i) ht
  have hgrad := almostRadialPotential_gradient (X i).isKernel le_rfl htk hyt 1
    (X i).data.basepoint x
  have hL := laplacian_splitting_defect_sq_le ((X i).data.S.base.metric t) hqt
    (fun j => y i j t) 2 x
  rw [hdim] at hL
  set g := (X i).data.S.base.metric t with hg
  set q := almostRadialPotential (X i).data.S.base.metric (X i).kernel (X i).time 1
    (X i).data.basepoint (y i) t with hq
  set f := kernelPotential (X i).data.S.base.metric (X i).kernel t (X i).time
    (X i).data.basepoint with hf
  have hN : g.inner x (gradientFun g q x) (gradientFun g q x) =
      4 * ((X i).time - t) * g.inner x (gradientFun g f x) (gradientFun g q x) -
        2 * ∑ j : Fin k, y i j t x * g.inner x (gradientFun g q x)
          (gradientFun g (y i j t) x) := by
    have h := congrArg (fun v => g.inner x v (gradientFun g q x)) hgrad
    simp only [map_sub, map_smul, map_sum, sub_apply,
      smul_apply, FunLike.coe_sum, Finset.sum_apply,
      smul_eq_mul] at h
    rw [h]
    congr 2
    exact Finset.sum_congr rfl fun j _ => by rw [g.symm x (gradientFun g (y i j t) x)]
  have hτ : 1 ≤ (X i).time - t := by linarith [ht.2]
  have hG : |∑ j : Fin k, normGradSqFun g (y i j t) x - (k : ℝ)| ≤
      rowBandGramDefectGen (X i) (y i) t x := by
    have he : ∑ j : Fin k, normGradSqFun g (y i j t) x - (k : ℝ) =
        ∑ j : Fin k, (normGradSqFun g (y i j t) x - 1) := by
      rw [Finset.sum_sub_distrib]
      simp
    rw [he]
    exact Finset.abs_sum_le_sum_abs _ _
  have hP : |∑ j : Fin k, y i j t x * g.inner x (gradientFun g q x)
      (gradientFun g (y i j t) x)| ≤ rowBandPairingDefectGen (X i) (y i) t x := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
    unfold rowBandPairingDefectGen
    exact Finset.sum_congr rfl fun j _ => abs_mul _ _
  have hmain := drift_real_boundGn (q := q x) hτ (Nat.cast_nonneg n)
    hN hL hG hP
  unfold rowBandDriftIntegrandGen rowBandEnergyDefectGen radialDimGen
  exact hmain

/-! ## The pairing moment -/

section PairingDefs
variable (X : ClosedUnitRicciSource.{u} E) {k : ℕ} (y : Fin k → ℝ → X.data.M → ℝ)

/-- One pairing `|⟨∇q, ∇yⱼ⟩|`. -/
def rowBandPairingAbsGn (j : Fin k) (t : ℝ) (x : X.data.M) : ℝ :=
  |(X.data.S.base.metric t).inner x
    (gradientFun (X.data.S.base.metric t)
      (almostRadialPotential X.data.S.base.metric X.kernel X.time 1 X.data.basepoint y t) x)
    (gradientFun (X.data.S.base.metric t) (y j t) x)|

/-- The square-weighted pairing `Σⱼ yⱼ² |⟨∇q, ∇yⱼ⟩|`. -/
def rowBandPairingWeightGn (t : ℝ) (x : X.data.M) : ℝ :=
  ∑ j : Fin k, y j t x ^ 2 * rowBandPairingAbsGn X y j t x

/-- The coordinate fourth moment integrand `Σⱼ yⱼ⁴`. -/
def rowBandCoordFourthGn (t : ℝ) (x : X.data.M) : ℝ :=
  ∑ j : Fin k, y j t x ^ 4

/-- The fourth moment integrand `|∇q|⁴` of the almost-radial potential. -/
def rowBandGradFourthGn (t : ℝ) (x : X.data.M) : ℝ :=
  normGradSqFun (X.data.S.base.metric t)
    (almostRadialPotential X.data.S.base.metric X.kernel X.time 1 X.data.basepoint y t) x ^ 2

/-- The coordinate-gradient energy integrand `(Σᵢ |∇yᵢ|²)(Σⱼ yⱼ²)`. -/
def rowBandCoordEnergyGn (t : ℝ) (x : X.data.M) : ℝ :=
  (∑ i : Fin k, normGradSqFun (X.data.S.base.metric t) (y i t) x) * ∑ j : Fin k, y j t x ^ 2

end PairingDefs

omit [FiniteDimensional ℝ E] in
/-- `|g(u, v)| ≤ (g(u, u) + g(v, v)) / 2`. -/
theorem abs_metric_inner_le_halfGn {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M)
    (v w : TangentSpace 𝓘(ℝ, E) x) :
    |g.inner x v w| ≤ (g.inner x v v + g.inner x w w) / 2 := by
  have hn : ∀ z : TangentSpace 𝓘(ℝ, E) x, 0 ≤ g.inner x z z := fun z => by
    by_cases h : z = 0
    · simp [h]
    · exact (g.pos x z h).le
  have h1 := hn (v - w)
  have h2 := hn (v + w)
  simp only [map_sub, map_add, sub_apply,
    add_apply] at h1 h2
  rw [g.symm x w v] at h1 h2
  rw [abs_le]
  constructor <;> linarith

/-- Pointwise, `Σⱼ yⱼ² |⟨∇q, ∇yⱼ⟩| ≤ ¼ Σⱼ yⱼ⁴ + (k/4) |∇q|⁴ + ½ (Σᵢ |∇yᵢ|²)(Σⱼ yⱼ²)`. -/
theorem rowBandPairingWeightGn_le (X : ClosedUnitRicciSource.{u} E) {k : ℕ}
    (y : Fin k → ℝ → X.data.M → ℝ) (t : ℝ) (x : X.data.M) :
    rowBandPairingWeightGn X y t x ≤ rowBandCoordFourthGn X y t x / 4 +
      (k : ℝ) / 4 * rowBandGradFourthGn X y t x + rowBandCoordEnergyGn X y t x / 2 := by
  set g := X.data.S.base.metric t
  set q := almostRadialPotential X.data.S.base.metric X.kernel X.time 1 X.data.basepoint y t
  set Nq := normGradSqFun g q x
  have hj : ∀ j : Fin k, y j t x ^ 2 * rowBandPairingAbsGn X y j t x ≤
      y j t x ^ 4 / 4 + Nq ^ 2 / 4 + normGradSqFun g (y j t) x * y j t x ^ 2 / 2 := by
    intro j
    have c := abs_metric_inner_le_halfGn g x (gradientFun g q x) (gradientFun g (y j t) x)
    have hn := normGradSqFun_nonneg g (y j t) x
    have c' : rowBandPairingAbsGn X y j t x ≤ (Nq + normGradSqFun g (y j t) x) / 2 := c
    nlinarith [mul_le_mul_of_nonneg_left c' (sq_nonneg (y j t x)),
      sq_nonneg (y j t x ^ 2 - Nq)]
  have hE : ∑ j : Fin k, normGradSqFun g (y j t) x * y j t x ^ 2 ≤
      rowBandCoordEnergyGn X y t x := by
    unfold rowBandCoordEnergyGn
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact Finset.single_le_sum (f := fun i => normGradSqFun g (y i t) x)
      (fun i _ => normGradSqFun_nonneg g (y i t) x) (Finset.mem_univ j)
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hj j
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div,
    ← Finset.sum_div, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    at hsum
  unfold rowBandPairingWeightGn
  unfold rowBandCoordFourthGn rowBandGradFourthGn
  have : (k : ℝ) * Nq ^ 2 / 4 = (k : ℝ) / 4 * Nq ^ 2 := by ring
  linarith

section Pairing
variable {k : ℕ} {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E} {δ : ℕ → ℝ}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ}

theorem SplitStaticRows.continuousOn_pairingAbsGn (hrows : SplitStaticRows k A X δ y)
    (i : ℕ) (j : Fin k) :
    ContinuousOn (Function.uncurry (rowBandPairingAbsGn (X i) (y i) j))
      (Icc ((X i).time - 2) ((X i).time - 1) ×ˢ univ) :=
  (gradient_pairing_continuousOn_family _ (hrows.ageBand_metricGn i) _ (y i j)
    (hrows.ageBand_potentialGn i) (hrows.ageBand_coordGn i j)).abs

theorem SplitStaticRows.continuousOn_pairingWeightGn (hrows : SplitStaticRows k A X δ y)
    (i : ℕ) :
    ContinuousOn (Function.uncurry (rowBandPairingWeightGn (X i) (y i)))
      (Icc ((X i).time - 2) ((X i).time - 1) ×ˢ univ) := by
  change ContinuousOn (fun z : ℝ × (X i).data.M =>
    ∑ j : Fin k, y i j z.1 z.2 ^ 2 * rowBandPairingAbsGn (X i) (y i) j z.1 z.2) _
  exact continuousOn_finsetSum _ fun j _ =>
    ((hrows.ageBand_coordGn i j).continuousOn.pow 2).mul (hrows.continuousOn_pairingAbsGn i j)

theorem SplitStaticRows.continuousOn_coordFourthGn (hrows : SplitStaticRows k A X δ y)
    (i : ℕ) :
    ContinuousOn (Function.uncurry (rowBandCoordFourthGn (X i) (y i)))
      (Icc ((X i).time - 2) ((X i).time - 1) ×ˢ univ) := by
  change ContinuousOn (fun z : ℝ × (X i).data.M => ∑ j : Fin k, y i j z.1 z.2 ^ 4) _
  exact continuousOn_finsetSum _ fun j _ => (hrows.ageBand_coordGn i j).continuousOn.pow 4

theorem SplitStaticRows.continuousOn_gradFourthGn (hrows : SplitStaticRows k A X δ y)
    (i : ℕ) :
    ContinuousOn (Function.uncurry (rowBandGradFourthGn (X i) (y i)))
      (Icc ((X i).time - 2) ((X i).time - 1) ×ˢ univ) :=
  (gradient_norm_sq_continuousOn_family _ (hrows.ageBand_metricGn i) _
    (hrows.ageBand_potentialGn i)).pow 2

theorem SplitStaticRows.continuousOn_coordEnergyGn (hrows : SplitStaticRows k A X δ y)
    (i : ℕ) :
    ContinuousOn (Function.uncurry (rowBandCoordEnergyGn (X i) (y i)))
      (Icc ((X i).time - 2) ((X i).time - 1) ×ˢ univ) := by
  change ContinuousOn (fun z : ℝ × (X i).data.M =>
    (∑ j : Fin k, normGradSqFun ((X i).data.S.base.metric z.1) (y i j z.1) z.2) *
      ∑ j : Fin k, y i j z.1 z.2 ^ 2) _
  exact (continuousOn_finsetSum _ fun j _ => gradient_norm_sq_continuousOn_family _
    (hrows.ageBand_metricGn i) (y i j) (hrows.ageBand_coordGn i j)).mul
    (continuousOn_finsetSum _ fun j _ => (hrows.ageBand_coordGn i j).continuousOn.pow 2)

/-- Clause `Pq` at `α = 0`, `r = 1`, `Y = A`, on the age band. -/
theorem SplitStaticRows.ageBand_pairing_clauseGn [NeZero (Module.finrank ℝ E)]
    (hrows : SplitStaticRows k A X δ y)
    (hself : ∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
      (X i).data.basepoint) {e : ℝ} (he0 : 0 < e) (he : e ≤ 1 / 2) {i : ℕ}
    (hsm : δ i ≤ almostRadialThreshold (Module.finrank ℝ E) A e) :
    (∑ j : Fin k, ∫ t in Icc ((X i).time - 2) ((X i).time - 1),
      ∫ x, rowBandPairingAbsGn (X i) (y i) j t x
        ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (X i).data.basepoint t) ≤ e := by
  have hanchor : -A ≤ pointedNashEntropy (X i).data.S.base.metric (X i).kernel
      ((X i).time - 1 ^ 2) (X i).time (X i).data.basepoint := by
    rw [one_pow]; exact hrows.entropy i
  have hR := (hrows.split i).almostRadial_homogeneous_estimates (hself i) (hrows.static i)
    (X i).data.isSolution (X i).isKernel (hrows.locallySmoothGn i) (hrows.kernel_start i) le_rfl
    (fun s hs => hrows.regular i ⟨hs.1.le, hs.2.le⟩) he0 hsm (α := 0)
    ⟨le_rfl, by positivity⟩ hanchor
  dsimp only at hR
  obtain ⟨-, -, hPi, -, -, -, hPb, -, -, -⟩ := hR
  simp only [zero_mul, Real.exp_zero, one_mul, inv_one, one_pow] at hPi hPb
  refine le_trans (Finset.sum_le_sum fun j _ => ageBand_integral_leGn he0 he
    (fun t => integral_nonneg fun x => abs_nonneg _) (hPi j)) hPb

/-- The coordinate fourth moment on the age band is at most `49 k`. -/
theorem SplitStaticRows.ageBand_coordFourth_leGn (hrows : SplitStaticRows k A X δ y)
    {i : ℕ} (hsm : δ i ≤ strongSplittingGaussianThreshold (1 / 4)) :
    (∫ t in Icc ((X i).time - 2) ((X i).time - 1), ∫ x, rowBandCoordFourthGn (X i) (y i) t x
        ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (X i).data.basepoint t) ≤ 49 * k := by
  have hy4 : ∀ j : Fin k, ContinuousOn (Function.uncurry (fun s x => y i j s x ^ 4))
      (Icc ((X i).time - 2) ((X i).time - 1) ×ˢ univ) := fun j =>
    (hrows.ageBand_coordGn i j).continuousOn.pow 4
  have hflow : Ioo (splittingStart (X i).time (δ i) 1) (X i).time ⊆ (X i).domain.regular :=
    fun _ hs => hrows.regular i ⟨(hrows.kernel_start i).trans hs.1.le, hs.2.le⟩
  have hcarrier : Icc (splittingStart (X i).time (δ i) 1) (splittingEnd (X i).time (δ i) 1) ⊆
      (X i).domain.carrier := fun s hs =>
    (X i).domain.regular_subset (hrows.regular i ⟨(hrows.kernel_start i).trans hs.1,
      hs.2.trans (by
        simp only [splittingEnd, one_pow, mul_one]
        linarith [hrows.tolerance_pos i])⟩)
  have hj : ∀ j : Fin k, (∫ t in Icc ((X i).time - 2) ((X i).time - 1), ∫ x, y i j t x ^ 4
      ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
        (X i).data.basepoint t) ≤ 49 := by
    intro j
    have hslice : ∀ t ∈ Icc ((X i).time - 2) ((X i).time - 1), ∫ x, y i j t x ^ 4
        ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (X i).data.basepoint t ≤ 49 := by
      intro t ht
      have hG := (hrows.split i).gaussian_even_moment_error_small (X i).data.isSolution
        (X i).isKernel (hrows.locallySmoothGn i) (hrows.kernel_start i) le_rfl
        hflow hcarrier (hrows.tolerance_pos i)
        (by norm_num : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1) one_pos hsm (m := 2) (by norm_num)
        (t := t) (by
          simp only [splittingStart, splittingEnd, one_pow, mul_one]
          constructor <;> norm_num <;> linarith [ht.1, ht.2]) j
      norm_num [Nat.factorial] at hG
      have h1 := (abs_le.mp hG).2
      have hτ1 : 1 ≤ (X i).time - t := by linarith [ht.2]
      have hτ2 : (X i).time - t ≤ 2 := by linarith [ht.1]
      nlinarith
    calc _ ≤ ∫ t in Icc ((X i).time - 2) ((X i).time - 1), (49 : ℝ) :=
          setIntegral_mono_on (hrows.ageBand_integrableOnGn i _ (hy4 j))
            continuous_const.integrableOn_Icc measurableSet_Icc hslice
      _ = 49 := by
          rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith)]
          norm_num
  have h := hrows.ageBand_integral_sumGn i Finset.univ (fun j t x => y i j t x ^ 4) hy4
  unfold rowBandCoordFourthGn
  rw [h]
  calc _ ≤ ∑ _j : Fin k, (49 : ℝ) := Finset.sum_le_sum fun j _ => hj j
    _ = 49 * k := by simp [mul_comm]

/-- The constant of the fourth moment of `∇q` on the age band. -/
def gradFourthConstGn (n k : ℕ) : ℝ := 8192 * ((n : ℝ) + 4) * (1 + 4 * n) + 3211264 * (k : ℝ) ^ 4

/-- The fourth moment of `∇q` on the age band is bounded, for `δᵢ ≤ 1/128`. -/
theorem SplitStaticRows.ageBand_gradFourth_leGn {n : ℕ} (hrows : SplitStaticRows k A X δ y)
    (hdim : Module.finrank ℝ E = n)
    (hself : ∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
      (X i).data.basepoint) {i : ℕ} (hsm : δ i ≤ 1 / 128) :
    (∫ t in Icc ((X i).time - 2) ((X i).time - 1), ∫ x, rowBandGradFourthGn (X i) (y i) t x
        ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (X i).data.basepoint t) ≤ gradFourthConstGn n k := by
  have h4 := (hrows.split i).almostRadial_gradient_fourth_integrable_and_le (hself i)
    (hrows.static i) (X i).data.isSolution (X i).isKernel (hrows.locallySmoothGn i)
    (hrows.kernel_start i) le_rfl (fun _ hs => hrows.regular i ⟨hs.1.le, hs.2.le⟩)
    (ε := 1 / 2) (by norm_num) (by norm_num; linarith)
  dsimp only at h4
  obtain ⟨hi4, hb4⟩ := h4
  refine (ageBand_integral_le_of_IccGn (F := fun t => ∫ x, rowBandGradFourthGn (X i) (y i) t x
      ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
        (X i).data.basepoint t) (by norm_num) le_rfl
    (fun t => integral_nonneg fun x => sq_nonneg _) hi4).trans (hb4.trans ?_)
  rw [hdim]
  have hδ0 := (hrows.tolerance_pos i).le
  have he : (8192 * ((n : ℝ) + 4) * (4 * δ i / (1 / 2) ^ 3 + 4 * δ i / (1 / 2) ^ 4 +
      (n : ℝ) / (2 * (1 / 2) ^ 3)) + 401408 * (k : ℝ) ^ 4 / (1 / 2) ^ 3) * 1 ^ 6 =
      8192 * ((n : ℝ) + 4) * (96 * δ i + 4 * n) + 3211264 * (k : ℝ) ^ 4 := by ring
  rw [he]
  unfold gradFourthConstGn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h96 : 96 * δ i + 4 * n ≤ 1 + 4 * n := by linarith
  have := mul_le_mul_of_nonneg_left h96 (by positivity : (0 : ℝ) ≤ 8192 * ((n : ℝ) + 4))
  linarith

/-- The coordinate-gradient energy on the age band is at most `96 k²`, for `δᵢ ≤ 1/32`. -/
theorem SplitStaticRows.ageBand_coordEnergy_leGn (hrows : SplitStaticRows k A X δ y) {i : ℕ}
    (hsm : δ i ≤ 1 / 32) :
    (∫ t in Icc ((X i).time - 2) ((X i).time - 1), ∫ x, rowBandCoordEnergyGn (X i) (y i) t x
        ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (X i).data.basepoint t) ≤ 96 * (k : ℝ) ^ 2 := by
  have hflow : Ioo (splittingStart (X i).time (δ i) 1) (X i).time ⊆ (X i).domain.regular :=
    fun _ hs => hrows.regular i ⟨(hrows.kernel_start i).trans hs.1.le, hs.2.le⟩
  have hcarrier : Icc (splittingStart (X i).time (δ i) 1) (splittingEnd (X i).time (δ i) 1) ⊆
      (X i).domain.carrier := fun s hs =>
    (X i).domain.regular_subset (hrows.regular i ⟨(hrows.kernel_start i).trans hs.1,
      hs.2.trans (by
        simp only [splittingEnd, one_pow, mul_one]
        linarith [hrows.tolerance_pos i])⟩)
  have hW := (hrows.split i).coordinate_gradient_sum_energy_integrable_and_le
    (X i).data.isSolution (X i).isKernel (hrows.locallySmoothGn i) (hrows.kernel_start i)
    le_rfl hflow hcarrier (hrows.tolerance_pos i)
    (ε := 1 / 2) (by norm_num) one_pos (by norm_num; linarith)
  dsimp only at hW
  obtain ⟨hiW, hbW⟩ := hW
  refine (ageBand_integral_le_of_IccGn
    (F := fun t => ∫ x, rowBandCoordEnergyGn (X i) (y i) t x
      ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
        (X i).data.basepoint t) (by norm_num) le_rfl
    (fun t => integral_nonneg fun x => mul_nonneg
      (Finset.sum_nonneg fun j _ => normGradSqFun_nonneg _ _ _)
      (Finset.sum_nonneg fun j _ => sq_nonneg _)) hiW).trans (hbW.trans (le_of_eq ?_))
  ring

end Pairing

/-- In dimension zero every gradient pairing vanishes. -/
theorem rowBandPairingDefectGen_eq_zero_of_finrank (hdim : Module.finrank ℝ E = 0)
    (X : ClosedUnitRicciSource.{u} E) {k : ℕ}
    (y : Fin k → ℝ → X.data.M → ℝ) (t : ℝ) (x : X.data.M) :
    rowBandPairingDefectGen X y t x = 0 := by
  have : Subsingleton E := Module.finrank_zero_iff.mp hdim
  unfold rowBandPairingDefectGen
  refine Finset.sum_eq_zero fun j _ => ?_
  have h0 : gradientFun (X.data.S.base.metric t)
      (almostRadialPotential X.data.S.base.metric X.kernel X.time 1 X.data.basepoint y t) x =
      0 := Subsingleton.elim (α := E) _ _
  rw [h0, map_zero, zero_apply, abs_zero, mul_zero]

/-- **`RowSlicePairingMomentAveragedLevelTwoStatementGen'`.** Slicewise
`Σ |yⱼ| Pⱼ ≤ b⁻¹ Σ Pⱼ + b Σ yⱼ² Pⱼ`; clause `Pq` makes the first band integral small and the
weighted moment is bounded by `49k/4 + (k/4) C(n, k) + 48 k²`. In dimension zero the
pairings vanish. -/
theorem rowSlicePairingMomentAveragedGen' {n k : ℕ} :
    RowSlicePairingMomentAveragedLevelTwoStatementGen'.{u} E n k := by
  intro hdim A X δ y hrows _htime hself
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have h0 : ∀ i, (∫ t in Icc ((X i).time - 2) ((X i).time - 1),
        ∫ x, rowBandPairingDefectGen (X i) (y i) t x
          ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
            (X i).data.basepoint t) = 0 := fun i => by
      simp only [rowBandPairingDefectGen_eq_zero_of_finrank hdim, integral_zero]
    simp only [h0]
    exact tendsto_const_nhds
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  set C : ℝ := 49 * k / 4 + (k : ℝ) / 4 * gradFourthConstGn n k + 96 * (k : ℝ) ^ 2 / 2
    with hCdef
  set ν := fun i t => conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
    (X i).data.basepoint t with hν
  set B := fun i => Icc ((X i).time - 2) ((X i).time - 1) with hB
  set S := fun i t x => ∑ j : Fin k, rowBandPairingAbsGn (X i) (y i) j t x with hS
  have hSc : ∀ i, ContinuousOn (Function.uncurry (S i)) (B i ×ˢ univ) := fun i => by
    change ContinuousOn (fun z : ℝ × (X i).data.M =>
      ∑ j : Fin k, rowBandPairingAbsGn (X i) (y i) j z.1 z.2) _
    exact continuousOn_finsetSum _ fun j _ => hrows.continuousOn_pairingAbsGn i j
  set a0 := fun i => ∫ t in B i, ∫ x, S i t x ∂ν i t with ha0
  set aW := fun i => ∫ t in B i, ∫ x, rowBandPairingWeightGn (X i) (y i) t x ∂ν i t with haW
  have h0 : Tendsto a0 atTop (𝓝 0) :=
    tendsto_zero_of_forall_small_eventually_le (fun i => setIntegral_nonneg measurableSet_Icc
      fun t _ => integral_nonneg fun x => Finset.sum_nonneg fun j _ => abs_nonneg _)
      fun e he0 he => (hrows.tolerance_tendsto.eventually
        (ge_mem_nhds (almostRadialThreshold_spec (Module.finrank ℝ E) A he0).1)).mono
        fun i hi => by
          have h := hrows.ageBand_integral_sumGn i Finset.univ
            (fun j t x => rowBandPairingAbsGn (X i) (y i) j t x)
            (hrows.continuousOn_pairingAbsGn i)
          change (∫ t in B i, ∫ x, S i t x ∂ν i t) ≤ e
          rw [hS, hB, hν]
          dsimp only
          rw [h]
          exact hrows.ageBand_pairing_clauseGn hself he0 he hi
  have hWb : ∀ᶠ i in atTop, aW i ≤ C := by
    have hthr := (strongSplittingGaussianThreshold_spec (by norm_num : (0 : ℝ) < 1 / 4)).1
    have hc : (0 : ℝ) < min (strongSplittingGaussianThreshold (1 / 4)) (1 / 128) :=
      lt_min hthr (by norm_num)
    filter_upwards [hrows.tolerance_tendsto.eventually (ge_mem_nhds hc)] with i hi
    have h128 : δ i ≤ 1 / 128 := hi.trans (min_le_right _ _)
    have hG := hrows.ageBand_coordFourth_leGn (hi.trans (min_le_left _ _))
    have hF := hrows.ageBand_gradFourth_leGn hdim hself h128
    have hW := hrows.ageBand_coordEnergy_leGn (i := i) (by linarith)
    have cG := hrows.continuousOn_coordFourthGn i
    have cF := hrows.continuousOn_gradFourthGn i
    have cW := hrows.continuousOn_coordEnergyGn i
    have cP := hrows.continuousOn_pairingWeightGn i
    have cG' : ContinuousOn (Function.uncurry fun t x =>
        rowBandCoordFourthGn (X i) (y i) t x / 4) (B i ×ˢ univ) := cG.div_const 4
    have cF' : ContinuousOn (Function.uncurry fun t x =>
        (k : ℝ) / 4 * rowBandGradFourthGn (X i) (y i) t x) (B i ×ˢ univ) :=
      continuousOn_const.mul cF
    have cW' : ContinuousOn (Function.uncurry fun t x =>
        rowBandCoordEnergyGn (X i) (y i) t x / 2) (B i ×ˢ univ) := cW.div_const 2
    have s1 := hrows.ageBand_integral_addGn i
      (fun t x => rowBandCoordFourthGn (X i) (y i) t x / 4 +
        (k : ℝ) / 4 * rowBandGradFourthGn (X i) (y i) t x)
      (fun t x => rowBandCoordEnergyGn (X i) (y i) t x / 2) (cG'.add cF') cW'
    have s2 := hrows.ageBand_integral_addGn i _ _ cG' cF'
    have cS : ContinuousOn (Function.uncurry fun t x =>
        rowBandCoordFourthGn (X i) (y i) t x / 4 +
        (k : ℝ) / 4 * rowBandGradFourthGn (X i) (y i) t x +
        rowBandCoordEnergyGn (X i) (y i) t x / 2) (B i ×ˢ univ) := (cG'.add cF').add cW'
    have hmono : aW i ≤ ∫ t in B i, ∫ x, (rowBandCoordFourthGn (X i) (y i) t x / 4 +
        (k : ℝ) / 4 * rowBandGradFourthGn (X i) (y i) t x +
        rowBandCoordEnergyGn (X i) (y i) t x / 2) ∂ν i t := by
      refine setIntegral_mono_on (hrows.ageBand_integrableOnGn i _ cP)
        (hrows.ageBand_integrableOnGn i _ cS) measurableSet_Icc
        fun t ht => ?_
      exact integral_mono (hrows.ageBand_slice_integrableGn i _ cP ht)
        (hrows.ageBand_slice_integrableGn i _ cS ht)
        fun x => rowBandPairingWeightGn_le (X i) (y i) t x
    refine hmono.trans ?_
    beta_reduce at s1 s2
    rw [s1, s2]
    simp only [integral_div, integral_const_mul]
    have hk0 : (0 : ℝ) ≤ (k : ℝ) / 4 := by positivity
    have := mul_le_mul_of_nonneg_left hF hk0
    rw [hCdef]
    linarith
  have hband : ∀ b : ℝ, 0 < b → ∀ i,
      ∫ t in B i, ∫ x, rowBandPairingDefectGen (X i) (y i) t x ∂ν i t ≤ a0 i / b + b * aW i := by
    intro b hb i
    have hWc := hrows.continuousOn_pairingWeightGn i
    have hPc := hrows.continuousOn_pairingDefectGn i
    have hslice : ∀ t ∈ B i, ∫ x, rowBandPairingDefectGen (X i) (y i) t x ∂ν i t ≤
        (∫ x, S i t x ∂ν i t) / b + b * ∫ x, rowBandPairingWeightGn (X i) (y i) t x ∂ν i t := by
      intro t ht
      have iS := hrows.ageBand_slice_integrableGn i _ (hSc i) ht
      have iW := hrows.ageBand_slice_integrableGn i _ hWc ht
      have iP := hrows.ageBand_slice_integrableGn i _ hPc ht
      have i1 : Integrable (fun x => S i t x / b +
          b * rowBandPairingWeightGn (X i) (y i) t x) (ν i t) :=
        (iS.div_const b).add (iW.const_mul b)
      refine (integral_mono iP i1 fun x => ?_).trans_eq ?_
      · simp only [rowBandPairingDefectGen, rowBandPairingWeightGn, hS, Finset.sum_div,
          Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        exact abs_mul_le_div_add_mul_sq_of_nonneg (abs_nonneg _) hb
      · rw [integral_add (iS.div_const b) (iW.const_mul b), integral_div, integral_const_mul]
    have j1 : IntegrableOn (fun t => (∫ x, S i t x ∂ν i t) / b) (B i) :=
      (hrows.ageBand_integrableOnGn i _ (hSc i)).div_const b
    have j2 : IntegrableOn (fun t => b * ∫ x, rowBandPairingWeightGn (X i) (y i) t x ∂ν i t)
        (B i) := (hrows.ageBand_integrableOnGn i _ hWc).const_mul b
    calc ∫ t in B i, ∫ x, rowBandPairingDefectGen (X i) (y i) t x ∂ν i t
        ≤ ∫ t in B i, ((∫ x, S i t x ∂ν i t) / b +
          b * ∫ x, rowBandPairingWeightGn (X i) (y i) t x ∂ν i t) :=
        setIntegral_mono_on (hrows.ageBand_integrableOnGn i _ hPc) (j1.add j2)
          measurableSet_Icc hslice
      _ = a0 i / b + b * aW i := by
        rw [integral_add j1 j2, integral_div, integral_const_mul]
  have hC' : 0 < |C| + 1 := by positivity
  refine tendsto_zero_of_forall_small_eventually_le (fun i => setIntegral_nonneg
    measurableSet_Icc fun t _ => integral_nonneg fun x => Finset.sum_nonneg fun j _ =>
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
  filter_upwards [hWb, h0b.eventually (ge_mem_nhds (half_pos he0))] with i hi hi0
  have h := hband b hb i
  have hW : b * aW i ≤ b * C := mul_le_mul_of_nonneg_left hi hb.le
  linarith

end RicciFlow.Bamler.Structure

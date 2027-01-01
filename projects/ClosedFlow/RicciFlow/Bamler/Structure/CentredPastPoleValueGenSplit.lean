/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastSliceHessianDecayGenProof
import RicciFlow.Bamler.Structure.CentredForwardHeatDefectGenProof
import RicciFlow.Bamler.Structure.CentredPastSliceJetBoundsGenProof
import RicciFlow.Bamler.Structure.CentredPastSliceGramGenProof

/-! # The pole value at the past slice in dimension `n` (child A2d), split

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`
(TeX lines 7128–7135), with `Lem_splitting_map_HE_control_beyond` (TeX line 6454). Job J96.

Target: child A2d of `CentredPastLinearCoordinatesGenSplit.lean` (job J64),
`CentredPastPoleValueStatementGen E n`. It is closed here
(`centredPastPoleValueGen_of_children`, port of `centredPastPoleValue_of_children`,
`CentredFlatCoreGramPoleProof.lean:342`) over two dimension-`n` statements about the Laplacian
of the centred coordinates `Y = B (y - y(pᵢ, sᵢ))` along the worldline of `pᵢ`:

* `CentredPolePastLaplacianBoundStatementGen` (bound on `[sᵢ - 1/16, sᵢ]`; port of
  `CentredPolePastLaplacianBoundStatement`, `CentredFlatCoreGramPoleProof.lean:256`, which is
  **open at `n = 4` with no producer**). Left open here: the one new child.
* `CentredPolePastLaplacianDecayStatementGen` (decay on `[sᵢ - 1/16, sᵢ - η]`), proved here
  over A1-Gen `CentredPastFlatLimitChartsStatementGen` (the existing node of
  `CentredPastFlatChartsGenSplit.lean`) by porting `centredPoleLaplacian_eventually_of_charts`
  and `centredPolePastLaplacianDecay_of_splittingL2` (`CentredFlatCoreSplittingL2.lean:602–809`)
  over the proved Gen pieces `forwardFlatChartsGen`, `centredForwardJointJetBoundsGen` (J59),
  `centredForwardHeatDefectGen` (J61), `centredSplittingChartHessianL2DecayGen` (J77) and
  `eventually_spatialHessian_leGen` (J77).

So A2d rests on the bound child and on A1-Gen
(`centredPastPoleValueGen_of_boundAndCharts`), and with A2a (J69), A2b (J77), A2c (J87) the
linear coordinates node (5) does too (`centredPastLinearCoordinatesGen_of_boundAndCharts`).
A1-Gen does not depend on A2d (A1 is A1a over decay children 1–3 and the injective child 4),
so this is not circular, exactly as at `n = 4`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Metric Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

open RicciFlow.Analysis

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The two Laplacian statements -/

/-- **Child A2d-bound (Gen): the Laplacian along the worldline of `pᵢ` is bounded near `sᵢ`**
(TeX lines 7128–7129, 6454, 6512; port of `CentredPolePastLaplacianBoundStatement`,
`CentredFlatCoreGramPoleProof.lean:256`, **open at `n = 4`, no producer**). Same row premises
as `CentredPastPoleValueStatementGen`, no charts. For `Y = B (y - y(pᵢ, sᵢ))`, one constant
bounds `|Δ_{g(t)} Yⱼ(t)|(pᵢ)` for `t ∈ [sᵢ - 1/16, sᵢ]`, eventually.

*Why true.* `Lem_splitting_map_HE_control_beyond` (TeX line 6454; `N ≥ -A` at scale `δᵢ⁻¹`,
`y` a heat solution on `[sᵢ - δᵢ⁻¹, sᵢ + 1]` restricting to a strong `(n-2, δᵢ, 1)`-splitting
map) gives `|Y| ≤ C(A)` on `P*(pᵢ, sᵢ; 1)` once `δᵢ ≤ ε̄`. Bamler HK `HKCorPnbhdinPstar` and
`r_Rm(pᵢ, sᵢ) ≥ 1` put a parabolic ball `P(pᵢ, sᵢ; c)` inside `P*(pᵢ, sᵢ; 1)` (this is the step
at TeX line 6512, "`|y⃗ᵢ| ≤ C` on `P(xᵢ, 0; 1)`"). On it `|Rm| ≤ c⁻²`, so Shi's local estimates
and interior parabolic estimates for `∂ₜ Y = ΔY` bound `∇² Y`, hence `ΔY`, at `(pᵢ, t)` for
`t ∈ [sᵢ - 1/16, sᵢ]` after shrinking `c` (top-time estimates are backward, so `t = sᵢ` is
allowed). The constant depends on `n`, `A` only.

*Edge cases.* `n = 2`: vacuous (`j : Fin 0`). `n = 3`: one coordinate.

*Size.* The interior estimate at the pole plus the HE-control lemma; the HE-control lemma
(`Prop_inheriting_bounds`, `Prop_int_ealphaf`) is not in Lean at `n = 4` either; several
hundred lines, split first. -/
def CentredPolePastLaplacianBoundStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n → WorkingAssumptionStatement.{u} E 2 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ),
  CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D →
    ∀ j : Fin (n - 2), ∃ C : ℝ, ∀ᶠ i in atTop, ∀ t ∈ Icc (s i - 1 / 16) (s i),
      |sliceLaplacian (X i).data.S.base.metric t
        (splittingLinearAction (B i) (poleShiftedCoordinates (y i) (s i) (p i)) j t)
        (p i)| ≤ C

/-- **A2d-decay (Gen): the Laplacian along the worldline of `pᵢ` decays away from `sᵢ`**
(TeX lines 7128–7135; port of `CentredPolePastLaplacianDecayStatement`). Same row premises.
For every `η > 0`, `sup_{t ∈ [sᵢ - 1/16, sᵢ - η]} |Δ_{g(t)} Yⱼ(t)|(pᵢ) → 0`. Proved below over
A1-Gen (`centredPolePastLaplacianDecayGen_of_charts`). -/
def CentredPolePastLaplacianDecayStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n → WorkingAssumptionStatement.{u} E 2 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ),
  CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D →
    ∀ (j : Fin (n - 2)) (η ε : ℝ), 0 < η → 0 < ε → ∀ᶠ i in atTop,
      ∀ t ∈ Icc (s i - 1 / 16) (s i - η),
        |sliceLaplacian (X i).data.S.base.metric t
          (splittingLinearAction (B i) (poleShiftedCoordinates (y i) (s i) (p i)) j t)
          (p i)| ≤ ε

/-! ## A2d over the two Laplacian statements -/

/-- **`CentredPastPoleValueStatementGen` over the bound and the decay** (port of
`centredPastPoleValue_of_children`). `Y(pᵢ, sᵢ) = 0` and `∂ₜ Y = ΔY` on
`[sᵢ - 1/16, sᵢ] ⊆ [sᵢ - δᵢ⁻¹, sᵢ + 1]`. For `ε > 0` take
`η = min (1/32) (ε / (4 (|C| + 1)))`: the mean value inequality gives
`|Y(sᵢ) - Y(sᵢ - η)| ≤ C η ≤ ε / 4` and `|Y(sᵢ - η) - Y(sᵢ - 1/16)| ≤ ε / 64`. -/
theorem centredPastPoleValueGen_of_children {n : ℕ}
    (hbd : CentredPolePastLaplacianBoundStatementGen.{u} E n)
    (hdec : CentredPolePastLaplacianDecayStatementGen.{u} E n) :
    CentredPastPoleValueStatementGen.{u} E n := by
  intro hdim hn hWA A X y s p B δ D hrows j
  obtain ⟨C, hC⟩ := hbd hdim hn hWA A X y s p B δ D hrows j
  have hdec' := hdec hdim hn hWA A X y s p B δ D hrows j
  have hheat : ∀ i, ∀ t ∈ Icc (s i - 1 / 16) (s i),
      HasDerivWithinAt (fun t => splittingLinearAction (B i)
        (poleShiftedCoordinates (y i) (s i) (p i)) j t (p i))
        (sliceLaplacian (X i).data.S.base.metric t (splittingLinearAction (B i)
          (poleShiftedCoordinates (y i) (s i) (p i)) j t) (p i))
        (Icc (s i - 1 / 16) (s i)) t := by
    intro i t ht
    have hT := splittingStart_le_sub_hundred (T := s i) (hrows.tol_pos i) (hrows.tol_le i)
    have hsub : Icc (s i - 1 / 16) (s i) ⊆ Icc (splittingStart (s i) (δ i) 1) (s i + 1) :=
      Icc_subset_Icc (by linarith) (by linarith)
    have hall := (poleShifted_linearAction_smooth_heat (X i).data.S.base.metric
      (Icc (splittingStart (s i) (δ i) 1) (s i + 1)) (y i) (B i) (s i) (p i)
      (hrows.smooth i) (hrows.heat i)).2 j t (hsub ht) (p i)
    exact hall.mono hsub
  have hzero : ∀ i, splittingLinearAction (B i) (poleShiftedCoordinates (y i) (s i) (p i))
      j (s i) (p i) = 0 := by
    intro i
    simp [splittingLinearAction, poleShiftedCoordinates]
  rw [Metric.tendsto_nhds]
  intro ε hε
  set η : ℝ := min (1 / 32) (ε / (4 * (|C| + 1))) with hηdef
  have hC1 : 0 < |C| + 1 := by positivity
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η ≤ 1 / 32 := min_le_left _ _
  have hη2 : η ≤ ε / (4 * (|C| + 1)) := min_le_right _ _
  have hCη : C * η ≤ ε / 4 := by
    calc C * η ≤ (|C| + 1) * η :=
          mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) hη.le
      _ ≤ (|C| + 1) * (ε / (4 * (|C| + 1))) := mul_le_mul_of_nonneg_left hη2 hC1.le
      _ = ε / 4 := by field_simp
  filter_upwards [hC, hdec' η (ε / 4) hη (by positivity)] with i hCi hDi
  set Yf : ℝ → ℝ := fun t => splittingLinearAction (B i)
    (poleShiftedCoordinates (y i) (s i) (p i)) j t (p i)
  have hz : Yf (s i) = 0 := hzero i
  have hm1 := norm_image_sub_le_of_norm_deriv_le_segment' (a := s i - η) (b := s i) (f := Yf)
    (fun t ht => (hheat i t ⟨by linarith [ht.1], ht.2⟩).mono (Icc_subset_Icc (by linarith)
      le_rfl))
    (fun t ht => by
      rw [Real.norm_eq_abs]
      exact hCi t ⟨by linarith [ht.1], ht.2.le⟩) (s i) ⟨by linarith, le_rfl⟩
  have hm2 := norm_image_sub_le_of_norm_deriv_le_segment' (a := s i - 1 / 16)
    (b := s i - η) (f := Yf)
    (fun t ht => (hheat i t ⟨ht.1, by linarith [ht.2]⟩).mono (Icc_subset_Icc le_rfl
      (by linarith)))
    (fun t ht => by
      rw [Real.norm_eq_abs]
      exact hDi t ⟨ht.1, ht.2.le⟩) (s i - η) ⟨by linarith, le_rfl⟩
  rw [Real.norm_eq_abs, hz, zero_sub, abs_neg] at hm1
  rw [Real.norm_eq_abs] at hm2
  have e1 : s i - (s i - η) = η := by ring
  have e2 : s i - η - (s i - 1 / 16) = 1 / 16 - η := by ring
  rw [e1] at hm1
  rw [e2] at hm2
  have hm2' : ε / 4 * (1 / 16 - η) ≤ ε / 4 * (1 / 16) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  change dist (Yf (s i - 1 / 16)) 0 < ε
  rw [Real.dist_eq, sub_zero]
  have ha := abs_le.1 (hm1.trans hCη)
  have hb := abs_le.1 (hm2.trans hm2')
  rw [abs_lt]
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

/-! ## The decay over A1-Gen -/

/-- **The pole Laplacian decays along a chart subsequence, in dimension `n`** (port of
`centredPoleLaplacian_eventually_of_charts`). Along any subsequence `φ` with centred past flat
charts from `ℝⁿ`, for `η, ε > 0`, eventually `|ΔYⱼ(p)| ≤ ε` on `[s - 1/16, s - η]`. In the
chart, `ΔYⱼ(p, s + σ) = ∂_σ Yⱼ(σ, 0)` (the heat equation and `χᵢ 0 = pᵢ`); C1c compares it with
the Euclidean trace of the spatial Hessian (`n` terms, each `≤ ε / (2 (n + 1))`), which tends to
`0` uniformly on `[-1/16, -η] × {0}` by the Hessian `L²` decay and C1a. -/
theorem centredPoleLaplacian_eventually_of_chartsGen {n : ℕ}
    (hdim : Module.finrank ℝ E = n) (hn : 2 ≤ n) {A : ℝ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ}
    {s : ℕ → ℝ} {p : ∀ i, (X i).data.M} {B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ}
    {δ D : ℕ → ℝ} (hrows : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {U : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    {χ : ∀ i, EuclideanSpace ℝ (Fin n) → (X (φ i)).data.M}
    (hreg : CentredChartsRegularGen (fun i => X (φ i)) n (fun i => p (φ i)) U χ)
    (hflat : FlatWindowConvergesGen (fun i => X (φ i)) n (fun i => s (φ i)) χ (-1 / 8)
      (-1 / 16))
    (j : Fin (n - 2)) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ t ∈ Icc (s (φ i) - 1 / 16) (s (φ i) - η),
      |sliceLaplacian (X (φ i)).data.S.base.metric t
        (splittingLinearAction (B (φ i)) (poleShiftedCoordinates (y (φ i)) (s (φ i))
          (p (φ i))) j t) (p (φ i))| ≤ ε := by
  have hT : ∀ i, splittingStart (s i) (δ i) 1 ≤ s i - 100 :=
    fun i => splittingStart_le_sub_hundred (hrows.tol_pos i) (hrows.tol_le i)
  have hreg3 : ∀ i, Icc (s (φ i) - 3) (s (φ i) + 3) ⊆ (X (φ i)).domain.regular :=
    fun i t ht => hrows.regular (φ i) ⟨by linarith [hT (φ i), ht.1], by linarith [ht.2]⟩
  have hflat2 := (forwardFlatChartsGen n hdim hn (fun i => X (φ i)) (fun i => s (φ i))
    (fun i => p (φ i)) U χ hreg3 hreg hflat).1
  have hJ' := centredForwardJointJetBoundsGen n (fiberFloorGen (n - 2)) hdim A X y s p B δ D
    hrows φ hφ U χ hreg hflat2
  have hHD' := centredForwardHeatDefectGen n (fiberFloorGen (n - 2)) hdim A X y s p B δ D
    hrows φ hφ U χ hreg hflat2 0 (ε / 2) (by positivity)
  have hC' := centredSplittingChartHessianL2DecayGen n (fiberFloorGen (n - 2)) hdim hn A X y s
    p B δ D hrows φ hφ U χ hreg hflat2
  obtain ⟨hsm, hbd⟩ := hJ' 0 j
  obtain ⟨C3, hC3⟩ := hbd 3
  set ε' : ℝ := ε / (2 * ((n : ℝ) + 1)) with hε'def
  have hε' : 0 < ε' := by positivity
  have hnε : (n : ℝ) * ε' ≤ ε / 2 := by
    rw [hε'def, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  set η' : ℝ := min η (1 / 32) with hη'def
  have hη'0 : 0 < η' := lt_min hη (by norm_num)
  have hη'1 : η' ≤ 1 / 32 := min_le_right _ _
  have hη'η : η' ≤ η := min_le_left _ _
  have hWO : Ioo (-3 / 32 : ℝ) (-(η' / 2)) ×ˢ ball (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆
      Ioo (-1 / 9 : ℝ) (1 / 9) ×ˢ ball (0 : EuclideanSpace ℝ (Fin n)) (((0 : ℕ) : ℝ) + 2) := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    refine ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    rw [mem_ball_zero_iff] at hx ⊢
    push_cast
    linarith
  have hWQ : Ioo (-3 / 32 : ℝ) (-(η' / 2)) ×ˢ ball (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆
      Icc (-1 / 10 : ℝ) (1 / 10) ×ˢ
        closedBall (0 : EuclideanSpace ℝ (Fin n)) (((0 : ℕ) : ℝ) + 1) := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    refine ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    rw [mem_ball_zero_iff] at hx
    rw [mem_closedBall_zero_iff]
    push_cast
    linarith
  have hWS : Ioo (-3 / 32 : ℝ) (-(η' / 2)) ×ˢ ball (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆
      Icc (-1 / 8 : ℝ) (-(η' / 2)) ×ˢ ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    exact ⟨⟨by linarith [ht.1], ht.2.le⟩, hx⟩
  have hKW : ∀ x ∈ Icc (-1 / 16 : ℝ) (-η') ×ˢ ({0} : Set (EuclideanSpace ℝ (Fin n))),
      ball x (η' / 2) ⊆ Ioo (-3 / 32 : ℝ) (-(η' / 2)) ×ˢ
        ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩ ⟨t', x'⟩ hy
    obtain ⟨hy1, hy2⟩ := abs_norm_lt_of_mem_ball_prodGen hy
    have hx' : x = 0 := hx
    have ht' : t ∈ Icc (-1 / 16 : ℝ) (-η') := ht
    rw [hx', sub_zero] at hy2
    obtain ⟨ha, hb⟩ := abs_lt.1 hy1
    refine ⟨⟨by linarith [ht'.1], by linarith [ht'.2]⟩, ?_⟩
    rw [mem_ball_zero_iff]
    linarith
  have hU := eventually_spatialHessian_leGen
    (F := fun i => forwardChartCoordGen B y s p φ χ i j)
    (isOpen_Ioo.prod isOpen_ball) hWO hWQ (measurableSet_Ioo.prod measurableSet_ball) hWS
    (by positivity) hKW hsm hC3 (hC' (η' / 2) 1 (by positivity) j) hε'
  have hnb : ∀ a : Fin n, ‖EuclideanSpace.basisFun (Fin n) ℝ a‖ = 1 :=
    fun a => (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 a
  filter_upwards [hU, hHD', hsm] with i hUi hHi hsi t ht
  have hσK : (t - s (φ i), (0 : EuclideanSpace ℝ (Fin n))) ∈
      Icc (-1 / 16 : ℝ) (-η') ×ˢ ({0} : Set (EuclideanSpace ℝ (Fin n))) :=
    ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩
  have hqO : (t - s (φ i), (0 : EuclideanSpace ℝ (Fin n))) ∈
      Ioo (-1 / 9 : ℝ) (1 / 9) ×ˢ ball (0 : EuclideanSpace ℝ (Fin n)) (((0 : ℕ) : ℝ) + 2) :=
    ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, by simp⟩
  have hF := hsi.contDiffAt ((isOpen_Ioo.prod isOpen_ball).mem_nhds hqO)
  -- the Laplacian at the pole is the time derivative in the chart
  have hband : t ∈ Ioo (splittingStart (s (φ i)) (δ (φ i)) 1) (s (φ i) + 1) :=
    ⟨by linarith [hT (φ i), ht.1], by linarith [ht.2]⟩
  have hheat := (poleShifted_linearAction_smooth_heat (X (φ i)).data.S.base.metric
    (Icc (splittingStart (s (φ i)) (δ (φ i)) 1) (s (φ i) + 1)) (y (φ i)) (B (φ i))
    (s (φ i)) (p (φ i)) (hrows.smooth (φ i)) (hrows.heat (φ i))).2 j t
    (Ioo_subset_Icc_self hband) (p (φ i))
  have hA := hheat.hasDerivAt (Icc_mem_nhds hband.1 hband.2)
  have hA' : HasDerivAt (fun σ => splittingLinearAction (B (φ i))
      (poleShiftedCoordinates (y (φ i)) (s (φ i)) (p (φ i))) j (s (φ i) + σ) (p (φ i)))
      (sliceLaplacian (X (φ i)).data.S.base.metric t (splittingLinearAction (B (φ i))
        (poleShiftedCoordinates (y (φ i)) (s (φ i)) (p (φ i))) j t) (p (φ i)))
      (t - s (φ i)) := by
    refine HasDerivAt.comp_const_add (s (φ i)) (t - s (φ i))
      (f := fun t => splittingLinearAction (B (φ i))
        (poleShiftedCoordinates (y (φ i)) (s (φ i)) (p (φ i))) j t (p (φ i))) ?_
    rwa [show s (φ i) + (t - s (φ i)) = t by ring]
  have hB : HasDerivAt
      (fun σ => forwardChartCoordGen B y s p φ χ i j (σ, (0 : EuclideanSpace ℝ (Fin n))))
      (fderiv ℝ (forwardChartCoordGen B y s p φ χ i j) (t - s (φ i), 0) (1, 0))
      (t - s (φ i)) := by
    have hpath : HasDerivAt (fun σ : ℝ => (σ, (0 : EuclideanSpace ℝ (Fin n))))
        ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) (t - s (φ i)) :=
      (hasDerivAt_id' (t - s (φ i))).prodMk
        (hasDerivAt_const (t - s (φ i)) (0 : EuclideanSpace ℝ (Fin n)))
    exact (hF.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (t - s (φ i)) hpath
  have hfun : (fun σ => forwardChartCoordGen B y s p φ χ i j
      (σ, (0 : EuclideanSpace ℝ (Fin n)))) =
      fun σ => splittingLinearAction (B (φ i))
        (poleShiftedCoordinates (y (φ i)) (s (φ i)) (p (φ i))) j (s (φ i) + σ) (p (φ i)) := by
    funext σ
    simp only [forwardChartCoordGen, centredCoordsGen]
    rw [(hreg.1 i).2.2]
  rw [hfun] at hB
  rw [← hB.unique hA']
  -- the heat defect and the spatial Hessian
  have hH1 := hHi (t - s (φ i), 0)
    ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, mem_closedBall_self le_rfl⟩ j
  have hterm : ∀ a : Fin n, |iteratedFDeriv ℝ 2
      (forwardChartCoordGen B y s p φ χ i j) (t - s (φ i), 0)
      ![(0, EuclideanSpace.basisFun (Fin n) ℝ a), (0, EuclideanSpace.basisFun (Fin n) ℝ a)]| ≤
        ε' := by
    intro a
    have hrw : iteratedFDeriv ℝ 2
        (forwardChartCoordGen B y s p φ χ i j) (t - s (φ i), 0)
        ![(0, EuclideanSpace.basisFun (Fin n) ℝ a), (0, EuclideanSpace.basisFun (Fin n) ℝ a)] =
        spatialHessian (forwardChartCoordGen B y s p φ χ i j) (t - s (φ i), 0)
          ![EuclideanSpace.basisFun (Fin n) ℝ a, EuclideanSpace.basisFun (Fin n) ℝ a] := by
      simp only [spatialHessian, ContinuousMultilinearMap.compContinuousLinearMap_apply]
      congr 1
      funext k
      fin_cases k <;> rfl
    rw [hrw, ← Real.norm_eq_abs]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    rw [Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hnb, mul_one]
    exact hUi _ hσK
  have hsum : |∑ a, iteratedFDeriv ℝ 2
      (forwardChartCoordGen B y s p φ χ i j) (t - s (φ i), 0)
      ![(0, EuclideanSpace.basisFun (Fin n) ℝ a), (0, EuclideanSpace.basisFun (Fin n) ℝ a)]| ≤
        (n : ℝ) * ε' := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun a _ => hterm a).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  obtain ⟨hH1a, hH1b⟩ := abs_le.1 hH1
  obtain ⟨hsa, hsb⟩ := abs_le.1 hsum
  rw [abs_le]
  constructor <;> linarith

/-- **A2d-decay (Gen) over A1-Gen** (port of `centredPolePastLaplacianDecay_of_splittingL2`).
If the decay failed, a subsequence `ψ` would violate it at every index; A1-Gen gives centred
past flat charts along a further subsequence `φ` of `ψ`, and
`centredPoleLaplacian_eventually_of_chartsGen` gives the decay along `ψ ∘ φ`, a
contradiction. -/
theorem centredPolePastLaplacianDecayGen_of_charts {n : ℕ}
    (hA1 : CentredPastFlatLimitChartsStatementGen.{u} E n) :
    CentredPolePastLaplacianDecayStatementGen.{u} E n := by
  intro hdim hn hWA A X y s p B δ D hrows j η ε hη hε
  by_contra hne
  obtain ⟨ψ, hψ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hne)
  have hψt := hψ.tendsto_atTop
  have hrowsψ : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A (fun m => X (ψ m))
      (fun m => y (ψ m)) (fun m => s (ψ m)) (fun m => p (ψ m)) (fun m => B (ψ m))
      (fun m => δ (ψ m)) (fun m => D (ψ m)) :=
    ⟨fun _ => hrows.tol_pos _, hrows.tol_tendsto.comp hψt, fun _ => hrows.tol_le _,
      hrows.radius_tendsto.comp hψt, fun _ => hrows.det_ne _, fun _ => hrows.regular _,
      fun _ => hrows.kernel_start _, fun _ => hrows.pole_after _, fun _ => hrows.smooth _,
      fun _ => hrows.heat _, fun _ => hrows.entropy_lower _, fun _ => hrows.centre_radius _,
      fun _ => hrows.split _, fun _ => hrows.static _, fun _ => hrows.floor _⟩
  obtain ⟨φ, hφ, U, χ, hreg, hflat⟩ := hA1 hdim hn hWA A _ _ _ _ _ _ _ hrowsψ
  obtain ⟨i, hi⟩ := (centredPoleLaplacian_eventually_of_chartsGen hdim hn hrowsψ hφ hreg hflat
    j hη hε).exists
  exact hbad (φ i) hi

/-- **A2d (Gen) over the bound child and A1-Gen.** -/
theorem centredPastPoleValueGen_of_boundAndCharts {n : ℕ}
    (hbd : CentredPolePastLaplacianBoundStatementGen.{u} E n)
    (hA1 : CentredPastFlatLimitChartsStatementGen.{u} E n) :
    CentredPastPoleValueStatementGen.{u} E n :=
  centredPastPoleValueGen_of_children hbd (centredPolePastLaplacianDecayGen_of_charts hA1)

/-- **Node (5) (Gen), the past linear coordinates, over the bound child and A1-Gen**: J64's
assembly with the proved A2a `centredPastSliceJetBoundsGen`, A2b
`centredPastSliceHessianDecayGen`, A2c `centredPastSliceGramGen`. -/
theorem centredPastLinearCoordinatesGen_of_boundAndCharts {n : ℕ}
    (hbd : CentredPolePastLaplacianBoundStatementGen.{u} E n)
    (hA1 : CentredPastFlatLimitChartsStatementGen.{u} E n) :
    CentredPastLinearCoordinatesStatementGen.{u} E n :=
  centredPastLinearCoordinatesGen_of_children (centredPastSliceJetBoundsGen n)
    (centredPastSliceHessianDecayGen n) (centredPastSliceGramGen n)
    (centredPastPoleValueGen_of_boundAndCharts hbd hA1)

end RicciFlow.Bamler.Structure

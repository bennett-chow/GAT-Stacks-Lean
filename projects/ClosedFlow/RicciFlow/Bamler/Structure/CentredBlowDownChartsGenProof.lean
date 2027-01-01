/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredSplitStaticEntropyLimitGenClosure
import RicciFlow.Bamler.Structure.CentredFlatCoreProof

/-! # The blow-down charts in dimension `n` over the unit-scale flat core

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`
(TeX lines 7101–7157). Target: the frozen `CentredBlowDownChartsStatementGen E n`
(grandchild 2a of hLim-Gen, `CentredSplitStaticEntropyLimitGenClosure.lean`), closed here by
`centredBlowDownChartsGen_of_children` over one open child:

* `CentredFlatCoreChartsStatementGen` (lines 7101–7150, at unit scale): along a subsequence,
  charts `ψ i : ℝⁿ → Mᵢ` about the centres in which the time-`sᵢ` metrics converge to the
  flat metric, with the splitting coordinates converging to the last `n - 2` projections.

This is the dimension-`n` port of `centredBlowDownCharts_of_core` (`CentredFlatCoreProof`):
scale invariance (`x ↦ ρ x`, `g ↦ ρ⁻² g`, `y ↦ ρ⁻¹ y`) and a diagonal choice of `R i`.
Proved here, dimension-generic: `centredBlowDownRow_chart_coeffGen`,
`centredBlowDownCoordinates_chart_boundGen`, `centredBlowDownChartsGen_of_children`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The child -/

/-- **The flat core at unit scale, dimension `n`** (`Lem_improve_rrm_10`, TeX lines
7101–7150). Same premises as `CentredBlowDownChartsStatementGen`. Along a subsequence `φ`
there are charts `ψ i : ℝⁿ → M_{φ i}` on open domains `U i` exhausting `ℝⁿ`, with
`ψ i 0 = p (φ i)`, in which the time-`sᵢ` metrics converge to the flat metric
(`EuclideanChartsConverge`) and the splitting coordinates `B (y - y(pᵢ, sᵢ))` converge to the
last `n - 2` coordinate projections (`SplitCoordinatesConverge`).

*Why true (source).* `𝔽`-convergence of the rows pointed at the centres, smooth on `ℛ`; the
Claim (lines 7104–7121, from `r_Rm(pᵢ, sᵢ) ≥ 1`) gives a regular limit `x∞`; the splitting
maps converge smoothly on `ℛ` (lines 7126–7129); `Thm_limit_from_strong_splitting`,
`Prop_eps_reg_codim_2` and `Thm_limit_from_static` at `Δ ≤ 2` give the splitting off
`ℝ^{n-2}` and `Ric ≡ 0`; the fiber floor gives a complete flat fiber (lines 7134–7144), and
`HKThmNLC` makes the component through `x∞` the flat `ℝⁿ` (line 7146: a complete flat
`(2)`-manifold times `ℝ^{n-2}` with Euclidean volume growth). The limit coordinates are linear,
orthonormal and vanish at `x∞`; a rotation of the charts makes them the last `n - 2`
projections. For `n = 2` the coordinate clause is vacuous and the fiber is the whole slice;
for `n = 3` the fiber is a complete curve, `ℝ` by non-collapsing. This is the plain
(`ρ ≡ 1`) case of the target, and the `n = 4` instance is clauses (a), (b) of
`CentredFlatCoreStatement`. -/
def CentredFlatCoreChartsStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n → WorkingAssumptionStatement.{u} E 2 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ),
  CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
      (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X (φ i)).data.M),
      EuclideanChartsConverge (fun i => X (φ i)) n (fun i => s (φ i))
        (fun i => p (φ i)) U ψ ∧
      SplitCoordinatesConverge (fun i => X (φ i)) n (fun i => s (φ i)) ψ
        (fun i => splittingLinearAction (B (φ i))
          (poleShiftedCoordinates (y (φ i)) (s (φ i)) (p (φ i))))

/-! ## Scale invariance on one row, dimension `n` -/

section RowScaling
variable (X : ClosedUnitRicciSource.{u} E) (hn : NeZero (Module.finrank ℝ E)) (T δ : ℝ)
  (hδ : 0 < δ) (hJ : Icc (splittingStart T δ 1) (T + 100) ⊆ X.domain.regular)
  (ρ : ℝ) (hρ : 0 < ρ)

/-- **Metric coefficients under `x ↦ ρ x`, dimension `n`.** The coefficients of the
rescaled time-`0` metric in the chart `z ↦ ψ (ρ z)` are those of `g(T)` in `ψ` at `ρ z`, so
their `m`-th derivatives gain the factor `ρ ^ m`. -/
theorem centredBlowDownRow_chart_coeffGen {n : ℕ} (ψ : EuclideanSpace ℝ (Fin n) → X.data.M)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (hψ : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) ∞ ψ U)
    (x : EuclideanSpace ℝ (Fin n)) (hx : ρ • x ∈ U) (a b : Fin n) (m : ℕ) :
    ‖iteratedFDeriv ℝ m (fun z =>
        ((centredBlowDownRow X hn T δ hδ hJ ρ hρ).data.S.base.metric 0).inner (ψ (ρ • z))
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) (fun z => ψ (ρ • z)) z
            (EuclideanSpace.single a 1))
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) (fun z => ψ (ρ • z)) z
            (EuclideanSpace.single b 1)) - if a = b then 1 else 0) x‖ ≤
      ρ ^ m * ‖iteratedFDeriv ℝ m (fun z =>
        (X.data.S.base.metric T).inner (ψ z)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) ψ z (EuclideanSpace.single a 1))
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) ψ z (EuclideanSpace.single b 1)) -
            if a = b then 1 else 0) (ρ • x)‖ := by
  have hev : (fun z =>
        ((centredBlowDownRow X hn T δ hδ hJ ρ hρ).data.S.base.metric 0).inner (ψ (ρ • z))
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) (fun z => ψ (ρ • z)) z
            (EuclideanSpace.single a 1))
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) (fun z => ψ (ρ • z)) z
            (EuclideanSpace.single b 1)) - if a = b then 1 else 0) =ᶠ[𝓝 x]
      (fun z => (fun z =>
        (X.data.S.base.metric T).inner (ψ z)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) ψ z (EuclideanSpace.single a 1))
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) ψ z (EuclideanSpace.single b 1)) -
            if a = b then 1 else 0) (ρ • z)) := by
    filter_upwards [(hU.preimage (continuous_const_smul ρ)).mem_nhds hx] with w hw
    have hd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) ψ (ρ • w) :=
      (hψ.contMDiffAt (hU.mem_nhds hw)).mdifferentiableAt (by simp)
    let Lρ : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) := scaleEquiv ρ hρ.ne'
    have hc := mfderiv_comp w (f := (Lρ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)))
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
      (I'' := 𝓘(ℝ, E)) hd Lρ.mdifferentiableAt
    rw [Lρ.mfderiv_eq] at hc
    have hv : ∀ v : EuclideanSpace ℝ (Fin n),
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) (fun z => ψ (ρ • z)) w v =
          mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) ψ (ρ • w) (ρ • v) := fun v => by
      have := congrArg (fun f => f v) hc
      exact this
    change (ρ ^ 2)⁻¹ * (X.data.S.base.metric (parabolicTime T (ρ ^ 2)⁻¹ 0)).inner (ψ (ρ • w))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) (fun z => ψ (ρ • z)) w
          (EuclideanSpace.single a 1))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) (fun z => ψ (ρ • z)) w
          (EuclideanSpace.single b 1)) - (if a = b then 1 else 0) =
      (X.data.S.base.metric T).inner (ψ (ρ • w))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) ψ (ρ • w) (EuclideanSpace.single a 1))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) ψ (ρ • w) (EuclideanSpace.single b 1)) -
          if a = b then 1 else 0
    rw [parabolicTime_zero, hv, hv]
    congr 1
    exact bilin_scale _ _ hρ.ne' _ _
  rw [(hev.iteratedFDeriv ℝ m).eq_of_nhds]
  have h := norm_iteratedFDeriv_comp_smul_le (fun z =>
        (X.data.S.base.metric T).inner (ψ z)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) ψ z (EuclideanSpace.single a 1))
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) ψ z (EuclideanSpace.single b 1)) -
            if a = b then 1 else 0) hρ.ne' x m
  rwa [abs_of_pos hρ] at h

end RowScaling

/-- **Splitting coordinates under `x ↦ ρ x`, dimension `n`.** The rescaled coordinates in the
chart `z ↦ ψ (ρ z)`, minus the projection, are `ρ⁻¹` times the unit-scale ones at `ρ z`. -/
theorem centredBlowDownCoordinates_chart_boundGen {M : Type*} {n : ℕ}
    (y : Fin (n - 2) → ℝ → M → ℝ) (B : Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (T : ℝ) (q : M)
    {ρ : ℝ} (hρ : 0 < ρ) (ψ : EuclideanSpace ℝ (Fin n) → M) (j : Fin (n - 2)) (m : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖iteratedFDeriv ℝ m (fun z => centredBlowDownCoordinates y B T q ρ j 0 (ψ (ρ • z)) -
        z ⟨j.1 + 2, by omega⟩) x‖ ≤
      ρ⁻¹ * (ρ ^ m * ‖iteratedFDeriv ℝ m (fun z =>
        splittingLinearAction B (poleShiftedCoordinates y T q) j T (ψ z) -
          z ⟨j.1 + 2, by omega⟩) (ρ • x)‖) := by
  have e : (fun z => centredBlowDownCoordinates y B T q ρ j 0 (ψ (ρ • z)) -
        z ⟨j.1 + 2, by omega⟩) = fun z => ρ⁻¹ * (fun z =>
        splittingLinearAction B (poleShiftedCoordinates y T q) j T (ψ z) -
          z ⟨j.1 + 2, by omega⟩) (ρ • z) := by
    funext z
    simp only [centredBlowDownCoordinates, rescaledSplittingCoordinates, zero_div, add_zero,
      Real.sqrt_inv, Real.sqrt_sq hρ.le, PiLp.smul_apply, smul_eq_mul]
    field_simp
  rw [e]
  refine (norm_iteratedFDeriv_const_mul_le _ (inv_ne_zero hρ.ne') x m).trans ?_
  rw [abs_of_pos (inv_pos.mpr hρ)]
  gcongr
  have h := norm_iteratedFDeriv_comp_smul_le (fun z =>
        splittingLinearAction B (poleShiftedCoordinates y T q) j T (ψ z) -
          z ⟨j.1 + 2, by omega⟩) hρ.ne' x m
  rwa [abs_of_pos hρ] at h

/-! ## The blow-down charts -/

/-- **`CentredBlowDownChartsStatementGen` over the unit-scale flat core**, dimension `n`.
Scale invariance of the unit charts, and a diagonal choice of `R i` along which the
unit-scale convergence holds with the factor `R ^ m` on balls of radius `R²`. -/
theorem centredBlowDownChartsGen_of_children {n : ℕ}
    (hCore : CentredFlatCoreChartsStatementGen.{u} E n) :
    CentredBlowDownChartsStatementGen.{u} E n := by
  intro hdim hn2 hWA A X y s p B δ D hrows
  obtain ⟨φ, hφ, U, ψ, ⟨hC1, hC2, hC3, hC4⟩, hS⟩ :=
    hCore hdim hn2 hWA A X y s p B δ D hrows
  have h1 := hrows.tol_pos
  have h6 := hrows.regular
  let Q : ℕ → ℕ → ℕ → Prop := fun k m i =>
    ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (((k : ℝ) + 1) ^ 2),
      (∀ a b : Fin n, ((k : ℝ) + 1) ^ m * ‖iteratedFDeriv ℝ m (fun v =>
        ((X (φ i)).data.S.base.metric (s (φ i))).inner (ψ i v)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) (ψ i) v (EuclideanSpace.single a 1))
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) (ψ i) v (EuclideanSpace.single b 1)) -
            if a = b then 1 else 0) x‖ ≤ 1 / ((k : ℝ) + 1)) ∧
      ∀ j : Fin (n - 2), ((k : ℝ) + 1) ^ m * ‖iteratedFDeriv ℝ m (fun v =>
        splittingLinearAction (B (φ i)) (poleShiftedCoordinates (y (φ i)) (s (φ i))
          (p (φ i))) j (s (φ i)) (ψ i v) - v ⟨j.1 + 2, by omega⟩) x‖ ≤ 1 / ((k : ℝ) + 1)
  let P : ℕ → ℕ → Prop := fun k i =>
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (((k : ℝ) + 1) ^ 2) ⊆ U i ∧
    ∀ m ≤ k, Q k m i
  have hP : ∀ k, ∀ᶠ i in atTop, P k i := by
    intro k
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hK := isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (((k : ℝ) + 1) ^ 2)
    have hm : ∀ m : Fin (k + 1), ∀ᶠ i in atTop, Q k m i := fun m => by
      have hε : (0 : ℝ) < 1 / ((k : ℝ) + 1) / ((k : ℝ) + 1) ^ (m : ℕ) := by positivity
      filter_upwards [hC4 _ hK m _ hε, hS _ hK m _ hε] with i hi hj
      exact fun x hx => ⟨fun a b => mul_le_of_le_div_pow hk (hi x hx a b),
        fun j => mul_le_of_le_div_pow hk (hj x hx j)⟩
    filter_upwards [hC2 _ hK, (Filter.eventually_all (ι := Fin (k + 1))).2 hm] with i hi1 hi2
    exact ⟨hi1, fun m hm x hx => hi2 ⟨m, by omega⟩ x hx⟩
  obtain ⟨κ, hκ, hκP⟩ := exists_diagonal_index P hP
  refine ⟨φ, hφ, fun i => (κ i : ℝ) + 1,
    tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp hκ),
    fun i => le_add_of_nonneg_left (Nat.cast_nonneg _), fun ρ hρ hρR => ?_⟩
  have hρpos : ∀ i, 0 < ρ i := fun i => one_pos.trans_le (hρ i)
  -- Points of a bounded set, scaled by `ρ i`, lie in the diagonal ball.
  have hball : ∀ (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : ℕ), ‖x‖ ≤ r →
      ⌈r⌉₊ ≤ κ i → ρ i • x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n))
        (((κ i : ℝ) + 1) ^ 2) := by
    intro r x i hx hr
    have hr' : r ≤ (κ i : ℝ) := (Nat.le_ceil r).trans (by exact_mod_cast hr)
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hρpos i)]
    calc ρ i * ‖x‖ ≤ ((κ i : ℝ) + 1) * ((κ i : ℝ) + 1) :=
          mul_le_mul (hρR i) (by linarith) (norm_nonneg _) (by positivity)
      _ = ((κ i : ℝ) + 1) ^ 2 := by ring
  -- The diagonal tolerance is eventually below any `ε`.
  have htol : ∀ ε : ℝ, 0 < ε → ∀ i, ⌈1 / ε⌉₊ ≤ κ i → 1 / ((κ i : ℝ) + 1) ≤ ε := by
    intro ε hε i hi
    have h1 : 1 / ε ≤ (κ i : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hi)
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hε] at h1
    nlinarith
  refine ⟨fun i => (fun v => ρ i • v) ⁻¹' U i, fun i v => ψ i (ρ i • v),
    ⟨fun i => ⟨(hC1 i).1.preimage (continuous_const_smul _), ?_, ?_⟩, ?_, fun i => ⟨?_, ?_, ?_⟩,
      ?_⟩, ?_⟩
  · change ρ i • (0 : EuclideanSpace ℝ (Fin n)) ∈ U i
    rw [smul_zero]
    exact (hC1 i).2.1
  · change ψ i (ρ i • (0 : EuclideanSpace ℝ (Fin n))) = p (φ i)
    rw [smul_zero]
    exact (hC1 i).2.2
  · intro K hK
    obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
    filter_upwards [hκP, hκ.eventually_ge_atTop ⌈r⌉₊] with i hi hir x hx
    exact hi.1 (hball r x i (mem_closedBall_zero_iff.1 (hr hx)) hir)
  · exact (hC3 i).1.comp (contDiff_const_smul (ρ i)).contMDiff.contMDiffOn fun v hv => hv
  · intro v hv v' hv' h
    exact smul_right_injective _ (hρpos i).ne' ((hC3 i).2.1 hv hv' h)
  · change IsOpen ((fun v => ψ i (ρ i • v)) '' ((fun v => ρ i • v) ⁻¹' U i))
    have : (fun v => ψ i (ρ i • v)) '' ((fun v => ρ i • v) ⁻¹' U i) = ψ i '' U i := by
      ext x
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨_, hv, rfl⟩
      · rintro ⟨v, hv, rfl⟩
        refine ⟨(ρ i)⁻¹ • v, ?_, ?_⟩
        · change ρ i • (ρ i)⁻¹ • v ∈ U i
          rwa [smul_smul, mul_inv_cancel₀ (hρpos i).ne', one_smul]
        · change ψ i (ρ i • (ρ i)⁻¹ • v) = ψ i v
          rw [smul_smul, mul_inv_cancel₀ (hρpos i).ne', one_smul]
    rw [this]
    exact (hC3 i).2.2
  · intro K hK m ε hε
    obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
    filter_upwards [hκP, hκ.eventually_ge_atTop (max ⌈r⌉₊ (max m ⌈1 / ε⌉₊))] with i hi hik
      x hx a b
    have hxU := hball r x i (mem_closedBall_zero_iff.1 (hr hx)) (le_of_max_le_left hik)
    have hm : m ≤ κ i := le_of_max_le_left (le_of_max_le_right hik)
    have h := centredBlowDownRow_chart_coeffGen (X (φ i))
      (neZero_finrank_of_eq_ge_two hdim hn2) (s (φ i)) (δ (φ i)) (h1 (φ i)) (h6 (φ i)) (ρ i)
      (one_pos.trans_le (hρ i)) (ψ i) (hC1 i).1 (hC3 i).1 x (hi.1 hxU) a b m
    exact (le_of_scaled_bound (hρpos i).le (hρR i) (norm_nonneg _) h
      ((hi.2 m hm _ hxU).1 a b)).trans
      (htol ε hε i (le_of_max_le_right (le_of_max_le_right hik)))
  · intro K hK m ε hε
    obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
    filter_upwards [hκP, hκ.eventually_ge_atTop (max ⌈r⌉₊ (max m ⌈1 / ε⌉₊))] with i hi hik
      x hx j
    have hxU := hball r x i (mem_closedBall_zero_iff.1 (hr hx)) (le_of_max_le_left hik)
    have hm : m ≤ κ i := le_of_max_le_left (le_of_max_le_right hik)
    have h := centredBlowDownCoordinates_chart_boundGen (y (φ i)) (B (φ i)) (s (φ i))
      (p (φ i)) (hρpos i) (ψ i) j m x
    exact (le_of_scaled_bound' (hρ i) (hρR i) (norm_nonneg _) h
      ((hi.2 m hm _ hxU).2 j)).trans
      (htol ε hε i (le_of_max_le_right (le_of_max_le_right hik)))

end RicciFlow.Bamler.Structure

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevOffAxisCurvFlatProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevFarCentreCoordBoundProof

/-! # (OA-C): early charts at off-axis row points, over (OA-y) and (FP) (J602)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Claim `Cl_x_pp_no_expansion`,
lines 7240–7277 (line 7258: the coordinate of the pole kernel); Bamler II Thm 9.31.

Target: (OA-C) `WeakBckwdsDevOffAxisEarlyChartStatement`
(`WeakBckwdsDevOffAxisCurvFlatProof.lean`), the single child of (PD) and (PD-b) after J590.

* **Glue** `weakBckwdsDevOffAxisEarlyChart_of_children`: (OA-C) over (OA-y) and (FP). Bad
  indices along `L` give a subsequence of bad off-axis points `qₖ`; (OA-y) bounds
  `|yⱼ(tₖ, qₖ)| ≤ C(C_y)`, so (FP) at `s₀ = tₖ`, `z = qₖ`, `R = r₀` gives a `δ`-chart at one of
  them, a contradiction. No rescaling: (FP) already asks `δ ≤ 1`.
* **(OA-y)** `WeakBckwdsDevOffAxisCoordBoundStatement`: `|yⱼ(tᵢ, q)| ≤ C(C_y)` eventually at
  off-axis `q`. Closed here (`weakBckwdsDevOffAxisCoordBound_of_goodPoint`) over (OAy-2) and
  the proved (CBy-1) `weakBckwdsDevSliceGradBound_of_baseMoment` with (lip-I), J592's route
  with the centre `z` replaced by `q` (the base moment of `q` is `≤ D'` directly).
* **(OAy-2)** `WeakBckwdsDevOffAxisGoodPointStatement`: a point `w` with `d_t(q, w) < 2C_y + 1`
  and `|yⱼ(t, w)| ≤ C_y + √(10 (n - 2) + 10)`. Closed here
  (`weakBckwdsDevOffAxisGoodPoint_of_secondMoment`) by Markov for `d_t(q, ·)` and Chebyshev
  for `Σⱼ (yⱼ(t) - yⱼ(T', p))²` under `ν_{p, T'; t}`, over
* **(OAy-2a)** `WeakBckwdsDevOffAxisPoleSecondMomentStatement`, the remaining leaf: the
  `ν_{p, T'; t}`-variance of `yₐ(t)` about `yₐ(T', p)` is `≤ 5` for poles whose time-`t` kernel
  is `W₁`-near the base kernel.

Guard: no lemma proved through SC, SC-a, FX, WC1/WC2, PW-*, K′, D, D-K, K1, K1-a, `CurvBall` or
`Lem_weak_bckwds_pseudo`; no `hstar`, no `hessTensorAt`, no hDevWA, no spine box; (FP) is a
Prop hypothesis only.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open RicciFlow.Geometry.ModelChange
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## The children -/

variable (E) in
/-- **Child (OA-y): the splitting coordinates are bounded at off-axis row points** (Bamler III,
line 7258). For rows with (i)–(v), slices of age `Tᵢ - tᵢ ∈ [1, 2]` and every `C_y` there is `C`
such that for all `A₀, D'`, eventually, `|yᵢⱼ(tᵢ, q)| ≤ C` at every off-axis `q`
(`WeakBckwdsDevOffAxisAt … A₀ D' C_y q`). `C` depends on neither `A₀` nor `D'`.

*Why true.* Closed below over (OAy-2) and the proved (CBy-1) and (lip-I).

*Refute note.* Static flat `ℝⁿ`, `yⱼ = xⱼ`: `|yⱼ(q) - yⱼ(p)| ≤ |q - p| ≤ C_y + √(4n)`. -/
def WeakBckwdsDevOffAxisCoordBoundStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ Cy : ℝ, ∃ C : ℝ, ∀ A₀ D' : ℝ, ∀ᶠ i in atTop, ∀ q : (X i).data.M,
    WeakBckwdsDevOffAxisAt (X i) (y i) (t i) A₀ D' Cy q → ∀ j, |y i j (t i) q| ≤ C

variable (E) in
/-- **Child (OAy-2): a good point near each off-axis point.** For rows with (i)–(v), slices of
age `Tᵢ - tᵢ ∈ [1, 2]` and every `C_y` there are `K, r₁` such that for all `A₀, D'`,
eventually, every off-axis `q` has a point `w` with `d_{tᵢ}(q, w) < r₁` and `|yᵢⱼ(tᵢ, w)| ≤ K`.

*Why true.* Closed below over (OAy-2a) (Markov and Chebyshev under `ν_{p, T'; t}`). -/
def WeakBckwdsDevOffAxisGoodPointStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ Cy : ℝ, ∃ K r₁ : ℝ, ∀ A₀ D' : ℝ, ∀ᶠ i in atTop, ∀ q : (X i).data.M,
    WeakBckwdsDevOffAxisAt (X i) (y i) (t i) A₀ D' Cy q →
    ∃ w : (X i).data.M, weakBckwdsDevDist (X i) (t i) q w < r₁ ∧ ∀ j, |y i j (t i) w| ≤ K

variable (E) in
/-- **Child (OAy-2a): variance of the splitting coordinates under a nearby pole kernel**
(Bamler III, line 7258; `Prop_inheriting_bounds` l.2586, `Prop_properties_splitting_map`
l.3824). For rows with (i)–(v), slices of age `Tᵢ - tᵢ ∈ [1, 2]` and every `D₁`, eventually,
for every pole `(p, T')`, `tᵢ ≤ T' ≤ Tᵢ`, whose time-`tᵢ` kernel has a point `q` with
`∫ d_{tᵢ}(q, ·) dν_{xᵢ, Tᵢ; tᵢ} ≤ D₁` and `∫ d_{tᵢ}(q, ·) dν_{p, T'; tᵢ} ≤ D₁`, and every `a`:
`∫ (yₐ(tᵢ) - yₐ(T', p))² dν_{p, T'; tᵢ} ≤ 5`.

*Why true.* `yₐ` is caloric on `[Tᵢ - Dᵢ, Tᵢ] ⊇ [tᵢ, T']`, so `yₐ(T', p)` is the
`ν_{p, T'; tᵢ}`-mean of `yₐ(tᵢ)` (heat reproduction) and the sharp Poincaré inequality
(`kernelEvolution_two_poincare`, as in J565's (SM-1) `weakBckwdsDevFarCoordPolePoincare`, there
with `T' = Tᵢ`) bounds the variance by `2 (T' - tᵢ) ∫ |∇yₐ|²(tᵢ) dν_{p, T'; tᵢ}`, with
`T' - tᵢ ≤ 2`. By `W₁`-monotonicity, `d_{W₁}^{g_s}(ν_{xᵢ, Tᵢ; s}, ν_{p, T'; s}) ≤ 2 D₁` for
`s ≤ tᵢ`, so `Prop_inheriting_bounds` turns the `εᵢ`-strong splitting at `(xᵢ, Tᵢ)` into
`∫ |∇yₐ|²(s) dν_{p, T'; s} ≤ 1 + Ψ(εᵢ | Y, D₁)` at `s = tᵢ - 1`, and `□|∇yₐ|² ≤ 0` carries it
to `s = tᵢ`; so the variance is `≤ 4 (1 + o(1)) ≤ 5` eventually.

*Refute note.* Static flat `ℝⁿ`, `yₐ = xₐ`: the variance is `2 (T' - tᵢ) ≤ 4`; `T' = tᵢ` gives
`ν = δ_p` and variance `0`. *Size.* 150–250 lines: (SM-1) at a pole time `T' ≤ Tᵢ` (copy, 60)
and the gradient energy at the pole `(p, T')` from the `W₁` bound at the slice (the
`integral_abs_le_pole_l2_shift` transfer of (CBy-1) needs the pole's base moment at its own
time, so a slice-`W₁` variant of the weighted kernel comparison is the real work). -/
def WeakBckwdsDevOffAxisPoleSecondMomentStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ D₁ : ℝ, ∀ᶠ i in atTop, ∀ (p q : (X i).data.M) (T' : ℝ), t i ≤ T' → T' ≤ (X i).time →
    (∫ w, weakBckwdsDevDist (X i) (t i) q w
      ∂(conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
        (X i).data.basepoint (t i))) ≤ D₁ →
    (∫ w, weakBckwdsDevDist (X i) (t i) q w
      ∂(conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel T' p (t i))) ≤ D₁ →
    ∀ a, ∫ w, (y i a (t i) w - y i a T' p) ^ 2
      ∂(conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel T' p (t i)) ≤ 5

/-! ## (OA-C) over (OA-y) and (FP) -/

/-- **(OA-C) over (OA-y) and (FP).** `A₀ = A₀^{FP}(C, r₀)` with `C` from (OA-y). If bad
indices recurred along `L`, take a subsequence of bad off-axis points on which (OA-y) holds;
(FP) at `s₀ = tₖ`, `z = qₖ` gives a `δ`-chart of radius `r₀` at one of them. -/
theorem weakBckwdsDevOffAxisEarlyChart_of_children
    (hOAy : WeakBckwdsDevOffAxisCoordBoundStatement.{u} E)
    (hFP : WeakBckwdsDevStaticConeFarPointLimitStatement.{u} E) :
    WeakBckwdsDevOffAxisEarlyChartStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ h t ht L hL Cy δ r₀ hδ hδ1 hr₀
  obtain ⟨C, hC⟩ := hOAy n hdim h2n Y X D ε y U ψ h t ht Cy
  obtain ⟨A₀, hA₀⟩ := hFP n hdim h2n Y X D ε y U ψ h t ht L hL C r₀ hr₀
  refine ⟨A₀, fun D' => ?_⟩
  have hσ : Tendsto L.subsequence atTop atTop := L.strictMono.tendsto_atTop
  by_contra hbad
  rw [Filter.not_eventually] at hbad
  obtain ⟨φ, hφ, hφP⟩ :=
    Filter.extraction_of_frequently_atTop ((hσ.eventually (hC A₀ D')).and_frequently hbad)
  choose q hq using fun k => not_forall.mp (hφP k).2
  have hqo : ∀ k, WeakBckwdsDevOffAxisAt (X (L.subsequence (φ k))) (y (L.subsequence (φ k)))
      (t (L.subsequence (φ k))) A₀ D' Cy (q k) := fun k => (not_imp.mp (hq k)).1
  obtain ⟨φ', -, hconv⟩ := hA₀ D' φ hφ (fun k => t (L.subsequence (φ k))) q
    (fun k => ⟨by linarith [(ht (L.subsequence (φ k))).2], le_rfl⟩)
    (fun k => (hqo k).1) (fun k => (hqo k).2.1) (fun k j => (hφP k).1 (q k) (hqo k) j)
  obtain ⟨k, Ψ, hsrc, h0, hctl, -⟩ := (hconv δ hδ hδ1).exists
  exact (not_imp.mp (hq (φ' k))).2 ⟨Ψ, hsrc, h0, hctl⟩

/-! ## (OA-y) over (OAy-2) -/

/-- **(OA-y) over (OAy-2)** (with the proved (CBy-1) and (lip-I)). `C = K + 2 r₁`; on
`B_{tᵢ}(q, r₁)` the base moment is at most `r₁ + D'`, so `|∇yⱼ|² ≤ 4` there. -/
theorem weakBckwdsDevOffAxisCoordBound_of_goodPoint
    (hgood : WeakBckwdsDevOffAxisGoodPointStatement.{u} E) :
    WeakBckwdsDevOffAxisCoordBoundStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ h t ht Cy
  obtain ⟨K, r₁, hK⟩ := hgood n hdim h2n Y X D ε y U ψ h t ht Cy
  refine ⟨K + 2 * r₁, fun A₀ D' => ?_⟩
  filter_upwards [hK A₀ D', weakBckwdsDevSliceGradBound_of_baseMoment n hdim h2n Y X D ε y U ψ
    h t ht (r₁ + D'), h.eventually_slice ht, h.window_tendsto.eventually_ge_atTop 2]
    with i hKi hGi hsl hDi
  intro q hq j
  obtain ⟨w, hqw, hyw⟩ := hKi q hq
  have : IsProbabilityMeasure (conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel
      (X i).time (X i).data.basepoint (t i)) :=
    (X i).isKernel.isProbabilityMeasure_conjugate hsl.1 hsl.2 le_rfl _
  have hint : ∀ q', Integrable (fun u => weakBckwdsDevDist (X i) (t i) q' u)
      (conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
        (X i).data.basepoint (t i)) :=
    fun q' => (continuous_riemannianEDistOf_toReal ((X i).data.S.base.metric (t i)) q'
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hball : ∀ w', (riemannianEDistOf ((X i).data.S.base.metric (t i)) q w').toReal < r₁ →
      ((X i).data.S.base.metric (t i)).inner w'
        (gradientFun ((X i).data.S.base.metric (t i)) (y i j (t i)) w')
        (gradientFun ((X i).data.S.base.metric (t i)) (y i j (t i)) w') ≤ 2 ^ 2 := by
    intro w' hw'
    refine (hGi j w' ?_).trans (by norm_num)
    have h5 : weakBckwdsDevDist (X i) (t i) w' q < r₁ := by
      unfold weakBckwdsDevDist
      rwa [riemannianEDistOf_comm]
    calc _ ≤ ∫ u, (weakBckwdsDevDist (X i) (t i) w' q + weakBckwdsDevDist (X i) (t i) q u)
          ∂(conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
            (X i).data.basepoint (t i)) :=
          integral_mono (hint w') ((integrable_const _).add (hint q)) fun u =>
            ENNReal.toReal_le_add (riemannianEDistOf_triangle _ w' q u)
              (riemannianEDistOf_ne_top _ _ _) (riemannianEDistOf_ne_top _ _ _)
      _ = weakBckwdsDevDist (X i) (t i) w' q + ∫ u, weakBckwdsDevDist (X i) (t i) q u
          ∂(conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
            (X i).data.basepoint (t i)) := by
          rw [integral_add (integrable_const _) (hint q)]
          simp
      _ ≤ r₁ + D' := by linarith [hq.2.1]
  have hlip := RicciFlow.Analysis.Manifold.riemannianLocalLipOfGradBound (X i).data.M
    ((X i).data.S.base.metric (t i)) (y i j (t i))
    (h.contMDiff_slice (by linarith [(ht i).2]) hsl.2 j) q r₁ 2 (by norm_num) hball w hqw
  have hd : (riemannianEDistOf ((X i).data.S.base.metric (t i)) q w).toReal < r₁ := hqw
  have hyz := abs_sub_abs_le_abs_sub (y i j (t i) q) (y i j (t i) w)
  rw [abs_sub_comm] at hyz
  linarith [hyw j]

/-! ## (OAy-2) over (OAy-2a) -/

/-- **(OAy-2) over (OAy-2a).** `K = C_y + √(10 (n - 2) + 10)`, `r₁ = 2 C_y + 1`. Under
`μ = ν_{p, T'; t}`: Markov gives `μ{d_t(q, ·) ≥ r₁} ≤ C_y / r₁ < 1/2` and Chebyshev for
`F = Σⱼ (yⱼ(t) - yⱼ(T', p))²` (`∫ F dμ ≤ 5 (n - 2)`) gives `μ{F ≥ 10 (n - 2) + 10} < 1/2`. -/
theorem weakBckwdsDevOffAxisGoodPoint_of_secondMoment
    (hM : WeakBckwdsDevOffAxisPoleSecondMomentStatement.{u} E) :
    WeakBckwdsDevOffAxisGoodPointStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ h t ht Cy
  set m : ℝ := ((n - 2 : ℕ) : ℝ) with hm_def
  have hm : 0 ≤ m := Nat.cast_nonneg _
  refine ⟨Cy + Real.sqrt (10 * m + 10), 2 * Cy + 1, fun A₀ D' => ?_⟩
  filter_upwards [hM n hdim h2n Y X D ε y U ψ h t ht (max D' Cy), h.eventually_slice ht,
    h.window_tendsto.eventually_ge_atTop 2] with i hMi hsl hDi
  intro q hq
  obtain ⟨-, hqD, p, T', htT', hT'T, hyp, hpq⟩ := hq
  set μ := conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel T' p (t i) with hμ
  have : IsProbabilityMeasure μ :=
    (X i).isKernel.isProbabilityMeasure_conjugate hsl.1 htT' hT'T p
  have hMa := hMi p q T' htT' hT'T (hqD.trans (le_max_left _ _)) (hpq.trans (le_max_right _ _))
  have hc : ∀ j, Continuous (fun w => (y i j (t i) w - y i j T' p) ^ 2) := fun j =>
    ((h.contMDiff_slice (by linarith [(ht i).2]) hsl.2 j).continuous.sub
      continuous_const).pow 2
  have hFint : Integrable (fun w => ∑ j, (y i j (t i) w - y i j T' p) ^ 2) μ :=
    (continuous_finsetSum _ fun j _ => hc j).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hFle : (∫ w, ∑ j, (y i j (t i) w - y i j T' p) ^ 2 ∂μ) ≤ 5 * m := by
    rw [integral_finsetSum _ fun j _ =>
      (hc j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
    calc _ ≤ ∑ _j : Fin (n - 2), (5 : ℝ) := Finset.sum_le_sum fun j _ => hMa j
      _ = 5 * m := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hm_def, mul_comm]
  have hd0 : ∀ w, 0 ≤ weakBckwdsDevDist (X i) (t i) q w := fun w => ENNReal.toReal_nonneg
  have hdint : Integrable (fun w => weakBckwdsDevDist (X i) (t i) q w) μ :=
    (continuous_riemannianEDistOf_toReal ((X i).data.S.base.metric (t i)) q
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hCy : 0 ≤ Cy := (integral_nonneg hd0).trans hpq
  have hmk1 : (2 * Cy + 1) * μ.real {w | 2 * Cy + 1 ≤ weakBckwdsDevDist (X i) (t i) q w} ≤
      ∫ w, weakBckwdsDevDist (X i) (t i) q w ∂μ :=
    mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hd0) hdint _
  have hmk2 : (10 * m + 10) * μ.real {w | 10 * m + 10 ≤ ∑ j, (y i j (t i) w - y i j T' p) ^ 2}
      ≤ ∫ w, ∑ j, (y i j (t i) w - y i j T' p) ^ 2 ∂μ :=
    mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun w => Finset.sum_nonneg fun j _ => sq_nonneg _) hFint _
  by_contra hno
  push Not at hno
  have hcover : (univ : Set (X i).data.M) ⊆
      {w | 2 * Cy + 1 ≤ weakBckwdsDevDist (X i) (t i) q w} ∪
        {w | 10 * m + 10 ≤ ∑ j, (y i j (t i) w - y i j T' p) ^ 2} := by
    intro w _
    by_cases hw : 2 * Cy + 1 ≤ weakBckwdsDevDist (X i) (t i) q w
    · exact Or.inl hw
    · right
      obtain ⟨j, hj⟩ := hno w (not_le.mp hw)
      have h1 : Real.sqrt (10 * m + 10) < |y i j (t i) w - y i j T' p| := by
        have := abs_sub_abs_le_abs_sub (y i j (t i) w) (y i j T' p)
        linarith [hyp j]
      have h3 : Real.sqrt (10 * m + 10) ^ 2 ≤ |y i j (t i) w - y i j T' p| ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) h1.le 2
      rw [sq_abs, Real.sq_sqrt (by linarith)] at h3
      exact h3.trans (Finset.single_le_sum (f := fun j => (y i j (t i) w - y i j T' p) ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ j))
  have hle := (measureReal_mono (μ := μ) hcover (measure_ne_top _ _)).trans
    (measureReal_union_le _ _)
  rw [probReal_univ] at hle
  have ha : μ.real {w | 2 * Cy + 1 ≤ weakBckwdsDevDist (X i) (t i) q w} < 1 / 2 := by
    by_contra hc'
    push Not at hc'
    nlinarith [mul_le_mul_of_nonneg_left hc' (by linarith : (0 : ℝ) ≤ 2 * Cy + 1)]
  have hb : μ.real {w | 10 * m + 10 ≤ ∑ j, (y i j (t i) w - y i j T' p) ^ 2} < 1 / 2 := by
    by_contra hc'
    push Not at hc'
    nlinarith [mul_le_mul_of_nonneg_left hc' (by linarith : (0 : ℝ) ≤ 10 * m + 10)]
  linarith

/-! ## Assembled -/

/-- **(OA-C) over (OAy-2a) and (FP).** -/
theorem weakBckwdsDevOffAxisEarlyChart_of_secondMoment
    (hM : WeakBckwdsDevOffAxisPoleSecondMomentStatement.{u} E)
    (hFP : WeakBckwdsDevStaticConeFarPointLimitStatement.{u} E) :
    WeakBckwdsDevOffAxisEarlyChartStatement.{u} E :=
  weakBckwdsDevOffAxisEarlyChart_of_children
    (weakBckwdsDevOffAxisCoordBound_of_goodPoint
      (weakBckwdsDevOffAxisGoodPoint_of_secondMoment hM)) hFP

/-- **(PD) over (OAy-2a) and (FP).** -/
theorem weakBckwdsDevStaticConeFarPoleDrift_of_secondMoment
    (hM : WeakBckwdsDevOffAxisPoleSecondMomentStatement.{u} E)
    (hFP : WeakBckwdsDevStaticConeFarPointLimitStatement.{u} E) :
    WeakBckwdsDevStaticConeFarPoleDriftStatement.{u} E :=
  weakBckwdsDevStaticConeFarPoleDrift_of_earlyChart
    (weakBckwdsDevOffAxisEarlyChart_of_secondMoment hM hFP)

/-- **(PD-b) over (OAy-2a) and (FP).** -/
theorem weakBckwdsDevStaticConeBasePoleDrift_of_secondMoment
    (hM : WeakBckwdsDevOffAxisPoleSecondMomentStatement.{u} E)
    (hFP : WeakBckwdsDevStaticConeFarPointLimitStatement.{u} E) :
    WeakBckwdsDevStaticConeBasePoleDriftStatement.{u} E :=
  weakBckwdsDevStaticConeBasePoleDrift_of_earlyChart
    (weakBckwdsDevOffAxisEarlyChart_of_secondMoment hM hFP)

end RicciFlow.Bamler.Structure

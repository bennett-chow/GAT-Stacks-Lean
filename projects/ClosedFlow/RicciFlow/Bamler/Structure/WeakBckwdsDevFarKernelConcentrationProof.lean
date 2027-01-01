/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevRowGaussianCentreProof

/-! # The far points sit near their own kernels: a mass-ball child and a Chebyshev bound

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Claim `Cl_x_pp_no_expansion`,
lines 7262–7288 (the point `z'ᵢ`, line 7284, and the `P*`-containment, line 7285).

Target: `WeakBckwdsDevNoExpansionFarKernelConcentrationStatement` (child 1 of
`FarPotentialLower`, `WeakBckwdsDevNoExpansionFarPotentialLowerProof.lean:76`). Split here into

* **(K1)** `WeakBckwdsDevFarKernelMassBallStatement` (open): the source's `z'ᵢ`, with `A'` fixed
  before `A`: eventually along `L`'s indices `d_{tᵢ}(x'ᵢ, z'ᵢ) ≤ A'` (the `P*`-containment
  `(x'ᵢ, Tᵢ) ∈ P(z'ᵢ, tᵢ; A'/2, |tᵢ - Tᵢ|)`) and `ν_{x'ᵢ,Tᵢ; tᵢ}(B_{tᵢ}(z'ᵢ, A')) > 1/2`
  (the source has `≥ 0.8` on `B(z'ᵢ, tᵢ, A'/4)`);
* **(K2)** `WeakBckwdsDevKernelMassBallBoundStatement` (proved here,
  `weakBckwdsDevKernelMassBallBound`): on one row, a ball `B_s(z, r)` of `ν_{x,T; s}`-mass
  `> 1/2` gives `∫ h dν ≤ h(x) + d_s(x, z) + r + 3√(H_n (T - s))` for `1`-Lipschitz `h`
  (Chebyshev at an `H_n`-centre `c`: the ball meets `B_s(c, 2√(H_n τ))`).

`weakBckwdsDevNoExpansionFarKernelConcentration_of_children` is the closure with
`C₁ = 2A' + 3√(2H_n)`; `weakBckwdsDevNoExpansionFarKernelConcentration_of_massBall` and
`weakBckwdsDevNoExpansionFarPotentialLower_of_massBall` rest on (K1) alone.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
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

/-- **(K1) The far point's kernel has half its mass near a point within `A'` of it**
(Bamler III, lines 7262–7285). For a row-maximal cone limit `L` there are `A₀` and `A'` such
that for `A ≥ A₀`, `R` and far points `x'ᵢ` as in child (1) of the development, eventually
along `L`'s indices there is `zᵢ` with `d_{tᵢ}(x'ᵢ, zᵢ) ≤ A'` and
`ν_{x'ᵢ,Tᵢ; tᵢ}(B_{tᵢ}(zᵢ, A')) > 1/2`. `A'` does not depend on `A` or `R`.

*Why true (the source's route).* Lines 7262–7276: the limit `μ_{t*}` of `ν_{x'ᵢ; t*}` has
`Var ≤ 2Hₙ`, `|y∞|² ≤ C` in mean, and `d_{W₁}(ν_{x∞; t*}, μ_{t*}) ≥ A`, so there is
`z'∞ ∈ ℛ_{t*}` with `d_{W₁}(ν_{x∞}, δ_{z'∞}) ≥ A/2`, `Var(μ, δ_{z'∞}) ≤ C`. Lines 7278–7281: `A'`
is fixed (before `A`); for `A ≥ A(A')` the ball `B(z'∞, A')` is Euclidean and relatively compact
in `ℛ_{t*}` (the splitting `M'∞ × ℝ^{n-2}` is flat far from the cone tip), and
`μ_{t*}(B(z'∞, A'/8)) ≥ 0.9` once `A' ≥ A'₀`. Lines 7282–7285: `z'ᵢ → z'∞`; pseudolocality gives
`|Rm| ≤ ε'ᵢ` on `P(z'ᵢ, t*; A'/2, |t*|)` and `ν_{x'ᵢ; t*}(B(z'ᵢ, t*, A'/4)) ≥ 0.8`, and then
`(x'ᵢ, 0) ∈ P(z'ᵢ, t*; A'/2, |t*|)` by the `P*`-neighbourhood corollary (Bamler I,
`HKCorsPnbhdPstarboth`; Bamler II, `SYNPropLocConc`), i.e. `d_{t*}(z'ᵢ, x'ᵢ) < A'/2`.
The source passes to a subsequence; `A₀, A'` do not depend on it, so a failing subsequence of
`L`'s indices contradicts the claim on a further subsequence.

*Refute notes.* Equivalent to the target given (K2): conversely, `∫ d_{tᵢ}(x'ᵢ, ·) dν ≤ C₁` and
Markov give `zᵢ = x'ᵢ`, `A' = 2C₁ + 1`. Static flat rows: `z = x'`, `A' = 2√(2nτ)`. No curvature
binder; it does not use `CurvBall` (circular) and cannot be fed by `PW-S` (its `K` follows `A`).
*Estimate.* 300–400 lines; split next into the limit point `z'∞` with its flat ball (lines
7262–7281) and the `P*`-containment at the rows (lines 7282–7285). -/
def WeakBckwdsDevFarKernelMassBallStatement (E : Type uE)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∃ A₀ A' : ℝ, ∀ A : ℝ, A₀ ≤ A → ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      WeakBckwdsDevKernelFar (X i) (t i) A (x' i) ∧ ∀ j, y i j (X i).time (x' i) = 0) →
    ∀ᶠ i in atTop, ∃ z : (X (L.subsequence i)).data.M,
      weakBckwdsDevDist (X (L.subsequence i)) (t (L.subsequence i))
          (x' (L.subsequence i)) z ≤ A' ∧
      1 / 2 < (conjugateKernelMeasure (X (L.subsequence i)).data.S.base.metric
          (X (L.subsequence i)).kernel (X (L.subsequence i)).time (x' (L.subsequence i))
          (t (L.subsequence i))).real
        {w | weakBckwdsDevDist (X (L.subsequence i)) (t (L.subsequence i)) z w < A'}

/-- **(K2) A ball of more than half the kernel's mass bounds its first moment** (Bamler I,
arXiv:2008.07093v3, `Prop_exist_H-center` and the variance bound; Bamler III, line 7285).
On one row with a regular kernel slab, a slice `s < T` and `ν = ν_{x,T; s}`: if
`ν(B_s(z, r)) > 1/2` then `∫ h dν ≤ h(x) + d_s(x, z) + r + 3√(H_n (T - s))` for every `h` that is
`1`-Lipschitz for `d_s`.

*Why true.* Take an `H_n`-centre `c`; `∫ d_s(c, ·) dν ≤ √(H_n τ) =: q`. Markov:
`ν{d_s(c, ·) ≥ 2q} ≤ 1/2`, so `B_s(z, r)` meets `B_s(c, 2q)` and `d_s(z, c) < r + 2q`. Then
`∫ h dν ≤ h(c) + q ≤ h(x) + d_s(x, z) + d_s(z, c) + q`. Proved:
`weakBckwdsDevKernelMassBallBound`. -/
def WeakBckwdsDevKernelMassBallBoundStatement (E : Type uE)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ X : ClosedUnitRicciSource.{u} E, 0 < Module.finrank ℝ E →
  Icc X.kernelStart X.time ⊆ X.domain.regular →
  ∀ s : ℝ, X.kernelStart ≤ s → s < X.time → ∀ (x z : X.data.M) (r : ℝ),
    1 / 2 < (conjugateKernelMeasure X.data.S.base.metric X.kernel X.time x s).real
      {w | weakBckwdsDevDist X s z w < r} →
    ∀ h : X.data.M → ℝ, (∀ a b, |h a - h b| ≤ weakBckwdsDevDist X s a b) →
      ∫ w, h w ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel X.time x s) ≤
        h x + weakBckwdsDevDist X s x z + r +
          3 * Real.sqrt (Hn (Module.finrank ℝ E) * (X.time - s))

/-! ## (K2), proved -/

/-- **(K2) is true.** Chebyshev at an `H_n`-centre, as in the docstring of the statement. -/
theorem weakBckwdsDevKernelMassBallBound : WeakBckwdsDevKernelMassBallBoundStatement.{u} E := by
  intro X hn hJ s has hsT x z r hmass h hh
  have : Nonempty X.data.M := ⟨x⟩
  obtain ⟨c, hc⟩ := X.exists_isHnCenter_of_regular hn hJ has hsT.le x
  let _ : PseudoMetricSpace X.data.M := (X.data.S.base.metric s).toPseudoMetricSpace
  have := X.isKernel.isProbabilityMeasure_conjugate has hsT.le le_rfl x
  set ν := conjugateKernelMeasure X.data.S.base.metric X.kernel X.time x s with hν
  set q := Real.sqrt (Hn (Module.finrank ℝ E) * (X.time - s)) with hq
  have hqpos : 0 < q := Real.sqrt_pos.2 (mul_pos (Hn_pos _) (by linarith))
  have hLip : LipschitzWith 1 h := LipschitzWith.of_dist_le_mul fun a b => by
    rw [Real.dist_eq, NNReal.coe_one, one_mul]
    exact hh a b
  have hint : Integrable h ν :=
    hLip.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcd : Continuous (fun w => dist c w) := continuous_const.dist continuous_id
  have hid : Integrable (fun w => dist c w) ν :=
    hcd.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmean : ∫ w, dist c w ∂ν ≤ q := IsHnCenter.mean_distance_le X.isKernel has le_rfl hc
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := ν)
    (Eventually.of_forall fun w => (dist_nonneg : 0 ≤ dist c w)) hid (2 * q)
  obtain ⟨w, hwz, hwc⟩ : ∃ w, dist z w < r ∧ dist c w < 2 * q := by
    by_contra hne
    push Not at hne
    have hsub : {w | weakBckwdsDevDist X s z w < r} ⊆ {w | 2 * q ≤ dist c w} :=
      fun w hw => hne w hw
    have hle := measureReal_mono (μ := ν) hsub
    nlinarith [mul_pos hqpos (sub_pos.2 (hmass.trans_le hle))]
  have hup : ∫ w, h w ∂ν ≤ ∫ w, (h c + dist c w) ∂ν :=
    integral_mono hint ((integrable_const _).add hid) fun w => by
      have h1 : |h c - h w| ≤ dist c w := hh c w
      have h2 := neg_abs_le (h c - h w)
      change h w ≤ h c + dist c w
      linarith
  rw [integral_add (integrable_const _) hid, integral_const] at hup
  simp only [probReal_univ, smul_eq_mul, one_mul] at hup
  have hcx : |h c - h x| ≤ dist c x := hh c x
  have hxz : dist x z = weakBckwdsDevDist X s x z := rfl
  have t1 := dist_triangle x z c
  have t2 := dist_triangle z w c
  have t3 := dist_comm w c
  have t4 := dist_comm c x
  have t5 := le_abs_self (h c - h x)
  linarith

/-! ## The closure -/

/-- **`WeakBckwdsDevNoExpansionFarKernelConcentrationStatement` over (K1) and (K2).** With
`A₀, A'` from (K1), `C₁ = 2A' + 3√(2H_n)`: (K2) at the slice `tᵢ` (`τᵢ ∈ [1, 2]`) gives
`∫ h dν ≤ h(x') + A' + A' + 3√(H_n τᵢ)`. -/
theorem weakBckwdsDevNoExpansionFarKernelConcentration_of_children
    (hK1 : WeakBckwdsDevFarKernelMassBallStatement.{u} E)
    (hK2 : WeakBckwdsDevKernelMassBallBoundStatement.{u} E) :
    WeakBckwdsDevNoExpansionFarKernelConcentrationStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL
  have hn : 0 < Module.finrank ℝ E := by rw [hdim]; omega
  obtain ⟨A₀, A', hC⟩ := hK1 n hdim h2n Y X D ε y U ψ hrows t ht L hL
  have hσ : Tendsto L.subsequence atTop atTop := L.strictMono.tendsto_atTop
  refine ⟨A₀, 2 * A' + 3 * Real.sqrt (Hn (Module.finrank ℝ E) * 2),
    fun A hA R x' hx' => ?_⟩
  filter_upwards [hC A hA R x' hx', hσ.eventually (hrows.eventually_slice ht)] with i hi hsl
  obtain ⟨z, hz, hm⟩ := hi
  intro h hh
  have hτ := ht (L.subsequence i)
  have hb := hK2 (X (L.subsequence i)) hn (hrows.regular _) (t (L.subsequence i)) hsl.1
    (by linarith [hτ.1]) (x' (L.subsequence i)) z A' hm h hh
  have hq : Real.sqrt (Hn (Module.finrank ℝ E) * ((X (L.subsequence i)).time -
      t (L.subsequence i))) ≤ Real.sqrt (Hn (Module.finrank ℝ E) * 2) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hτ.2 (Hn_pos _).le)
  linarith

/-- **The concentration child over (K1) alone.** -/
theorem weakBckwdsDevNoExpansionFarKernelConcentration_of_massBall
    (hK1 : WeakBckwdsDevFarKernelMassBallStatement.{u} E) :
    WeakBckwdsDevNoExpansionFarKernelConcentrationStatement.{u} E :=
  weakBckwdsDevNoExpansionFarKernelConcentration_of_children hK1 weakBckwdsDevKernelMassBallBound

/-- **`WeakBckwdsDevNoExpansionFarPotentialLowerStatement` (`hFarPot`) over (K1) alone.** -/
theorem weakBckwdsDevNoExpansionFarPotentialLower_of_massBall
    (hK1 : WeakBckwdsDevFarKernelMassBallStatement.{u} E) :
    WeakBckwdsDevNoExpansionFarPotentialLowerStatement.{u} E :=
  weakBckwdsDevNoExpansionFarPotentialLower_of_concentration
    (weakBckwdsDevNoExpansionFarKernelConcentration_of_massBall hK1)

end RicciFlow.Bamler.Structure

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevFarKernelConcentrationProof

/-! # (K1) the far point's kernel mass ball, split at the `P*`-containment

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Claim `Cl_x_pp_no_expansion`,
lines 7262–7285; Bamler I, arXiv:2008.07093v3, `HK08-arxiv-3.tex`, Proposition
`Prop_Var_location_Ric_bound` and Corollary `Cor_P_sub_Pvar` (b) (lines 1908–1928, proof
lines 2054–2106; cited in Bamler III as `HKCorsPnbhdPstarboth`).

Target: `WeakBckwdsDevFarKernelMassBallStatement` (K1,
`WeakBckwdsDevFarKernelConcentrationProof.lean:73`). Closed here
(`weakBckwdsDevFarKernelMassBall_of_children`) over two open children:

* **(K1-a)** `WeakBckwdsDevFarKernelFlatBallStatement` (lines 7262–7284): along `L`, a row point
  `z'ᵢ` (the approximant of the limit point `z'∞`) with `ν_{x'ᵢ,Tᵢ; tᵢ}(B_{tᵢ}(z'ᵢ, A'/4)) ≥ 4/5`
  and `|Rm| ≤ 1` on `B_{tᵢ}(z'ᵢ, A') × [tᵢ, Tᵢ]` (pseudolocality from the Euclidean limit ball);
* **(K1-b)** `WeakBckwdsDevFarPStarContainmentStatement` (line 7285): one row, no limit: the
  mass ball plus that curvature bound force `d_{tᵢ}(x'ᵢ, z'ᵢ) < A'/2`.

*Relation to (WC1)* (`WeakBckwdsDevWideSlabWorldlinePointStatement`). Same limit point `z'∞`
(line 7275), but (WC1) reads it at the wide-slab time `T - 125` through first moments, while
(K1-a) reads it at the slice `tᵢ` (age in `[1, 2]`) through a mass ball and adds the forward
curvature bound up to `Tᵢ`. Neither implies the other as stated; a common producer would be
the limit statement "`z'∞ ∈ ℛ_{t*}` with lines 7275–7281" transported to both times.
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

/-- **(K1-a) A flat mass ball near the far point's kernel** (Bamler III, lines 7262–7284).
For a row-maximal cone limit `L` there is `A'₁` such that for every `A' ≥ A'₁` there is `A₀`
such that for `A ≥ A₀`, `R` and far points `x'ᵢ` as in child (1) of the development,
eventually along `L`'s indices there is `zᵢ` with
`ν_{x'ᵢ,Tᵢ; tᵢ}(B_{tᵢ}(zᵢ, A'/4)) ≥ 4/5` and `|Rm|(g_s) ≤ 1` on `B_{tᵢ}(zᵢ, A')` for all
`s ∈ [tᵢ, Tᵢ]`.

*Why true (the source's route).* Sub-subsequence argument (`A'₁, A₀` do not depend on the
subsequence): on a failing subsequence pass to a further one with `ν_{x'ᵢ; t} → μ_t` within
the correspondence (Bamler II, Thm 9.21/strict convergence) at the limit age `t*`. Lines
7262–7276: `Var(μ_{t*}) ≤ 2Hₙ`, `∫ y∞,ⱼ² dμ_{t*} ≤ 4` (Poincaré, `y(x'ᵢ, Tᵢ) = 0`) and
`W₁(ν_{x∞; t*}, μ_{t*}) ≥ A` give `z'∞ ∈ ℛ_{t*}` with `W₁(ν_{x∞}, δ_{z'∞}) ≥ A/2`,
`Var(μ_{t*}, δ_{z'∞}) ≤ C`, `|y∞(z'∞)|² ≤ C`, `C` universal. Chebyshev:
`μ_{t*}(B(z'∞, A'/8)) ≥ 0.9` once `A' ≥ A'₁ := 8√(10C)` (line 7280). Lines 7278–7279: the
split cone `M'∞ × ℝⁿ⁻²` (link circle of length `≥ 2π e^{-Y}` fixed by `L`) is flat at distance
`≥ A/2 - C'` from the axis, so for `A ≥ A₀(A', L)` the ball `B(z'∞, 10A')` is Euclidean and
relatively compact in `ℛ_{t*}`. Take `zᵢ → z'∞` (line 7282). Weak convergence gives the mass
`≥ 4/5` on `B(zᵢ, tᵢ, A'/4)` (line 7283). Curvature: smooth convergence on the relatively
compact ball over compact time intervals in `(-∞, 0)` handles `s` near `t*`; Perelman's
pseudolocality at each `w ∈ B(zᵢ, tᵢ, A')` with an almost-Euclidean ball of radius `5A'`
handles `s ∈ (t*, Tᵢ]` (`(ε 5A')² ≥ 2` for `A' ≥ A'(n)`), as in line 7283.

*Refute note.* Static flat rows `ℝⁿ`: `zᵢ = x'ᵢ`, `Rm = 0`, mass `≥ 4/5` on `B(x', A'/4)` once
`A'/4 ≥ √(10 · 2nτ)`. Not `CurvBall`: the curvature is near `z'ᵢ`, read from the flat limit
ball and pseudolocality from the slice `tᵢ`, not near `x'ᵢ` at the final time. -/
def WeakBckwdsDevFarKernelFlatBallStatement (E : Type uE)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∃ A'₁ : ℝ, ∀ A' : ℝ, A'₁ ≤ A' → ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A →
    ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      WeakBckwdsDevKernelFar (X i) (t i) A (x' i) ∧ ∀ j, y i j (X i).time (x' i) = 0) →
    ∀ᶠ i in atTop, ∃ z : (X (L.subsequence i)).data.M,
      4 / 5 ≤ (conjugateKernelMeasure (X (L.subsequence i)).data.S.base.metric
          (X (L.subsequence i)).kernel (X (L.subsequence i)).time (x' (L.subsequence i))
          (t (L.subsequence i))).real
        {w | weakBckwdsDevDist (X (L.subsequence i)) (t (L.subsequence i)) z w < A' / 4} ∧
      ∀ s ∈ Icc (t (L.subsequence i)) (X (L.subsequence i)).time,
        ∀ w : (X (L.subsequence i)).data.M,
          weakBckwdsDevDist (X (L.subsequence i)) (t (L.subsequence i)) z w < A' →
          Real.sqrt (normSq0S ((X (L.subsequence i)).data.S.base.metric s) w 4
            ((X (L.subsequence i)).data.S.base.rm04 s w)) ≤ 1

/-- **(K1-b) The `P*`-containment on one row** (Bamler III, line 7285; Bamler I,
`Cor_P_sub_Pvar` (b) and `Prop_Var_location_Ric_bound`). For `finrank E > 0` there is `A'₀`
such that for `A' ≥ A'₀`, on every row with a regular kernel slab, at a slice `s` of age
`T - s ∈ [1, 2]`: if `|Rm|(g_{s'}) ≤ 1` on `B_s(z, A')` for all `s' ∈ [s, T]` and
`ν_{x,T; s}(B_s(z, A'/4)) ≥ 4/5`, then `d_s(x, z) < A'/2`.

*Why true.* With `q = √(Hₙ τ)` and an `Hₙ`-centre `c` of `(x, T)` at `s`, Markov gives
`d_s(z, c) < A'/4 + 2q` (as in (K2)), so `d_{W₁}^{g_s}(ν_{x,T; s}, δ_z) ≤ A'/4 + (A'/4 + 3q)/5
+ q ≤ 0.3 A' + 2q`: `(x, T) ∈ P*(z, s; 0.3A' + 2q, T - s)`. Bamler I's proof of Cor 9.6 (b)
(lines 2085–2106, `T⁻ = 0`, `K = K(n)` from `|Rm| ≤ 1`, `T ≤ 2`): by continuity in the time
`T' ∈ [0, T - s]`, `P*(z, s; a, T') ⊂ P(z, s; A'/2, T')` with `a = 0.3A' + 2q`, since each
`(x₁, t₁)` there has `P(x₁, t₁; 1, -(t₁ - s)) ⊂ B_s(z, A') × [s, T]` (distance distortion,
`A'/2 + e^{2K} ≤ A'`) and then Prop 9.5 gives `d_s(z, x₁) ≤ a + C(n) < A'/2` for
`A' ≥ A'₀(n)`; the improvement is strict. Take `(x₁, t₁) = (x, T)`.

*Refute note.* Flat `ℝⁿ`: `d(x, z) = |∫ w dν - z| ≤ ∫ |w - z| dν ≤ A'/4 + (stuff)/5`. Without
the curvature hypothesis it fails (the kernel of a point beyond a neck can sit across it). -/
def WeakBckwdsDevFarPStarContainmentStatement (E : Type uE)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  0 < Module.finrank ℝ E →
  ∃ A'₀ : ℝ, ∀ A' : ℝ, A'₀ ≤ A' →
  ∀ X : ClosedUnitRicciSource.{u} E, Icc X.kernelStart X.time ⊆ X.domain.regular →
  ∀ s : ℝ, X.kernelStart ≤ s → X.time - s ∈ Icc (1 : ℝ) 2 →
  ∀ x z : X.data.M,
    (∀ s' ∈ Icc s X.time, ∀ w : X.data.M, weakBckwdsDevDist X s z w < A' →
      Real.sqrt (normSq0S (X.data.S.base.metric s') w 4 (X.data.S.base.rm04 s' w)) ≤ 1) →
    4 / 5 ≤ (conjugateKernelMeasure X.data.S.base.metric X.kernel X.time x s).real
      {w | weakBckwdsDevDist X s z w < A' / 4} →
    weakBckwdsDevDist X s x z < A' / 2

/-! ## The closure -/

/-- **(K1) over (K1-a) and (K1-b).** `A' = max (max A'₀ A'₁) 1`, `A₀` from (K1-a) at `A'`;
(K1-b) at the slice gives `d_t(x', z) < A'/2 ≤ A'`, and the mass `≥ 4/5` on `B(z, A'/4)`
passes to `B(z, A')`. -/
theorem weakBckwdsDevFarKernelMassBall_of_children
    (ha : WeakBckwdsDevFarKernelFlatBallStatement.{u} E)
    (hb : WeakBckwdsDevFarPStarContainmentStatement.{u} E) :
    WeakBckwdsDevFarKernelMassBallStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL
  have hn : 0 < Module.finrank ℝ E := by rw [hdim]; omega
  obtain ⟨A'₀, hB⟩ := hb hn
  obtain ⟨A'₁, hA⟩ := ha n hdim h2n Y X D ε y U ψ hrows t ht L hL
  have h0 : A'₀ ≤ max (max A'₀ A'₁) 1 := (le_max_left _ _).trans (le_max_left _ _)
  have h1 : A'₁ ≤ max (max A'₀ A'₁) 1 := (le_max_right _ _).trans (le_max_left _ _)
  have hpos : (1 : ℝ) ≤ max (max A'₀ A'₁) 1 := le_max_right _ _
  obtain ⟨A₀, hC⟩ := hA _ h1
  have hσ : Tendsto L.subsequence atTop atTop := L.strictMono.tendsto_atTop
  refine ⟨A₀, max (max A'₀ A'₁) 1, fun A hAA R x' hx' => ?_⟩
  filter_upwards [hC A hAA R x' hx', hσ.eventually (hrows.eventually_slice ht)] with i hi hsl
  obtain ⟨z, hm, hcurv⟩ := hi
  have hd := hB _ h0 (X (L.subsequence i)) (hrows.regular _) (t (L.subsequence i)) hsl.1
    (ht _) (x' (L.subsequence i)) z hcurv hm
  refine ⟨z, by linarith, ?_⟩
  have := (X (L.subsequence i)).isKernel.isProbabilityMeasure_conjugate hsl.1
    (by linarith [(ht (L.subsequence i)).1]) le_rfl (x' (L.subsequence i))
  have hsub : {w | weakBckwdsDevDist (X (L.subsequence i)) (t (L.subsequence i)) z w <
      max (max A'₀ A'₁) 1 / 4} ⊆ {w | weakBckwdsDevDist (X (L.subsequence i))
        (t (L.subsequence i)) z w < max (max A'₀ A'₁) 1} := fun w hw => by
    simp only [mem_ofPred_eq] at hw ⊢
    linarith
  have hle := measureReal_mono (μ := conjugateKernelMeasure
    (X (L.subsequence i)).data.S.base.metric (X (L.subsequence i)).kernel
    (X (L.subsequence i)).time (x' (L.subsequence i)) (t (L.subsequence i))) hsub
  linarith

end RicciFlow.Bamler.Structure

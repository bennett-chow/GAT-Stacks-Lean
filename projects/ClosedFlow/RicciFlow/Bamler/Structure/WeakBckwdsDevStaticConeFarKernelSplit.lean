/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevStaticConeFarKernelProof

/-! # (KP) and (FC) over moment and pole children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
lines 7186–7199 (static split cone limit), 7244 (`ν_{x'ᵢ} → μ`), 7262–7281
(Claim `Cl_x_pp_no_expansion`); `Lem_splitting_map_HE_control_beyond` (l.6454, proof
l.6476–6489).

Neither (KP) nor (FC) follows from the far-point step (FP)
(`WeakBckwdsDevStaticConeFarPointLimitStatement`): (FP) takes `|yⱼ(s₀, z)| ≤ C` as a
hypothesis (it is (FC)'s conclusion) and returns charts of a radius `R` fixed before `A₀(R)`,
while (KP) needs a separation that grows like `A/2`. Both are split here instead.

* **(KP)** `WeakBckwdsDevStaticConeFarKernelPersistStatement` is closed over
  - (KP-lo) `WeakBckwdsDevStaticConeBaseMomentLowerStatement`: the first moments of the base
    kernel `ν_{x, T; s}` about far points do not drop by more than `B` from slice `t` back to
    slice `s₀ ∈ [T - 131, t]`;
  - (KP-up) `WeakBckwdsDevStaticConeFarMomentUpperStatement`: the far kernel `ν_{x', T; s₀}`
    stays within `B` (first moment) of any point near `ν_{x', T; t}`.

  Glue (`weakBckwdsDevStaticConeFarKernelPersist_of_children`): `z` an `H_n`-centre of
  `ν_{x', T; t}`; the witness at `s₀` is `h = -d_{s₀}(z, ·)`.
* **(FC)** `WeakBckwdsDevStaticConeFarCoordStatement` is closed over
  - (FC-H) `WeakBckwdsDevPoleHEControlStatement`, a row-level `C⁰` bound for heat solutions
    on the `W₁`-ball of radius `C` about `ν_{q, T; s₀}`, from an entropy lower bound and a
    second-moment bound at the pole `q` (Lane A's `HE` route at an arbitrary pole);
  - (FC-M) `WeakBckwdsDevStaticConeFarPoleMomentStatement`: entropy and second moments of the
    splitting map at the far pole `x'`, uniformly in `R`.

None of the four children, and no proof here, uses `LemWeakBckwdsPseudoStatement`, (WC1),
(WC2), (PW-S/P/R/W), (K′), (LR-P′), (D-K), (D), (K1)/(K1-a), (SC) or (FX); the only imported
results used are row-level (`H_n`-centres, `W₁` triangle and monotonicity).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open RicciFlow.Geometry.ModelChange RicciFlow.Bamler.Transport
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## The children of (KP) -/

variable (E) in
/-- **Child (KP-lo): base-kernel moments about far points persist backward** (Bamler III,
lines 7186–7199, 7275–7277). For a row-maximal cone limit `L` there are `B, A₀` such that for
every `D'`, eventually along `L`, every slice `s₀ ∈ [T - 131, t]` and every row point `q` with
`A₀ ≤ ∫ d_t(q, ·) dν_{x, T; t} ≤ D'` satisfy
`∫ d_t(q, ·) dν_{x, T; t} - B ≤ ∫ d_{s₀}(q, ·) dν_{x, T; s₀}`.

*Why true.* By contradiction and a sub-subsequence, the rows `𝔽`-converge on `[-131, -1]`
(relative to `Tₖ`) to the static split cone `(C(S¹_θ) × ℝⁿ⁻²) × ℝ₋`, `θ ∈ [2π e^{-Y}, 2π]`
(lines 7186–7199; Bamler II compactness), and `qₖ → q∞` in a compact part of the regular
region (`A₀` large keeps `q∞` off the axis, `D'` keeps it bounded). On the static cone
`ν_{x∞; s₀} = ∫ H_{t∞ - s₀}(w, ·) dν_{x∞; t∞}(w)` and `Δ d_w² ≤ 2n` (`RCD(0, n)`, `θ ≤ 2π`)
gives `∫ d(w, ·) dH_{t∞ - s₀}(w, ·) ≤ √(262 n)`, so
`∫ d(q∞, ·) dν_{x∞; s₀} ≥ ∫ d(q∞, ·) dν_{x∞; t∞} - √(262 n)`; `B = √(262 n) + 1` works on the
rows for large `k`. *Refute note:* static flat `ℝⁿ` rows: `ν_{x; s} = N(x, 2(T - s))`,
`∫|q - ·| dν` is increasing in `T - s`, so `B = 0`. -/
def WeakBckwdsDevStaticConeBaseMomentLowerStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∃ B A₀ : ℝ, ∀ D' : ℝ, ∀ᶠ k in atTop,
    ∀ s₀ ∈ Icc ((X (L.subsequence k)).time - 131) (t (L.subsequence k)),
    ∀ q : (X (L.subsequence k)).data.M,
      A₀ ≤ (∫ w, weakBckwdsDevDist (X (L.subsequence k)) (t (L.subsequence k)) q w
          ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
            (X (L.subsequence k)).kernel (X (L.subsequence k)).time
            (X (L.subsequence k)).data.basepoint (t (L.subsequence k)))) →
      (∫ w, weakBckwdsDevDist (X (L.subsequence k)) (t (L.subsequence k)) q w
          ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
            (X (L.subsequence k)).kernel (X (L.subsequence k)).time
            (X (L.subsequence k)).data.basepoint (t (L.subsequence k)))) ≤ D' →
      (∫ w, weakBckwdsDevDist (X (L.subsequence k)) (t (L.subsequence k)) q w
          ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
            (X (L.subsequence k)).kernel (X (L.subsequence k)).time
            (X (L.subsequence k)).data.basepoint (t (L.subsequence k)))) - B ≤
        ∫ w, weakBckwdsDevDist (X (L.subsequence k)) s₀ q w
          ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
            (X (L.subsequence k)).kernel (X (L.subsequence k)).time
            (X (L.subsequence k)).data.basepoint s₀)

variable (E) in
/-- **Child (KP-up): the far kernel stays near its slice-`t` points** (Bamler III, lines
7244, 7270–7277). For a row-maximal cone limit `L` and every `C₀` there are `B, A₁` such that
for `A ≥ A₁`, `R` and far points `x'ᵢ` as in (S1), eventually along `L`, every slice
`s₀ ∈ [T - 131, t]` and every row point `q` with `∫ d_t(q, ·) dν_{x', T; t} ≤ C₀` satisfy
`∫ d_{s₀}(q, ·) dν_{x', T; s₀} ≤ B`.

*Why true.* Along a sub-subsequence the rows `𝔽`-converge on `[-131, -1]` to the static split
cone and `ν_{x'ₖ} → μ` (line 7244); `qₖ → q∞` with `∫ d(q∞, ·) dμ_{t∞} ≤ C₀`, and `q∞` lies at
cone radius `≥ A/2 - C₀'` (line 7275), in the flat static regular part. On the static cone
`μ_{s₀} = ∫ H_{t∞ - s₀}(w, ·) dμ_{t∞}(w)` and `Δ d_w² ≤ 2n` give
`∫ d(q∞, ·) dμ_{s₀} ≤ C₀ + √(262 n)`; `B = C₀ + √(262 n) + 1` works on the rows for large `k`.
*Refute note:* static flat `ℝⁿ`: `∫ |q - ·| dN(x', 2(T - s₀)) ≤ |q - x'| + √(2n (T - s₀))`
and `|q - x'| ≤ C₀`, so `B = C₀ + √(262 n)`. -/
def WeakBckwdsDevStaticConeFarMomentUpperStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ C₀ : ℝ, ∃ B A₁ : ℝ, ∀ A : ℝ, A₁ ≤ A → ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      WeakBckwdsDevKernelFar (X i) (t i) A (x' i) ∧ ∀ j, y i j (X i).time (x' i) = 0) →
    ∀ᶠ k in atTop,
    ∀ s₀ ∈ Icc ((X (L.subsequence k)).time - 131) (t (L.subsequence k)),
    ∀ q : (X (L.subsequence k)).data.M,
      (∫ w, weakBckwdsDevDist (X (L.subsequence k)) (t (L.subsequence k)) q w
          ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
            (X (L.subsequence k)).kernel (X (L.subsequence k)).time
            (x' (L.subsequence k)) (t (L.subsequence k)))) ≤ C₀ →
      (∫ w, weakBckwdsDevDist (X (L.subsequence k)) s₀ q w
          ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
            (X (L.subsequence k)).kernel (X (L.subsequence k)).time
            (x' (L.subsequence k)) s₀)) ≤ B

/-! ## The children of (FC) -/

variable (E) in
/-- **Child (FC-H): `C⁰` control of heat solutions near the kernel of an arbitrary pole**
(Bamler III, `Lem_splitting_map_HE_control_beyond`, l.6454, proof l.6476–6489, at the pole
`(q, T)`). For every `A, C` there is `D₀ ≥ 131`, and for every `Cm` a `Cb`, such that on one
closed Ricci flow `X`, regular on `[T - D₀, T]` with kernel slab starting before `T - D₀`,
smooth heat solutions `yⱼ` on `[T - D₀, T]` with `𝒩_{q, T}(1) ≥ -A` and
`∫ yⱼ(s)² dν_{q, T; s} ≤ Cm` for `s ∈ [T - D₀, T]` satisfy `|yⱼ(s₀, z)| ≤ Cb` whenever
`s₀ ∈ [T - 131, T - 1]` and `∫ d_{s₀}(z, ·) dν_{q, T; s₀} ≤ C`.

*Why true (Lane A's `HE` route, proved at the basepoint in `weakBckwdsDevSplitHEControl`).*
`(z, s₀) ∈ P*(q, T; C, …)`. At `s₁ = s₀ - τ`, `τ = 12 κ(n) (1 + C)²`, `D₀ = 132 + τ`: the
reproduction formula `yⱼ(s₀, z) = ∫ yⱼ(s₁) dν_{z, s₀; s₁}`, the weighted comparison
`dν_{z, s₀; s₁} ≤ C_w e^{f/4} dν_{q, T; s₁}` (`weighted_kernel_measure_comparison_bound`, entropy
input `𝒩_{q,T}(T - s₁) ≥ -A - C(n, D₀)` by `pointedNashEntropy_two_scale` and the scalar lower
bound), Young, `∫ yⱼ(s₁)² dν_{q; s₁} ≤ Cm` and `∫ e^{f/2} dν_{q; s₁} ≤ eⁿ`:
`|yⱼ(s₀, z)| ≤ C_w(n, A, C) √Cm e^{n/2}`. *Refute note:* flat `ℝⁿ`, `q = 0`, linear `y` of
slope one: `Cm = 2 D₀`, `|y(z)| ≤ |z| ≤ C + √(262 n)`. -/
def WeakBckwdsDevPoleHEControlStatement : Prop :=
  0 < Module.finrank ℝ E →
  ∀ A C : ℝ, ∃ D₀ : ℝ, 131 ≤ D₀ ∧ ∀ Cm : ℝ, ∃ Cb : ℝ,
    ∀ (X : ClosedUnitRicciSource.{u} E) {k : ℕ} (y : Fin k → ℝ → X.data.M → ℝ) (q : X.data.M),
    Icc (X.time - D₀) X.time ⊆ X.domain.regular →
    X.kernelStart ≤ X.time - D₀ →
    (∀ j, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (y j))
      (Icc (X.time - D₀) X.time ×ˢ univ)) →
    (∀ j, ∀ s ∈ Icc (X.time - D₀) X.time, ∀ x,
      HasDerivWithinAt (fun s => y j s x) (sliceLaplacian X.data.S.base.metric s (y j s) x)
        (Icc (X.time - D₀) X.time) s) →
    -A ≤ pointedNashEntropy X.data.S.base.metric X.kernel (X.time - 1) X.time q →
    (∀ j, ∀ s ∈ Icc (X.time - D₀) X.time,
      (∫ w, y j s w ^ 2 ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel X.time q s))
        ≤ Cm) →
    ∀ s₀ ∈ Icc (X.time - 131) (X.time - 1), ∀ z : X.data.M,
      (∫ w, weakBckwdsDevDist X s₀ z w
          ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel X.time q s₀)) ≤ C →
      ∀ j, |y j s₀ z| ≤ Cb

variable (E) in
/-- **Child (FC-M): entropy and second moments at the far pole** (Bamler III, lines
7244, 7270–7277; `Prop_properties_splitting_map`, l.3824). For a row-maximal cone limit `L`
there is `A'`, and for every `D₀` there are `Cm, A₁`, such that for `A ≥ A₁`, `R` and far
points `x'ᵢ` as in (S1), eventually along `L`, `𝒩_{x', T}(1) ≥ -A'` and
`∫ yⱼ(s)² dν_{x', T; s} ≤ Cm` for `s ∈ [T - D₀, T]`.

*Why true.* Entropy: `τ ↦ 𝒩_{x', T}(τ)` is nonincreasing, `𝒩_{x}(τ) ≥ -Y - 1` on
`[1, εₖ⁻¹]` by almost-selfsimilarity, and `|𝒩_{x'}(τ) - 𝒩_{x}(τ)| ≤ C(n) R / √τ` at
`τ ≫ R²`, so `A' = Y + 2` for large `k`. Moments: `∫ yⱼ(s) dν_{x', T; s} = yⱼ(T, x') = 0` and
`∫ yⱼ(s)² dν_{x'; s} = 2 ∫_s^T ∫ |∇yⱼ|² dν_{x'}`; `|∇yⱼ|²` is a subsolution, so the inner
integral is bounded by its value at `T - τ`, `τ ≫ R²`, where the kernel comparison with
`ν_{x, T}` has constants depending only on `(n, Y)` and the strong splitting bounds give
`∫ |∇yⱼ|⁴ dν_{x, T; T - τ} ≤ C(n)`; so `Cm = C(n, Y) D₀` (in the limit: the `ℝⁿ⁻²` factor is
an isometric split, `Cm ≈ 2 D₀`). *Refute note:* flat `ℝⁿ`, linear `y`, `y(x') = 0`:
`∫ y² dN(x', 2(T - s)) = 2(T - s) ≤ 2 D₀`. -/
def WeakBckwdsDevStaticConeFarPoleMomentStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∃ A' : ℝ, ∀ D₀ : ℝ, ∃ Cm A₁ : ℝ, ∀ A : ℝ, A₁ ≤ A → ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      WeakBckwdsDevKernelFar (X i) (t i) A (x' i) ∧ ∀ j, y i j (X i).time (x' i) = 0) →
    ∀ᶠ k in atTop,
      -A' ≤ pointedNashEntropy (X (L.subsequence k)).data.S.base.metric
        (X (L.subsequence k)).kernel ((X (L.subsequence k)).time - 1)
        (X (L.subsequence k)).time (x' (L.subsequence k)) ∧
      ∀ j, ∀ s ∈ Icc ((X (L.subsequence k)).time - D₀) (X (L.subsequence k)).time,
        (∫ w, y (L.subsequence k) j s w ^ 2
          ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
            (X (L.subsequence k)).kernel (X (L.subsequence k)).time
            (x' (L.subsequence k)) s)) ≤ Cm

/-! ## (KP) over (KP-lo) and (KP-up) -/

/-- `w ↦ -d_s(z, w)` is `1`-Lipschitz for `d_s`. -/
theorem abs_neg_weakBckwdsDevDist_sub_le (X : ClosedUnitRicciSource.{u} E) (s : ℝ)
    (z a b : X.data.M) :
    |-weakBckwdsDevDist X s z a - -weakBckwdsDevDist X s z b| ≤ weakBckwdsDevDist X s a b := by
  let : PseudoMetricSpace X.data.M := (X.data.S.base.metric s).toPseudoMetricSpace
  change |-dist z a - -dist z b| ≤ dist a b
  rw [show -dist z a - -dist z b = dist b z - dist a z by rw [dist_comm z a, dist_comm z b]; ring,
    abs_sub_comm]
  exact abs_dist_sub_le a b z

/-- **(KP) over (KP-lo) and (KP-up).** With `C₀ = √(2 H_n)`, `B = C₀ + B_lo + B_up` and
`A₁ = max (A₀ + C₀) (max A_up 0)`: at the slice `t` take an `H_n`-centre `z` of `ν_{x', T; t}`,
so `∫ d_t(z, ·) dν_{x'} ≤ C₀`, `∫ d_t(z, ·) dν_x ≥ A - C₀` (the far witness and the `W₁`
triangle) and `∫ d_t(z, ·) dν_x ≤ R + C₀` (`W₁` monotonicity); at `s₀` the witness
`h = -d_{s₀}(z, ·)` separates by `(A - C₀ - B_lo) - B_up ≥ A/2 - B`. -/
theorem weakBckwdsDevStaticConeFarKernelPersist_of_children
    (hlo : WeakBckwdsDevStaticConeBaseMomentLowerStatement.{u} E)
    (hup : WeakBckwdsDevStaticConeFarMomentUpperStatement.{u} E) :
    WeakBckwdsDevStaticConeFarKernelPersistStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL
  have hn : 0 < Module.finrank ℝ E := by rw [hdim]; omega
  set C₀ := Real.sqrt (Hn (Module.finrank ℝ E) * 2) with hC₀
  obtain ⟨B₀, A₀, hlo'⟩ := hlo n hdim h2n Y X D ε y U ψ hrows t ht L hL
  obtain ⟨B₁, A₂, hup'⟩ := hup n hdim h2n Y X D ε y U ψ hrows t ht L hL C₀
  refine ⟨C₀ + B₀ + B₁, max (A₀ + C₀) (max A₂ 0), fun A hA R x' hx' => ?_⟩
  have hA0 : A₀ + C₀ ≤ A := le_trans (le_max_left _ _) hA
  have hA2 : A₂ ≤ A := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hA
  have hApos : 0 ≤ A := le_trans ((le_max_right _ _).trans (le_max_right _ _)) hA
  filter_upwards [hlo' (R + C₀), hup' A hA2 R x' hx',
    L.strictMono.tendsto_atTop.eventually hx',
    L.strictMono.tendsto_atTop.eventually (hrows.window_tendsto.eventually_ge_atTop 131)]
    with k hlok hupk hx'k hwin s₀ hs₀
  set i := L.subsequence k
  have hts := ht i
  have hat : (X i).kernelStart ≤ t i := by
    linarith [hrows.kernel_start i, hts.2, hwin]
  have htT : t i ≤ (X i).time := by linarith [hts.1]
  obtain ⟨z, hz⟩ := (X i).exists_isHnCenter_of_regular hn (hrows.regular i) hat htT (x' i)
  -- `∫ d_t(z, ·) dν_{x'; t} ≤ C₀`
  have hzx' : (∫ w, weakBckwdsDevDist (X i) (t i) z w
      ∂(conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time (x' i) (t i)))
        ≤ C₀ := by
    have h1 := weakBckwdsDevDist_integral_le_of_isHnCenter (X i) hat (c := z) hz
    have h0 : weakBckwdsDevDist (X i) (t i) z z = 0 := by
      simp only [weakBckwdsDevDist, riemannianEDistOf_self, ENNReal.toReal_zero]
    rw [h0, zero_add] at h1
    exact h1.trans (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left (by linarith [hts.2]) (Hn_pos _).le))
  -- the slice-`t` lower and upper bounds against `ν_{x; t}`
  have hlo_t := le_integral_add_of_weakBckwdsDevKernelFar (X i) hat htT hx'k.2.1 z
  have hup_t := weakBckwdsDevDist_integral_le_add_dist (X i) (hrows.regular i) hat htT
    (X i).data.basepoint (x' i) z
  have hfar_z : A₀ ≤ ∫ w, weakBckwdsDevDist (X i) (t i) z w
      ∂(conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
        (X i).data.basepoint (t i)) := by linarith
  have hnear_z : (∫ w, weakBckwdsDevDist (X i) (t i) z w
      ∂(conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
        (X i).data.basepoint (t i))) ≤ R + C₀ := by linarith [hx'k.1]
  have hL0 := hlok s₀ hs₀ z hfar_z hnear_z
  have hU0 := hupk s₀ hs₀ z hzx'
  refine ⟨fun w => -weakBckwdsDevDist (X i) s₀ z w,
    fun a b => abs_neg_weakBckwdsDevDist_sub_le (X i) s₀ z a b, ?_⟩
  simp only [integral_neg]
  linarith

/-! ## (FC) over (FC-H) and (FC-M) -/

/-- **(FC) over (FC-H) and (FC-M).** Given `C`, take `A'` from (FC-M), `D₀` from (FC-H) at
`(A', C)`, then `Cm, A₁` from (FC-M) at `D₀` and `Cb` from (FC-H) at `Cm`; eventually
`Dᵢ ≥ D₀`, so (FC-H) applies on the row `X_{L k}` with the pole `x'`. `s₀ ≤ t ≤ T - 1`. -/
theorem weakBckwdsDevStaticConeFarCoord_of_children
    (hH : WeakBckwdsDevPoleHEControlStatement.{u} E)
    (hM : WeakBckwdsDevStaticConeFarPoleMomentStatement.{u} E) :
    WeakBckwdsDevStaticConeFarCoordStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL C
  have hn : 0 < Module.finrank ℝ E := by rw [hdim]; omega
  obtain ⟨A', hM'⟩ := hM n hdim h2n Y X D ε y U ψ hrows t ht L hL
  obtain ⟨D₀, -, hH'⟩ := hH hn A' C
  obtain ⟨Cm, A₁, hM''⟩ := hM' D₀
  obtain ⟨Cb, hHb⟩ := hH' Cm
  refine ⟨Cb, A₁, fun A hA R x' hx' => ?_⟩
  filter_upwards [hM'' A hA R x' hx',
    L.strictMono.tendsto_atTop.eventually (hrows.window_tendsto.eventually_ge_atTop D₀)]
    with k hk hwin s₀ hs₀ z hz j
  have hts := ht (L.subsequence k)
  have hks : (X (L.subsequence k)).kernelStart ≤ (X (L.subsequence k)).time - D₀ := by
    linarith [hrows.kernel_start (L.subsequence k), hwin]
  have hsub : Icc ((X (L.subsequence k)).time - D₀) (X (L.subsequence k)).time ⊆
      Icc ((X (L.subsequence k)).time - D (L.subsequence k)) (X (L.subsequence k)).time :=
    Icc_subset_Icc (by linarith) le_rfl
  exact hHb (X (L.subsequence k)) (y (L.subsequence k)) (x' (L.subsequence k))
    ((Icc_subset_Icc hks le_rfl).trans (hrows.regular _)) hks
    (fun j => (hrows.smooth _ j).mono (prod_mono hsub Subset.rfl))
    (fun j s hs x => (hrows.heat _ j s (hsub hs) x).mono hsub)
    hk.1 hk.2 s₀ ⟨hs₀.1, by linarith [hs₀.2, hts.1]⟩ z hz j

end RicciFlow.Bamler.Structure

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceRadiusTailLevelTwoProof
import RicciFlow.Bamler.Structure.ConeLimitRowRadialSplitting

/-! # The two level-two radius-tail children, over row sub-children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Thm_limit_from_almost_cone`
(lines 5742–5856), case `k = n - Δ = 2`.

* `RowSliceSmallRadialTailLevelTwoStatement` is proved over one row child,
  `RowSliceRadialTestLevelTwoStatement`: the tested radial identity
  `∫ Δ_f ψ_a(q) dν ≈ 0` for the explicit concave profile `ψ_a' = 1 / (a + σ_a)`,
  `σ_a x = (x + √(x² + a²)) / 2`. The generator `4 q ψ_a'' + (4 - q / τ) ψ_a'` is
  `≥ -1` everywhere and `≥ 4 / (9 a) - 1` on `{q ≤ a}`, so Markov gives `ν{q ≤ a} ≤ 9 a / 2`.
* `RowSliceRadiusClaimTailLevelTwoStatement` is proved over two row children, through the
  proved row proposition `IsStrongSplittingMap.exists_strongSplittingMap_succ_of_almostRadial`
  (`Prop_extending_splitting_maps_almost_radial`) and alternative (ii) of the working
  assumption at `Δ = 2` (static and strongly `3`-split):
  `RowSliceClaimGoodSetLevelTwoStatement` (transport ball, entropy floor and staticity at the
  re-pointed slice points, off small mass) and `RowSliceClaimRadialMassLevelTwoStatement`
  (`eq_intint_bigger_la2` at the slice points with `q > s`, off small mass).

None of the children mentions the row-maximal slice, the split cone limit or a limit.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Transport
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## The radial test profile -/

/-- The smooth positive increasing shift `σ_a x = (x + √(x² + a²)) / 2`, with
`σ_a' = σ_a / √(x² + a²)` and `σ_a(x) (√(x² + a²) - x) = a² / 2`. -/
def radialTestShift (a x : ℝ) : ℝ := (x + Real.sqrt (x ^ 2 + a ^ 2)) / 2

/-- The radial generator `L_τ ψ_a (x) = 4 x ψ_a''(x) + (4 - x / τ) ψ_a'(x)` of the profile
`ψ_a' = 1 / (a + σ_a)`, `ψ_a'' = -σ_a' / (a + σ_a)²`. On the model `ℝ² × C(N)`, where `q = r²`
on the cone factor has law `Exp(4τ)` under the Gaussian, its mean is zero. -/
def radialTestGenerator (a τ x : ℝ) : ℝ :=
  4 * x * (-(radialTestShift a x / Real.sqrt (x ^ 2 + a ^ 2)) / (a + radialTestShift a x) ^ 2) +
    (4 - x / τ) / (a + radialTestShift a x)

/-- The pointwise bounds of the radial generator: `≥ -1` everywhere, and `≥ 4 / (9 a) - 1`
on `x ≤ a`, for `a > 0` and `τ ≥ 1`. -/
theorem radialTestGenerator_bounds {a τ x : ℝ} (ha : 0 < a) (hτ : 1 ≤ τ) :
    -1 + (if x ≤ a then 4 / (9 * a) else 0) ≤ radialTestGenerator a τ x := by
  set u := Real.sqrt (x ^ 2 + a ^ 2) with hu
  have hu2 : u ^ 2 = x ^ 2 + a ^ 2 := Real.sq_sqrt (by positivity)
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hua : a ≤ u := by nlinarith [sq_nonneg x]
  have hupos : 0 < u := ha.trans_le hua
  have hux : x < u := by nlinarith [sq_nonneg (u - x), sq_nonneg (u + x)]
  have hunx : -x < u := by nlinarith [sq_nonneg (u - x), sq_nonneg (u + x)]
  set σ := radialTestShift a x with hσdef
  have hσ : σ = (x + u) / 2 := rfl
  have hσpos : 0 < σ := by rw [hσ]; linarith
  have hσx : x ≤ σ := by rw [hσ]; linarith
  have hprod : σ * (u - x) = a ^ 2 / 2 := by rw [hσ]; linear_combination hu2 / 2
  set D := a + σ with hD
  have hDpos : 0 < D := by rw [hD]; linarith
  have hnum : 4 * D * u - 4 * x * σ = 4 * a * u + 2 * a ^ 2 := by
    rw [hD]; linear_combination 4 * hprod
  have hform : radialTestGenerator a τ x =
      (4 * D * u - 4 * x * σ) / (u * D ^ 2) - x / (τ * D) := by
    have hτ0 : τ ≠ 0 := by positivity
    simp only [radialTestGenerator, ← hu, ← hσdef, ← hD]
    field_simp
    ring
  rw [hform, hnum]
  have hfirst : 4 * a / D ^ 2 ≤ (4 * a * u + 2 * a ^ 2) / (u * D ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg a, sq_nonneg D, mul_pos hupos (pow_pos hDpos 2)]
  have hsecond : x / (τ * D) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  have hpos : 0 ≤ 4 * a / D ^ 2 := by positivity
  split_ifs with hxa
  · have hD3 : D ≤ 3 * a := by
      rcases le_total x 0 with hx0 | hx0
      · have h1 : a ≤ u - x := by linarith
        have h2 : σ ≤ a / 2 := by
          by_contra h
          nlinarith [mul_le_mul_of_nonneg_left h1 hσpos.le, not_le.mp h]
        rw [hD]; linarith
      · have h1 : u ≤ 2 * a := by nlinarith
        rw [hD, hσ]; linarith
    have h3 : 4 / (9 * a) ≤ 4 * a / D ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul hD3 hD3 hDpos.le (by linarith)]
    linarith
  · linarith

/-! ## The small-`q` tail -/

/-- **The tested radial identity on the rows at `k = 2`** (Bamler III, `RF-30-arxiv-2.tex`,
`Prop_construction_almost_radial` and `eq_q_infty_idenitities`, line 5751, with the
volume computation of `eq_vol_link`, lines 5838–5856). Along `(2, δᵢ, 1)`-split, static and
selfsimilar rows with `δᵢ → 0`, for every `a > 0` and `ε > 0`, the slices of age
`τᵢ ∈ [1, 2]` eventually satisfy `∫ L_{τᵢ} ψ_a(qᵢ) dν ≤ ε`, with the integrand integrable.

Why it is true. `ν = (4πτ)^{-n/2} e^{-f} dg` on a closed slice, so `∫ Δ_f (ψ_a ∘ q) dν = 0`
exactly, and `Δ_f (ψ_a ∘ q) = ψ_a'(q) Δ_f q + ψ_a''(q) |∇q|²`. Hence
`∫ L_τ ψ_a(q) dν = ∫ ψ_a'(q) (4 - q/τ - Δ_f q) dν + ∫ ψ_a''(q) (4 q - |∇q|²) dν`, bounded by
`a⁻¹ ‖Δ_f q - 2(n - k) + q/τ‖_{L¹(ν)} + a⁻² ‖|∇q|² - 4q‖_{L¹(ν)}` (`0 < ψ_a' ≤ 1/a`,
`|ψ_a''| ≤ 1/a²`). Both norms tend to zero by the almost radial estimates
(`Prop_construction_almost_radial`), with the slicewise selfsimilarity and staticity
bounds. Integrability: `q` is continuous on the closed slice and the integrand is continuous.
On the model `ℝ² × C(N)` the integral is exactly zero (`q ∼ Exp(4τ)`). It does not use `r_Rm`
or the working assumption. -/
def RowSliceRadialTestLevelTwoStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ), SplitStaticRows 2 A X δ y →
  (∀ i, (X i).time = 0) →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ a : ℝ, 0 < a → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
    Integrable (fun x => radialTestGenerator a ((X i).time - t i)
        (almostRadialPotential (X i).data.S.base.metric (X i).kernel (X i).time 1
          (X i).data.basepoint (y i) (t i) x))
      (conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
        (X i).data.basepoint (t i)) ∧
    ∫ x, radialTestGenerator a ((X i).time - t i)
        (almostRadialPotential (X i).data.S.base.metric (X i).kernel (X i).time 1
          (X i).data.basepoint (y i) (t i) x)
      ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
        (X i).data.basepoint (t i) ≤ ε

/-- **The small-`q` tail over the tested radial identity.** With `a = η / 5` and `ε = 1`,
Markov's inequality for `L ψ_a(q) + 1 ≥ 0`, which is `≥ 4 / (9a)` on `{q ≤ a}`, gives
`ν{q ≤ a} ≤ 9 a / 2 < η`. -/
theorem rowSliceSmallRadialTailLevelTwo_of_test
    (htest : RowSliceRadialTestLevelTwoStatement.{u} E) :
    RowSliceSmallRadialTailLevelTwoStatement.{u} E := by
  intro hdim _hWA A X δ y hrows htime hself t hage η hη
  have ha : 0 < η / 5 := by positivity
  refine ⟨η / 5, ha, (htest hdim A X δ y hrows htime hself t hage (η / 5) ha 1
    one_pos).mono fun i hi => ?_⟩
  set ν := conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
    (X i).data.basepoint (t i) with hν
  have : IsProbabilityMeasure ν :=
    (X i).isKernel.isProbabilityMeasure_conjugate
      (hrows.kernelStart_lt_slice hage i).le (by linarith [(hage i).1]) le_rfl _
  set q := almostRadialPotential (X i).data.S.base.metric (X i).kernel (X i).time 1
    (X i).data.basepoint (y i) (t i) with hq
  set τ := (X i).time - t i with hτ
  have hτ1 : 1 ≤ τ := (hage i).1
  have hFint : Integrable (fun x => radialTestGenerator (η / 5) τ (q x) + 1) ν :=
    hi.1.add (integrable_const 1)
  have hFnn : 0 ≤ᵐ[ν] fun x => radialTestGenerator (η / 5) τ (q x) + 1 :=
    Eventually.of_forall fun x => by
      have h := radialTestGenerator_bounds (x := q x) ha hτ1
      have h0 : (0 : ℝ) ≤ if q x ≤ η / 5 then 4 / (9 * (η / 5)) else 0 := by
        split_ifs <;> positivity
      simp only [Pi.zero_apply]
      linarith
  have hFle : ∫ x, (radialTestGenerator (η / 5) τ (q x) + 1) ∂ν ≤ 2 := by
    rw [integral_add hi.1 (integrable_const 1)]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    linarith [hi.2]
  set c : ℝ := 4 / (9 * (η / 5)) with hc
  have hcpos : 0 < c := by positivity
  have hmarkov := mul_meas_ge_le_integral_of_nonneg hFnn hFint c
  have hsub : {x | q x ≤ η / 5} ⊆ {x | c ≤ radialTestGenerator (η / 5) τ (q x) + 1} := by
    intro x hx
    have h := radialTestGenerator_bounds (x := q x) ha hτ1
    have hx' : q x ≤ η / 5 := hx
    simp only [hx', ↓reduceIte] at h
    change c ≤ radialTestGenerator (η / 5) τ (q x) + 1
    linarith
  have hreal : ν.real {x | c ≤ radialTestGenerator (η / 5) τ (q x) + 1} ≤ η := by
    have h2 : c * ν.real {x | c ≤ radialTestGenerator (η / 5) τ (q x) + 1} ≤ 2 :=
      hmarkov.trans hFle
    have h3 : ν.real {x | c ≤ radialTestGenerator (η / 5) τ (q x) + 1} ≤ 2 / c := by
      rw [le_div_iff₀ hcpos]; linarith
    calc _ ≤ 2 / c := h3
      _ = 9 * η / 10 := by rw [hc]; field_simp; ring
      _ ≤ η := by linarith
  calc ν {x | q x ≤ η / 5}
        ≤ ν {x | c ≤ radialTestGenerator (η / 5) τ (q x) + 1} := measure_mono hsub
    _ = ENNReal.ofReal (ν.real {x | c ≤ radialTestGenerator (η / 5) τ (q x) + 1}) :=
      (ofReal_measureReal (by finiteness)).symm
    _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal hreal

/-! ## The Claim tail -/

/-- **Good re-pointed slice points** (Bamler III, `RF-30-arxiv-2.tex`, Claim in
`Thm_limit_from_almost_cone`, lines 5814–5817: `Lem_nu_Pstar_bound`, the almost
selfsimilarity with `Prop_NN_almost_constant_selfsimilar`, and the propagation of
staticity used for alternative (ii) of `Aspt_working_ass`). Along `(2, δᵢ, 1)`-split, static
and selfsimilar rows with `δᵢ → 0`, for every `η > 0` there are a transport radius `A'` and
an entropy bound `Y` such that for every `ε ∈ (0, 1)` and `r ∈ (0, 1]` the slices of age in
`[1, 2]` eventually give mass at most `η` to the points `x` that fail one of: `(x, tᵢ)` lies in
`P*(pole; A')`; `N_{x, tᵢ}(r²) ≥ -Y`; `(x, tᵢ)` is scale-normalized `(ε, r)`-static.

Why it is true. Mass outside `P*(pole; A')` at the slice is small for `A'` large
(`Lem_nu_Pstar_bound`). On `P*(pole; A')`, `N_{x,tᵢ}(r²) ≥ N_{x,tᵢ}(1) ≥ -Y(A, A')` by the
monotonicity of the Nash entropy in the scale and its oscillation bound in transport
distance, with `N_pole(τ) ≥ -A - 1` for `τ ∈ [1, 3]` by almost selfsimilarity. For staticity,
the scalar lower bound `R ≥ -δᵢ ≥ -ε r⁻²` is global on the pole's band; the Ricci energy and the
scalar mean (monotone in time, since `□R = 2|Ric|²`) at `x` average under `ν` to the pole's,
which are `≤ δᵢ → 0` (reproduction formula), so Markov bounds the failing mass; the time
window lies in the domain eventually (`SplitStaticRows.eventually_window`). -/
def RowSliceClaimGoodSetLevelTwoStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (hrows : SplitStaticRows 2 A X δ y),
  (∀ i, (X i).time = 0) →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  ∀ (t : ℕ → ℝ) (hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2),
  ∀ η : ℝ, 0 < η → ∃ A' Y : ℝ, ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioc (0 : ℝ) 1, ∀ᶠ i in atTop,
    conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
        (X i).data.basepoint (t i)
      {x | ¬ (hrows.slabSlicePoint hage i x ∈ transportBall (X i).data.S.base.metric
            (X i).kernel (X i).isKernel (hrows.slabPole i) A' ∧
          -Y ≤ pointedNashEntropy (X i).data.S.base.metric (X i).kernel (t i - r ^ 2) (t i) x ∧
          IsScaleNormalizedAlmostStatic (X i).data.S (X i).kernel (t i) ε r x)} ≤
      ENNReal.ofReal η

/-- **The averaged radial mass at slice points with `q > s`** (Bamler III,
`RF-30-arxiv-2.tex`, `eq_intint_bigger_la2`, line 5814, via
`Prop_extending_splitting_maps_almost_radial`, line 4210, closed window, and the local
concentration step at lines 5827–5828). Along `(2, δᵢ, 1)`-split, static and selfsimilar rows
with `δᵢ → 0`, for every `η > 0` and `s > 0` there is `ℓ ∈ (0, 1)` such that, with
`τ' = ℓ² / 32 = ℓ² / (8n)`, the slices of age in `[1, 2]` eventually give mass at most `η` to
the points `x` with `q(x) > s` and `τ'⁻¹ ∫_{tᵢ-2τ'}^{tᵢ-τ'} ∫ q₊ dν_{x,tᵢ;t} dt < ℓ²`.

Why it is true. Take `ℓ² ≤ s / 2`. By the reproduction formula,
`∫ |∫ q dν_{x,tᵢ;t} - q(x) - 2(n - k)(tᵢ - t)| dν(x) ≤ ∫_t^{tᵢ} ∫ |□q + 2(n - k)| dν dt'`,
which tends to zero by the almost radial estimates (`Prop_construction_almost_radial`;
on the model `q = |z|²` is static and `□q = -4`). So off a set of small mass,
`∫ q₊ dν_{x,tᵢ;t} ≥ ∫ q dν_{x,tᵢ;t} ≥ q(x) - s / 2 > s / 2 ≥ ℓ²` on the whole window. -/
def RowSliceClaimRadialMassLevelTwoStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ), SplitStaticRows 2 A X δ y →
  (∀ i, (X i).time = 0) →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ η : ℝ, 0 < η → ∀ s : ℝ, 0 < s → ∃ ℓ ∈ Ioo (0 : ℝ) 1, ∀ᶠ i in atTop,
    conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
        (X i).data.basepoint (t i)
      {x | s < almostRadialPotential (X i).data.S.base.metric (X i).kernel (X i).time 1
          (X i).data.basepoint (y i) (t i) x ∧
        (ℓ ^ 2 / 32)⁻¹ * ∫ σ in (t i - 2 * (ℓ ^ 2 / 32))..(t i - ℓ ^ 2 / 32),
          ∫ z, max (almostRadialPotential (X i).data.S.base.metric (X i).kernel (X i).time 1
            (X i).data.basepoint (y i) σ z) 0
          ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (t i) x σ < ℓ ^ 2} ≤
      ENNReal.ofReal η

/-- **The Claim tail over the two row children.** Off the two bad sets, a slice point with
`q > s` is strongly `3`-split at scale `r = β ℓ` with tolerance `ε`
(`exists_strongSplittingMap_succ_of_almostRadial`), static at that scale and has the entropy
floor; alternative (ii) of the working assumption at `Δ = 2` then gives `r_Rm ≥ ε r`. -/
theorem rowSliceRadiusClaimTailLevelTwo_of_children
    (hgood : RowSliceClaimGoodSetLevelTwoStatement.{u} E)
    (hmass : RowSliceClaimRadialMassLevelTwoStatement.{u} E) :
    RowSliceRadiusClaimTailLevelTwoStatement.{u} E := by
  intro hdim hWA A X δ y hrows htime hself t hage η hη s hs
  have _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨ℓ, hℓ, hB⟩ :=
    hmass hdim A X δ y hrows htime hself t hage (η / 2) (half_pos hη) s hs
  obtain ⟨A', Y, hA⟩ := hgood hdim A X δ y hrows htime hself t hage (η / 2) (half_pos hη)
  obtain ⟨ε₀, hε₀, hWAY⟩ := hWA Y
  set ε := min ε₀ (1 / 2) with hεdef
  have hε : ε ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min hε₀ (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  have hεle : ε ∈ Ioc (0 : ℝ) ε₀ := ⟨hε.1, min_le_left _ _⟩
  have hη' := splittingExtensionWeakTolerance_spec hε.1
  have hβspec := splittingExtensionScaleFactor_spec (Module.finrank ℝ E)
    ⟨hη'.1.1, hη'.1.2.trans (by norm_num)⟩
  set β := splittingExtensionScaleFactor (Module.finrank ℝ E)
    (splittingExtensionWeakTolerance ε) with hβdef
  have hβ : 0 < β := hβspec.1.1
  have hβ1 : β ≤ 1 := hβspec.1.2.trans (hη'.1.2.trans (by norm_num))
  set r := β * (ℓ * 1) with hrdef
  have hr : r ∈ Ioc (0 : ℝ) 1 := by
    refine ⟨mul_pos hβ (by linarith [hℓ.1]), ?_⟩
    rw [hrdef, mul_one]
    nlinarith [mul_le_mul hβ1 hℓ.2.le hℓ.1.le zero_le_one]
  refine ⟨ε * r, mul_pos hε.1 hr.1, ?_⟩
  have hthr := (splittingExtensionThreshold_spec (Module.finrank ℝ E) A A' hε.1 hℓ.1 hβ
    (show (0 : ℝ) < 1 / 32 by norm_num)).2.2.2.1
  have hδev : ∀ᶠ i in atTop, δ i <
      splittingExtensionThreshold (Module.finrank ℝ E) A A' ε ℓ β (1 / 32) :=
    hrows.tolerance_tendsto.eventually (gt_mem_nhds hthr)
  have hwin := hrows.eventually_window hage (φ := id) tendsto_id hε.1 r
  filter_upwards [hA ε hε r hr, hB, hδev, hwin] with i hAi hBi hδi hwi
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans
    ((add_le_add hBi hAi).trans_eq ?_))
  rotate_left
  · rw [← ENNReal.ofReal_add (half_pos hη).le (half_pos hη).le, add_halves]
  intro x hx
  obtain ⟨hrad, hq⟩ := hx
  by_contra hnot
  obtain ⟨hT, hE, hS⟩ := Classical.not_not.mp fun h => hnot (Or.inr h)
  have hmassx := not_lt.mp fun h => hnot (Or.inl ⟨hq, h⟩)
  have hτrange : ℓ ^ 2 / 32 ∈ Icc ((1 / 32) * (ℓ * 1) ^ 2)
      ((ℓ * 1) ^ 2 / (8 * (Module.finrank ℝ E : ℝ))) := by
    rw [hdim, mul_one]
    exact ⟨by linarith, by norm_num⟩
  have hanchor : -A ≤ pointedNashEntropy (X i).data.S.base.metric (X i).kernel
      ((X i).time - 1 ^ 2) (X i).time (X i).data.basepoint := by
    rw [one_pow]
    exact hrows.entropy i
  have hbefore : t i ≤ (X i).time - ε * 1 ^ 2 := by
    have h := (hage i).1
    rw [one_pow, mul_one]
    linarith [hε.2]
  have key := IsStrongSplittingMap.exists_strongSplittingMap_succ_of_almostRadial
    (p₀ := hrows.slabPole i) (p₁ := hrows.slabSlicePoint hage i x) (τ := ℓ ^ 2 / 32)
    (hrows.split i) (hself i) (hrows.static i) (X i).data.isSolution (X i).isKernel
    ((X i).data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular (hrows.regular i))
    (hrows.kernel_start i) (fun s hs => hrows.regular i ⟨hs.1.le, hs.2.le⟩)
    hε.1 hβ le_rfl hℓ (show (0 : ℝ) < 1 / 32 by norm_num) hδi.le hanchor hbefore hτrange
  obtain ⟨v, hv⟩ := key (by rw [mul_one]; exact hT) (by rw [mul_one]; exact hmassx)
  have hidx : ((Module.finrank ℝ E : ℤ) + 1 - ((2 : ℕ) : ℤ)).toNat = 2 + 1 := by
    omega
  have hsplit : IsStronglySplit (hrows.rowPointSource hage i x).data.S.base.metric
      (hrows.rowPointSource hage i x).kernel (hrows.rowPointSource hage i x).time ε r
      (hrows.rowPointSource hage i x).data.basepoint
      ((Module.finrank ℝ E : ℤ) + 1 - ((2 : ℕ) : ℤ)) := by
    unfold IsStronglySplit
    rw [hidx]
    exact ⟨v, hv⟩
  have hbound := hWAY ε hεle (hrows.rowPointSource hage i x) r hr.1 hwi.1 hwi.2 hE
    (Or.inr ⟨hS, hsplit⟩)
  exact absurd hbound (not_le.mpr hrad)

/-! ## Both children of the level-two radius tail -/

/-- **The level-two radius tail over the three row sub-children.** -/
theorem rowSliceRadiusTailLevelTwo_of_rowChildren
    (htest : RowSliceRadialTestLevelTwoStatement.{u} E)
    (hgood : RowSliceClaimGoodSetLevelTwoStatement.{u} E)
    (hmass : RowSliceClaimRadialMassLevelTwoStatement.{u} E) :
    RowSliceRadiusTailLevelTwoStatement.{u} E :=
  rowSliceRadiusTailLevelTwo_of_children (rowSliceRadiusClaimTailLevelTwo_of_children hgood hmass)
    (rowSliceSmallRadialTailLevelTwo_of_test htest)

end RicciFlow.Bamler.Structure

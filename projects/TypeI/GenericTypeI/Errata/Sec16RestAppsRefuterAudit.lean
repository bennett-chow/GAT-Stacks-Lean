module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Set.Countable
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Tactic

/-!
# Refuter audit of Section 16 (rest) and Appendices A--E: Lean-checked algebra

This file records the Lean-checked part of the adversarial audit of
`paper/generic-type-i.tex`, Section 16 lines 20902--27105 and Appendices A--E
lines 27115--29724.  It does not assert that the main theorem is false.  It
contains:

* the codimension bookkeeping of the corank strata in the proof of
  `thm:regular-morse` (Appendix B, lines 27234--27347);
* the sign algebra in the constant-mean-curvature area identities of
  Appendix C (`prop:area-cmc`, lines 27393--27447, and
  `cor:area-jacobi`, lines 27448--27502);
* the exponent identity `exp (-(1-lam)H) / (γ exp (lamH)) = exp (-H) / γ`
  used throughout Section 16 (`prop:short-forward`, lines 21407--21701,
  and the critical-window theorem, lines 21802--21980);
* the model weighted-Laplacian eigenfunction computation behind
  `prop:spectral-collar` (Appendix E, lines 29166--29228);
* the Lipschitz model at the end of Appendix A (lines 27224--27233),
  which shows that Lipschitz continuity alone gives no lower bound for
  the reciprocal running maximum.

The file uses only standard Lean axioms.  It contains no `sorry`, `admit`,
`axiom`, `native_decide`, `nolint`, heartbeat option, or linter option.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace GenericTypeI

/-! ## Appendix B: codimension of the corank strata

In the proof of `thm:regular-morse` the scalar two-jet bundle has dimension
`10` (value, three first derivatives, six second derivatives).  The stratum
`W_j` of jets with vanishing differential and Hessian of corank `j` is
asserted to have codimension `3 + j(j+1)/2`, for `1 ≤ j ≤ 3`.  The spacetime
domain has dimension `4`, and at a prescribed single time it has dimension
`3`.  The following definitions and theorems record exactly the arithmetic
used in the transversality count. -/

/-- The codimension `3 + j(j+1)/2` of the corank-`j` stratum `W_j` in the
scalar two-jet bundle, as displayed in the proof of `thm:regular-morse`
(`paper/generic-type-i.tex:27250--27256`). -/
def appBCodim (j : ℕ) : ℕ := 3 + j * (j + 1) / 2

/-- The spacetime dimension in the proof of `thm:regular-morse`. -/
def appBSpacetimeDim : ℕ := 4

/-- The dimension of the prescribed-time domain `M × {q}`. -/
def appBSliceDim : ℕ := 3

/-- `W_1` has codimension `4`, equal to the spacetime dimension. -/
theorem appB_codim_one : appBCodim 1 = appBSpacetimeDim := by
  norm_num [appBCodim, appBSpacetimeDim]

/-- `W_2` has codimension `6`, strictly larger than the spacetime dimension. -/
theorem appB_codim_two : appBSpacetimeDim < appBCodim 2 := by
  norm_num [appBCodim, appBSpacetimeDim]

/-- `W_3` has codimension `9`, strictly larger than the spacetime dimension. -/
theorem appB_codim_three : appBSpacetimeDim < appBCodim 3 := by
  norm_num [appBCodim, appBSpacetimeDim]

/-- At a prescribed single time the domain has dimension `3`; all three
strata have strictly larger codimension. -/
theorem appB_slice_all_strata :
    appBSliceDim < appBCodim 1 ∧ appBSliceDim < appBCodim 2 ∧
      appBSliceDim < appBCodim 3 := by
  norm_num [appBCodim, appBSliceDim]

/-- The transversality count in the proof of `thm:regular-morse`: the
codimension-`4` stratum meets a four-dimensional domain discretely, while
the two higher-codimension strata are avoided. -/
theorem appB_transversality_count :
    appBCodim 1 = appBSpacetimeDim ∧ appBSpacetimeDim < appBCodim 2 ∧
      appBSpacetimeDim < appBCodim 3 :=
  ⟨appB_codim_one, appB_codim_two, appB_codim_three⟩

/-! ## Appendix C: the sign algebra of the CMC area identities

With `A = |Σ|`, `E = <|∇ log φ|²> ≥ 0`, `C - 1 = <(φ-1)²/φ> ≥ 0`, and
`p = ∂_ℓ H`, the defect identity of `prop:area-cmc` reads

`(D_t - ∂_ℓ²)(A + 4πχ t) = A (E + (C-1) p)`.

The displayed inequality `(area-cmc-sign)` uses `C - 1 ≤ M²/(mμ)` and
replaces `(C-1) p` by `-K p_-`, where `p_- = max (-p) 0`.  The next two
lemmas isolate exactly this real-variable step. -/

/-- If `0 ≤ C - 1 ≤ K`, then `(C - 1) p ≥ -K max (-p) 0`.
This is the sign step from the defect identity to `(area-cmc-sign)`. -/
theorem appC_linear_term_lower_bound
    (C p K : ℝ) (hC0 : 0 ≤ C - 1) (hCK : C - 1 ≤ K) :
    -K * max (-p) 0 ≤ (C - 1) * p := by
  by_cases hp : 0 ≤ p
  · have hmax : max (-p) 0 = 0 := by
      rw [max_eq_right]
      linarith
    rw [hmax]
    nlinarith
  · have hp' : p ≤ 0 := le_of_not_ge hp
    have hmax : max (-p) 0 = -p := by
      rw [max_eq_left]
      linarith
    rw [hmax]
    nlinarith

/-- The inequality `(area-cmc-sign)` at the level of the right-hand side:
if `A > 0` and `0 ≤ C - 1 ≤ K`, then
`A (E - K max (-p) 0) ≤ A (E + (C - 1) p)`. -/
theorem appC_area_sign_algebra
    (A E C p K : ℝ) (hA : 0 < A) (hC0 : 0 ≤ C - 1)
    (hCK : C - 1 ≤ K) :
    A * (E - K * max (-p) 0) ≤ A * (E + (C - 1) * p) := by
  have hlin : -K * max (-p) 0 ≤ (C - 1) * p :=
    appC_linear_term_lower_bound C p K hC0 hCK
  have hinside : E - K * max (-p) 0 ≤ E + (C - 1) * p := by
    linarith
  exact mul_le_mul_of_nonneg_left hinside (le_of_lt hA)

/-- The integrand in `cor:area-jacobi` is nonnegative when the lowest
eigenvalue `lam` is nonnegative, the coefficient `C` is nonnegative and the
positive ground state has a nonnegative weighted average ratio
`<e φ> / <e>`. -/
theorem appC_jacobi_integrand_nonneg
    (C lam ephi e E : ℝ) (hC : 0 ≤ C) (hlam : 0 ≤ lam)
    (hephi : 0 ≤ ephi) (he : 0 < e) (_hE : 0 ≤ E) :
    0 ≤ C * lam * (ephi / e) + E := by
  positivity

/-! ## Section 16: the exponent normalization

`prop:short-forward` sets `d(s) = γ exp (lam s)`, `ν = 1 - lam`, and
`H = log (1/γ) - κ log log (1/γ)`.  The proof repeatedly uses
`exp (-ν H) / d(H) = exp (-H) / γ` and, at `H = log (1/γ)`, the value
`log (1/γ)^κ`.  The first identity is proved here for arbitrary `H`. -/

/-- The exact exponent identity behind the normalization in
`prop:short-forward`: with `d(s) = γ exp (lam s)` and `ν = 1 - lam`,
`exp (-ν H) / d(H) = exp (-H) / γ`. -/
theorem sec16_exp_neg_nu_div_scale
    (γ lam H : ℝ) (hγ : γ ≠ 0) :
    Real.exp (-(1 - lam) * H) / (γ * Real.exp (lam * H)) =
      Real.exp (-H) / γ := by
  have hexp : Real.exp (-(1 - lam) * H) =
      Real.exp (-H) * Real.exp (lam * H) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  field_simp [hγ, Real.exp_ne_zero]

/-- The logarithmic specialization of `sec16_exp_neg_nu_div_scale` used at
`H = log (1/γ)`: the normalized exponential is `1`, i.e.
`exp (-ν H) / d(H) = 1`. -/
theorem sec16_exp_neg_nu_div_scale_log
    (γ lam : ℝ) (hγ0 : 0 < γ) :
    Real.exp (-(1 - lam) * Real.log (1 / γ)) /
        (γ * Real.exp (lam * Real.log (1 / γ))) = 1 := by
  have hγ : γ ≠ 0 := ne_of_gt hγ0
  rw [sec16_exp_neg_nu_div_scale γ lam (Real.log (1 / γ)) hγ]
  have hlog : Real.exp (-Real.log (1 / γ)) = γ := by
    rw [one_div, Real.log_inv]
    simp [Real.exp_log hγ0]
  rw [hlog]
  field_simp [hγ]


/-! ## Section 16: the cubic and quartic coefficient algebra of
`cor:original-secants`

In part (b) of `cor:original-secants` the scalar profiles are compared by
expanding a translated cubic or quartic.  The following two lemmas record
the exact polynomial identities used there; the coefficient formulas in the
manuscript are obtained by reading off the displayed expansions. -/

/-- The translated cubic `c₁ P₃(x+t) - c₀ P₃(x) - A - Λ x`, with
`P₃(x) = x³ + 6x`, expands with the coefficients used in the proof of
`cor:original-secants` (`paper/generic-type-i.tex:25030--25045`). -/
theorem corOriginalSecants_cubic_expansion
    (c0 c1 t A Lam x : ℝ) :
    c1 * ((x + t) ^ 3 + 6 * (x + t)) - c0 * (x ^ 3 + 6 * x) -
        A - Lam * x =
      (c1 - c0) * x ^ 3 + (3 * c1 * t) * x ^ 2 +
        (6 * (c1 - c0) + 3 * c1 * t ^ 2 - Lam) * x +
        (c1 * t ^ 3 + 6 * c1 * t - A) := by
  ring

/-- The coefficient inverse used in the proof of `cor:original-secants`:
if the cubic coefficients of `Q` are `b₃ = c₁ - c₀`, `b₂ = 3 c₁ t`,
`b₁ = 6 (c₁ - c₀) + 3 c₁ t² - Λ`, `b₀ = c₁ t³ + 6 c₁ t - A`, then
`Λ = 6 b₃ + t b₂ - b₁` and `A = (2 + t²/3) b₂ - b₀`. -/
theorem corOriginalSecants_cubic_coefficient_inverse
    (c0 c1 t A Lam b0 b1 b2 b3 : ℝ)
    (h3 : b3 = c1 - c0) (h2 : b2 = 3 * c1 * t)
    (h1 : b1 = 6 * (c1 - c0) + 3 * c1 * t ^ 2 - Lam)
    (h0 : b0 = c1 * t ^ 3 + 6 * c1 * t - A) :
    Lam = 6 * b3 + t * b2 - b1 ∧
      A = (2 + t ^ 2 / 3) * b2 - b0 := by
  constructor
  · rw [h1, h3, h2]
    ring
  · rw [h0, h2]
    ring

/-- The reflected quartic `c₁ (x⁴ + 12x² - 36) - A - Λ (x² + 2)`
expands with the coefficients used in the proof of `cor:original-secants`
(`paper/generic-type-i.tex:24980--25000`). -/
theorem corOriginalSecants_quartic_expansion
    (c1 A Lam x : ℝ) :
    c1 * (x ^ 4 + 12 * x ^ 2 - 36) - A - Lam * (x ^ 2 + 2) =
      c1 * x ^ 4 + (12 * c1 - Lam) * x ^ 2 +
        (-36 * c1 - A - 2 * Lam) := by
  ring

/-- The coefficient inverse for the reflected quartic: with
`b₄ = c₁`, `b₂ = 12 c₁ - Λ`, `b₀ = -36 c₁ - A - 2Λ`, one has
`Λ = 12 b₄ - b₂` and `A = -60 b₄ + 2 b₂ - b₀`. -/
theorem corOriginalSecants_quartic_coefficient_inverse
    (c1 A Lam b0 b2 b4 : ℝ)
    (h4 : b4 = c1) (h2 : b2 = 12 * c1 - Lam)
    (h0 : b0 = -36 * c1 - A - 2 * Lam) :
    Lam = 12 * b4 - b2 ∧ A = -60 * b4 + 2 * b2 - b0 := by
  constructor
  · rw [h2, h4]
    ring
  · rw [h0, h2, h4]
    ring

/-! ## Appendix E: the model weighted-Laplacian eigenfunction

On the weighted line with `f'(x) = x/2`, the drift Laplacian is
`Δ_f u = u'' - (x/2) u'`.  The model first positive eigenfunction of
`-Δ_f` is `u(x) = x`, with `Δ_f x = -x/2`; this is the computation behind
the first-positive-eigenspace statement of `prop:spectral-collar`
(`paper/generic-type-i.tex:29166--29228`).  The next definition records
`Δ_f` on quadratic polynomials. -/

/-- The drift Laplacian `Δ_f u = u'' - (x/2) u'` on the quadratic
polynomial `a + b x + c x²`, with `f'(x) = x/2`. -/
def appEDriftLaplacianQuadratic (_a b c x : ℝ) : ℝ :=
  2 * c - (x / 2) * (b + 2 * c * x)

/-- On the constant polynomial `1`, `Δ_f 1 = 0`. -/
theorem appE_drift_one (x : ℝ) :
    appEDriftLaplacianQuadratic 1 0 0 x = 0 := by
  simp [appEDriftLaplacianQuadratic]

/-- The model first positive eigenfunction: `Δ_f x = -x/2`. -/
theorem appE_drift_x (x : ℝ) :
    appEDriftLaplacianQuadratic 0 1 0 x = -(1 / 2) * x := by
  simp [appEDriftLaplacianQuadratic]
  ring

/-- The reflected quadratic mode `x² - 2`: `Δ_f (x² - 2) = -(x² - 2)`.
This is the scalar weighted-Laplacian eigenvalue behind the `x² - 2`
profile; the tensor eigenvalue used in Section 16 is computed separately
by the Lichnerowicz operator. -/
theorem appE_drift_x_sq_sub_two (x : ℝ) :
    appEDriftLaplacianQuadratic (-2) 0 1 x = -(x ^ 2 - 2) := by
  simp [appEDriftLaplacianQuadratic]
  ring

/-! ## Appendix A: Lipschitz continuity alone gives no lower bound

The end of Appendix A (`paper/generic-type-i.tex:27224--27233`) notes that
Lipschitz continuity of the reciprocal running maximum does not give a
positive lower bound proportional to `T - t`; the example is
`t ↦ (1 - t)_+²`.  The following lemmas formalize that example. -/

/-- The model `t ↦ (max (1 - t) 0)^2` of the last paragraph of Appendix A. -/
def appAReciprocalModel (t : ℝ) : ℝ := (max (1 - t) 0) ^ 2

/-- The model is `2`-Lipschitz on `[0, ∞)`. -/
theorem appA_reciprocalModel_lipschitz
    (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |appAReciprocalModel s - appAReciprocalModel t| ≤ 2 * |s - t| := by
  set a := max (1 - s) 0
  set b := max (1 - t) 0
  have ha0 : 0 ≤ a := le_max_right _ _
  have hb0 : 0 ≤ b := le_max_right _ _
  have ha1 : a ≤ 1 := max_le (by linarith) (by norm_num)
  have hb1 : b ≤ 1 := max_le (by linarith) (by norm_num)
  have hdiff : |a - b| ≤ |s - t| := by
    have h := abs_max_sub_max_le_abs (1 - s) (1 - t) 0
    have h' : |a - b| ≤ |(1 - s) - (1 - t)| := by simpa [a, b] using h
    have h'' : |(1 - s) - (1 - t)| = |s - t| := by
      rw [show (1 - s) - (1 - t) = t - s by ring, abs_sub_comm]
    exact h'' ▸ h'
  have hsum : 0 ≤ a + b := by linarith
  have hsum2 : a + b ≤ 2 := by linarith
  calc
    |appAReciprocalModel s - appAReciprocalModel t|
        = |a ^ 2 - b ^ 2| := by simp [appAReciprocalModel, a, b]
    _ = |a - b| * (a + b) := by
          rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring]
          rw [abs_mul, abs_of_nonneg hsum]
    _ ≤ |s - t| * 2 := by
          exact mul_le_mul hdiff hsum2 (by linarith) (abs_nonneg _)
    _ = 2 * |s - t| := by ring

/-- The quotient of the model by `1 - t` tends to zero at `t = 1` from
below: for `t < 1`, `appAReciprocalModel t / (1 - t) = 1 - t`. -/
theorem appA_reciprocalModel_quotient (t : ℝ) (ht : t < 1) :
    appAReciprocalModel t / (1 - t) = 1 - t := by
  have hpos : 0 < 1 - t := by linarith
  have hmax : max (1 - t) 0 = 1 - t := max_eq_left (le_of_lt hpos)
  unfold appAReciprocalModel
  rw [hmax]
  field_simp [ne_of_gt hpos]

/-! ## Abstract audit predicates: the homology-test uniformity gap

The manuscript's homology test (`paper/generic-type-i.tex:6013--6030`) states its
thresholds `Q_*,L_*` for a fixed regular time range `[a,H]`.  The use in
`prop:genuine-type-ii-kernel-count` needs one fixed threshold for all late times.  The
following declarations record the exact logical distinction.  They are abstract: they do
not assert that the geometric thresholds of the homology test actually behave as the toy
family below. -/

/-- A family of positive pointwise thresholds, one for each regular horizon `H`. -/
def HomologyThresholdFamily (Qstar Lstar : ℝ → ℝ) : Prop :=
  ∀ H : ℝ, 0 < H → 0 < Qstar H ∧ 0 < Lstar H

/-- A uniform threshold independent of the regular horizon `H`.  This is the extra
statement that the kernel-count proof needs and the homology test does not state. -/
def HomologyUniformThreshold (Qstar Lstar : ℝ → ℝ) : Prop :=
  ∃ Q L : ℝ, 0 < Q ∧ 0 < L ∧
    ∀ H : ℝ, 0 < H → Qstar H ≤ Q ∧ Lstar H ≤ L

/-- Pointwise positivity does not imply a uniform positive lower/upper threshold.  The toy
family `H ↦ H+1` is positive at every horizon and unbounded. -/
theorem homology_pointwise_not_uniform :
    ∃ Qstar Lstar : ℝ → ℝ,
      HomologyThresholdFamily Qstar Lstar ∧
        ¬ HomologyUniformThreshold Qstar Lstar := by
  refine ⟨fun H => H + 1, fun H => H + 1, ?_, ?_⟩
  · intro H hH
    constructor <;> positivity
  · rintro ⟨Q, L, hQ, hL, hbound⟩
    have hfirst := (hbound (Q + 1) (by positivity)).1
    linarith

/-! ## Abstract audit predicates: the Kuratowski--Ulam step

The manuscript's category argument (`paper/generic-type-i.tex:26350--26375`) uses
Kuratowski--Ulam to pass from a comeagre set in a product to a comeagre section.  The
following declarations record the exact contradiction structure, with the
Kuratowski--Ulam conclusion as an explicit hypothesis.  They do not prove
Kuratowski--Ulam itself. -/

/-- A set is comeagre when its complement is meagre. -/
def IsComeagre {X : Type*} [TopologicalSpace X] (s : Set X) : Prop := IsMeagre sᶜ

/-- The abstract Kuratowski--Ulam contradiction: if `A` is comeagre and every section of
`A` is meagre, then a comeagre section supplied by Kuratowski--Ulam would make the whole
section space meagre, contradicting nonmeagreness of the whole space. -/
theorem ku_contradiction
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (A : Set (X × Y))
    (hKU : ∀ s : Set (X × Y), IsComeagre s →
      ∃ x : X, IsComeagre {y : Y | (x, y) ∈ s})
    (hA : IsComeagre A)
    (hsec : ∀ x : X, IsMeagre {y : Y | (x, y) ∈ A})
    (hne : ¬ IsMeagre (Set.univ : Set Y)) : False := by
  obtain ⟨x, hx⟩ := hKU A hA
  have hsecx : IsMeagre {y : Y | (x, y) ∈ A} := hsec x
  have hunion : IsMeagre (Set.univ : Set Y) := by
    have h := IsMeagre.union hsecx hx
    simpa [Set.union_compl_self] using h
  exact hne hunion

/-! ## Abstract audit predicates: the three-graph step

The three-graph argument (`paper/generic-type-i.tex:26870--27105`) orders three disjoint
sections and excludes the middle one.  The following combinatorial lemma records the
order-theoretic content: if no element can be the middle of a triple in a set, then the
set has no three distinct elements. -/

/-- If every strictly ordered triple of elements of `S` is impossible, then `S` has no
three distinct elements.  This is the order-theoretic form of the "middle section is
excluded" step. -/
theorem no_middle_of_three
    {α : Type*} [LinearOrder α] {S : Set α}
    (h : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x < y → y < z → False) :
    ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z → False := by
  intro x hx y hy z hz hxy hxz hyz
  have hxy' : x < y ∨ y < x := lt_or_gt_of_ne hxy
  have hxz' : x < z ∨ z < x := lt_or_gt_of_ne hxz
  have hyz' : y < z ∨ z < y := lt_or_gt_of_ne hyz
  rcases hxy' with hxy' | hxy'
  · rcases hyz' with hyz' | hyz'
    · exact h x hx y hy z hz hxy' hyz'
    · rcases hxz' with hxz' | hxz'
      · exact h x hx z hz y hy hxz' hyz'
      · exact h z hz x hx y hy hxz' hxy'
  · rcases hyz' with hyz' | hyz'
    · rcases hxz' with hxz' | hxz'
      · exact h y hy x hx z hz hxy' hxz'
      · exact h y hy z hz x hx hyz' hxz'
    · exact h z hz y hy x hx hyz' hxy'

/-! ## Abstract audit predicates: the statement-level mismatches

The snapshot's `PropGenuineTypeIIKernelCountStatement` counts the wrong set: it counts
terminal kernels with a nonzero cubic coefficient (the content of
`cor:fixed-flow-cubic-endpoints`) rather than the Type II limiting kernels.  The following
abstract predicates record that a countability assertion about one set does not imply a
countability assertion about another. -/

/-- The snapshot's countability assertion: it is a countability assertion about `Kcubic`. -/
def SnapshotKernelCount {α : Type*} (Kcubic _KtypeII : Set α) : Prop :=
  Kcubic.Countable

/-- The manuscript's countability assertion: it is a countability assertion about
`KtypeII`. -/
def ManuscriptKernelCount {α : Type*} (_Kcubic KtypeII : Set α) : Prop :=
  KtypeII.Countable

/-- The two countability assertions are not the same; with `Kcubic = ∅` and
`KtypeII = univ` in `ℝ`, the snapshot assertion holds and the manuscript assertion fails. -/
theorem snapshot_kernel_count_not_manuscript :
    ∃ Kcubic KtypeII : Set ℝ,
      SnapshotKernelCount Kcubic KtypeII ∧
        ¬ ManuscriptKernelCount Kcubic KtypeII := by
  refine ⟨∅, Set.univ, Set.countable_empty, ?_⟩
  intro h
  exact Set.not_countable_univ h

/-! ## The RFIV (34.1) sign comparison

RFIV (Chow--Chu--Glickenstein--Guenther--Isenberg--Ivey--Knopf--Lu--Luo--Ni, *The Ricci
Flow: Techniques and Applications, Part IV*, Math. Surveys Monogr. 206, 2015) states at
(34.1) (source `sources/books-latex/MSM206/tex/chapters/chapter34.tex:101`)

`D(H)(f N) = Δf + (|II|² + Rc(N,N)) f`.

The manuscript uses the opposite mean-curvature sign, so its formula is the negative of
this expression.  The following two definitions and the theorem record the exact
comparison. -/

/-- The RFIV (34.1) variation of mean curvature with their sign convention. -/
def rfivMeanCurvatureVariation (lap II Ric f : ℝ) : ℝ :=
  lap * f + (II + Ric) * f

/-- The manuscript's variation with its opposite mean-curvature sign. -/
def manuscriptMeanCurvatureVariation (lap II Ric f : ℝ) : ℝ :=
  -(lap * f) - (II + Ric) * f

/-- The manuscript's displayed formula is exactly the negative of RFIV (34.1). -/
theorem manuscript_variation_eq_neg_rfiv (lap II Ric f : ℝ) :
    manuscriptMeanCurvatureVariation lap II Ric f =
      - rfivMeanCurvatureVariation lap II Ric f := by
  unfold manuscriptMeanCurvatureVariation rfivMeanCurvatureVariation
  ring

/-! ## The FL/LZ coordinate example: the third-derivative factor

The coordinate example at `paper/generic-type-i.tex:29116--29131` uses
`w_N(z) = z + N^{-7/2} χ(z) sin (Nz)`.  At `z = π/(2N)`, with `χ = 1` and its derivatives
zero, the axial coefficient `(w_N')² - 1` has third derivative `2 N^{1/2}`.  The
derivative computation reduces to the factor checked below; the trigonometric input is
`sin (N · π/(2N)) = 1`. -/

/-- The factor `2 N^{-5/2} N³ sin (N · π/(2N))` of the third derivative of the axial
coefficient `(w_N')² - 1` at `z = π/(2N)`. -/
theorem fl_third_derivative_factor (N : ℝ) (hN : 0 < N) :
    2 * N ^ (-(5 : ℝ) / 2) * N ^ (3 : ℝ) *
        Real.sin (N * (Real.pi / (2 * N))) = 2 * N ^ ((1 : ℝ) / 2) := by
  have hsin : Real.sin (N * (Real.pi / (2 * N))) = 1 := by
    rw [show N * (Real.pi / (2 * N)) = Real.pi / 2 by field_simp]
    exact Real.sin_pi_div_two
  rw [hsin, mul_one]
  have hpow : N ^ (-(5 : ℝ) / 2) * N ^ (3 : ℝ) = N ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_add hN]
    norm_num
  rw [show 2 * N ^ (-(5 : ℝ) / 2) * N ^ (3 : ℝ) =
      2 * (N ^ (-(5 : ℝ) / 2) * N ^ (3 : ℝ)) by ring, hpow]

end GenericTypeI

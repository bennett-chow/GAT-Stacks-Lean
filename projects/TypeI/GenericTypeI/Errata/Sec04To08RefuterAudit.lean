module

public import GenericTypeI.Statements.Section08
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Tactic

/-!
# Refuter audit for Sections 4--8 of `generic-type-i.tex`

This file records the reproducible part of the audit requested by packet
`w16-r3-refute-sec04-08`.  It contains checks of the arithmetic and of the statement layer;
the mathematical verdicts are in `the project notes`.

Findings recorded here:

* the Gauss-equation sign used in the essential-sphere and projective-plane area estimates
  (manuscript lines 1584 and 14946) is **correct**: for a minimal surface the standard relation
  `K_sigma = K_top + det II` and `det II = -|II|^2/2` give `K_top = K_sigma + |II|^2/2`
  (`minimal_gauss_formula_correct` and `minimal_gauss_example`);
* the quotient bound `q = d sqrt(pi/e)` used in `cor:any-cyl-kernel` is strictly between the
  relevant integers for `d = 1, 2` (`anyCylKernel_quotient_bounds`);
* the cubic Taylor coefficient `-32/3` of `lem:cubic-taylor` is reproduced by the degree-three
  truncations of `exp(2a)` and `(1+4a)^(-1/2)` (`cubic_coefficient_truncation`);
* the static-projection coefficient `-32` and the two factors of the sharp-instant constant
  `(32/3)(1/8)=4/3`, `(4/3)(1/(2 sqrt 2))=sqrt 2/3`, and the full
  `(32/3)(1/8)^(3/2)=sqrt 2/3` are checked by elementary arithmetic
  (`static_projection_coefficient`, `sharp_instant_factor`, `sharp_instant_sqrt_factor`,
  `sharp_instant_full`);
* the first- and second-coordinate algebra of the `embedded-double-descent` interpolation
  `Psi` is checked by `doubleDescent_first_coordinate` and
  `doubleDescent_second_coordinate`;
* the Lean statement layer has three defects recorded in `the project notes`:
  `entropyDropE 0 = 0` (manuscript uses `+infinity`), the unguarded `sSup` in `chartRadius`,
  and the unlinked `Fin`/`F` chart families in `LemExtensionL2DefectStatement`.

No manuscript counterexample is asserted.  The tests below are the checks that can be made
without importing a new geometric development.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter
open scoped ENNReal Topology BigOperators Manifold ContDiff

namespace GenericTypeI.Errata.Sec04To08RefuterAudit

/-! ## Section 5: the minimal-surface Gauss equation -/

/-- The second fundamental form of the model minimal surface with principal curvatures `1`
and `-1`, in an orthonormal frame. -/
def modelII : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

/-- The trace of `modelII` vanishes, as required for a minimal surface. -/
theorem modelII_trace : modelII 0 0 + modelII 1 1 = 0 := by
  simp [modelII]

/-- The determinant of `modelII` is `-1`. -/
theorem modelII_det : modelII.det = -1 := by
  simp [modelII, Matrix.det_fin_two]

/-- The squared Hilbert--Schmidt norm of `modelII` is `2`. -/
theorem modelII_normSq :
    (∑ i : Fin 2, ∑ j : Fin 2, (modelII i j) ^ 2) = 2 := by
  simp [modelII, Fin.sum_univ_two]
  norm_num

/-- For a trace-free symmetric `2 x 2` matrix the determinant is minus one half of the
squared Hilbert--Schmidt norm. -/
theorem traceFree_det_eq_neg_normSq_div_two (a b : ℝ) (h : a + b = 0) :
    a * b = - ((a ^ 2 + b ^ 2) / 2) := by
  nlinarith

/-- With the standard Gauss equation written as `K_sigma = K_top + det II`, a trace-free
second fundamental form gives the manuscript's `K_top = K_sigma + |II|^2/2`.  This is the
sign check for line 1584; the second fundamental form of the model minimal surface has
principal curvatures `a` and `b` with `a + b = 0`. -/
theorem minimal_gauss_formula_correct
    (Ktop Ksigma a b : ℝ) (htrace : a + b = 0)
    (hgauss : Ksigma = Ktop + a * b) :
    Ktop = Ksigma + (a ^ 2 + b ^ 2) / 2 := by
  have hdet : a * b = - ((a ^ 2 + b ^ 2) / 2) :=
    traceFree_det_eq_neg_normSq_div_two a b htrace
  rw [hdet] at hgauss
  linarith

/-- The concrete check with `II = diag(1,-1)`: the intrinsic curvature is `K_sigma = -1`,
the ambient sectional curvature is `K_top = 0`, and both the standard Gauss relation and the
manuscript's formula hold. -/
theorem minimal_gauss_example :
    (-1 : ℝ) + ((∑ i : Fin 2, ∑ j : Fin 2, (modelII i j) ^ 2) / 2) = 0 ∧
      (-1 : ℝ) = (0 : ℝ) + modelII.det := by
  rw [modelII_normSq, modelII_det]
  norm_num

/-! ## Section 5: the entropy quotient `q = d * sqrt(pi/e)` -/

/-- The quotient bound used in `cor:any-cyl-kernel`: for `d = 1` the number
`sqrt(pi/e)` lies strictly between `1` and `2`, and for `d = 2` its double lies strictly
between `2` and `3`.  Thus the entropy equality with a spherical space form of integral order
cannot occur. -/
theorem anyCylKernel_quotient_bounds :
    (1 < Real.sqrt (Real.pi / Real.exp 1) ∧
        Real.sqrt (Real.pi / Real.exp 1) < 2) ∧
      (2 < 2 * Real.sqrt (Real.pi / Real.exp 1) ∧
        2 * Real.sqrt (Real.pi / Real.exp 1) < 3) := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have he2 : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
  have he3 : Real.exp 1 < 3 := Real.exp_one_lt_three
  have hepos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hlow : 1 < Real.sqrt (Real.pi / Real.exp 1) := by
    rw [Real.lt_sqrt (by positivity)]
    rw [lt_div_iff₀ hepos]
    nlinarith
  have hhigh : Real.sqrt (Real.pi / Real.exp 1) < 2 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)]
    rw [div_lt_iff₀ hepos]
    nlinarith
  have hhigh' : Real.sqrt (Real.pi / Real.exp 1) < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 3 / 2)]
    rw [div_lt_iff₀ hepos]
    nlinarith
  constructor
  · exact ⟨hlow, hhigh⟩
  constructor <;> nlinarith

/-! ## Section 8: the cubic Taylor coefficient -/

/-- The cubic coefficient `-32/3` in the exact path
`W(g_a,f_a) - Theta = e^(2a)/sqrt(1+4a) - 1 - 4a^2`.  The two factors below are the
degree-three Taylor truncations of `e^(2a)` and `(1+4a)^(-1/2)`; their product has
cubic coefficient `-32/3`.  This is the algebraic part of `lem:cubic-taylor`; the same
coefficient is obtained on the two degree-two quotients because the normalized measure
pushes forward and all integrands used are deck-invariant. -/
theorem cubic_coefficient_truncation (a : ℝ) :
    (1 + 2 * a + 2 * a ^ 2 + (4 / 3 : ℝ) * a ^ 3) *
        (1 - 2 * a + 6 * a ^ 2 - 20 * a ^ 3) - 1 - 4 * a ^ 2 =
      (-32 / 3 : ℝ) * a ^ 3 - (92 / 3 : ℝ) * a ^ 4 - 32 * a ^ 5 -
        (80 / 3 : ℝ) * a ^ 6 := by
  ring

/-- The static-projection coefficient.  With the Gaussian variance-two moments
`E[x^2] = 2` and `E[x^4] = 12`, the quadratic pairing
`-4 * E[(x^2 - 2) * x^2]` used in `lem:static-cylinder-projection` equals `-32`. -/
theorem static_projection_coefficient :
    (-4 : ℝ) * (12 - 2 * (2 : ℝ)) = -32 := by
  norm_num

/-- The rational factor in the sharp instant-gradient constant:
`(32/3) * (1/8) = 4/3`.  The remaining square-root factor is
`sharp_instant_sqrt_factor`; with the elementary identity
`(1/8)^(3/2) = (1/8) * (1/(2 sqrt 2))` they give the final
`(32/3) * (1/8)^(3/2) = sqrt 2 / 3`; the full identity is
`sharp_instant_full`. -/
theorem sharp_instant_factor :
    (32 / 3 : ℝ) * (1 / 8 : ℝ) = 4 / 3 := by
  norm_num

/-- The square-root factor in the sharp instant-gradient constant:
`(4/3) * (1/(2 sqrt 2)) = sqrt 2 / 3`.  This is the factor left after
`(1/8)^(3/2) = (1/8) * (1/(2 sqrt 2))`. -/
theorem sharp_instant_sqrt_factor :
    (4 / 3 : ℝ) * (1 / (2 * Real.sqrt 2)) = Real.sqrt 2 / 3 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [h2]
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring


/-- The elementary identity `(1/8)^(3/2) = 1/(16 sqrt 2)`. -/
theorem one_eighth_rpow_three_halves :
    (1/8 : ℝ) ^ (3/2 : ℝ) = 1 / (16 * Real.sqrt 2) := by
  have h8 : (0:ℝ) ≤ 1/8 := by norm_num
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hnonneg : 0 ≤ 1 / (2 * Real.sqrt 2) := by positivity
  have hsqrt : Real.sqrt (1/8 : ℝ) = 1 / (2 * Real.sqrt 2) := by
    rw [Real.sqrt_eq_iff_eq_sq h8 hnonneg]
    field_simp [h2]
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  rw [Real.rpow_div_two_eq_sqrt 3 h8]
  rw [hsqrt]
  norm_num [Real.rpow_natCast]
  field_simp [h2]
  have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [hs2]

/-- The exact sharp instant-gradient constant
`(32/3) * (1/8)^(3/2) = sqrt 2 / 3`. -/
theorem sharp_instant_full :
    (32 / 3 : ℝ) * (1 / 8 : ℝ) ^ (3/2 : ℝ) = Real.sqrt 2 / 3 := by
  rw [one_eighth_rpow_three_halves]
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp [h2]
  nlinarith [hs2]

/-! ## Section 7: the `embedded-double-descent` interpolation -/

/-- First coordinate of the interpolation `Psi` in `embedded-double-descent`
(`paper/generic-type-i.tex`, lines 3472--3480).  If `J = (h,Y)` is an involution and
`J` acts on the first coordinate by `h(J) = x`, then the first coordinate
`Psi_x = (x + sigma h)/2` satisfies `Psi_x(J) = sigma Psi_x`; this is the algebraic content
of the exact intertwining with `J_0(x,p) = (sigma x,-p)`. -/
theorem doubleDescent_first_coordinate (sigma x h : ℝ) (hsigma : sigma ^ 2 = 1) :
    (h + sigma * x) / 2 = sigma * ((x + sigma * h) / 2) := by
  calc
    (h + sigma * x) / 2 = (sigma * x + h) / 2 := by ring
    _ = (sigma * x + sigma ^ 2 * h) / 2 := by rw [hsigma]; ring
    _ = sigma * ((x + sigma * h) / 2) := by ring

/-- Second coordinate of the same interpolation.  If `J = (h,Y)` is an involution, then
`Y(J) = p`, so the normalized vector `(p - Y(p))/|p - Y(p)|` changes sign under `J`;
this is the algebraic content of the second coordinate of `Psi`. -/
theorem doubleDescent_second_coordinate {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (p Y : E) :
    (‖Y - p‖)⁻¹ • (Y - p) = - ((‖p - Y‖)⁻¹ • (p - Y)) := by
  rw [show ‖Y - p‖ = ‖p - Y‖ by rw [← norm_neg (Y - p)]; congr 1; abel]
  rw [show Y - p = -(p - Y) by abel]
  rw [smul_neg]

/-! ## Constants and definitional checks for Sections 5 and 7 -/

/-- The manuscript's variance constant `H_3 = pi^2 + 4` (line 664). -/
theorem H3Const_eq_pi_sq_add_four : H3Const = Real.pi ^ 2 + 4 := rfl

/-- Lean's `entropyDropE` is `0` at `delta = 0`, whereas the manuscript sets
`E = +infinity` there (line 2604).  The theorem statements of Section 7 consequently carry
an explicit `0 < delta` conjunct; the mismatch is outside their stated domain, but it is a
statement-layer defect worth recording. -/
theorem entropyDropE_zero : entropyDropE 0 = 0 := by
  simp [entropyDropE]

/-- `chartRadius` is an unguarded `sSup` of a set of real radii.  If that set is not bounded
above, Lean returns `0`, not `+infinity`; the manuscript proves boundedness from the slice
volume, so this is a statement-layer caveat rather than a mathematical error. -/
theorem chartRadius_sSup_of_not_bddAbove (S : Set ℝ) (h : ¬ BddAbove S) :
    sSup S = 0 :=
  Real.sSup_of_not_bddAbove h

section ChartRadiusAudit

open DifferentialGeometry.RicciFlow DifferentialGeometry.Geometry.Curvature

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M]
variable [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

local instance secAuditLocalInst1 : MeasurableSpace M := borel M
local instance secAuditLocalInst2 : BorelSpace M := ⟨rfl⟩

variable {T : ℝ} {hT : 0 < T}
variable {S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
variable {K : M → ℝ → M → ℝ → ℝ}

omit [CompleteSpace E] [IsManifold I 1 M] in
/-- The concrete form of the `sSup` caveat for `chartRadius`: if the set of admissible radii
is not bounded above, Lean's `chartRadius` is `0`, not `+infinity`. -/
theorem chartRadius_eq_zero_of_not_bddAbove
    (G : CylDeckGroup) (z : TerminalKernel S K) (lam : ℝ) (j : ℕ)
    (h : ¬ BddAbove {s : ℝ | 0 ≤ s ∧
      Nonempty (Sec07CylChart (I := I) (N := M) (H := H) G
        (rescaledSliceMetric (S := S) (T := T) lam)
        (rescaledSlicePotential (S := S) (K := K) z lam) j s)}) :
    chartRadius (I := I) (M := M) (S := S) (K := K) G z lam j = 0 := by
  unfold chartRadius
  exact Real.sSup_of_not_bddAbove h



/-- A corrected local form of `LemExtensionL2DefectStatement` (manuscript
`lem:extension-L2-defect`, lines 3067--3095), kept as a statement only.  The original Lean
statement uses two unrelated chart families `F` and `Fin` and assumes the defect bound only on
the inner chart and the ambient collar, while the conclusion integrates over
`axialClosed (L+D)`.  This version uses the single actual extension chart `F` and assumes the
pointwise defect bound on the whole domain `|p.2| <= L+D`. -/
def LemExtensionL2DefectStatementFixed : Prop :=
  ∀ (σ D a d c : ℝ) (j : ℕ),
    0 < σ → σ < 1 / 10 → 0 < D → 0 < a → 0 < d → 5 ≤ j →
  ∀ (z : TerminalKernel S K) (G : CylDeckGroup) (lam : ℕ → ℝ) (L : ℕ → ℝ),
    c = G.c →
    IsClosedRicciFlowHeatKernel (S := S) (K := K) →
    HasSmoothDensity (S := S) (K := K) z →
    (∀ i, 0 < lam i ∧ lam i < T) →
    Tendsto lam atTop (𝓝 0) →
    HasSmoothCylindricalTangent (S := S) (K := K) G z lam →
    (hfs : ∀ i : ℕ, ContMDiff I 𝓘(ℝ, ℝ) ∞
      (rescaledSlicePotential (S := S) (K := K) z (lam i))) →
    Tendsto L atTop atTop →
    (∀ i, L i ≤ (1 - 2 * σ) *
      entropyDropE (sec07EntropyDrop (S := S) (K := K) z (lam i))) →
    (F : ∀ i, ApproxCylChart (I := I) (N := M) (H := H) G
      (rescaledSliceMetric (S := S) (T := T) (lam i))
      (rescaledSlicePotential (S := S) (K := K) z (lam i)) j (L i) D a d) →
    (∀ (i : ℕ) (p : (F i).U), |((p : Sec07CylModel).2)| ≤ L i + D →
      defectJetNorm (I := I) (M := M)
        (rescaledSliceMetric (S := S) (T := T) (lam i))
        (rescaledSlicePotential (S := S) (K := K) z (lam i)) (hfs i) 0
        ((F i).F p) ≤
          Real.exp (-(1 + 2 * σ) * (L i) ^ 2 / 8)) →
    ∃ i0 : ℕ, ∀ i : ℕ, i0 ≤ i →
      weightedChartDefectL2 (I := I) (N := M) (H := H) (F i).F
        (rescaledSliceMetric (S := S) (T := T) (lam i))
        (rescaledSlicePotential (S := S) (K := K) z (lam i))
        (axialClosed (L i + D)) 0 ≤
          Real.exp (-(1 + 2 * σ) * (L i) ^ 2 / 8)

end ChartRadiusAudit

end GenericTypeI.Errata.Sec04To08RefuterAudit

/-
Copyright (c) 2026 GenericTypeI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GenericTypeI.Statements.Section15
public import GenericTypeI.FastBranch.PropTest
public import GenericTypeI.FastBranch.PropTestClose

/-!
# Section 15 reductions: `prop:test` and `lem:scalar-stopped-times`

This file proves the two accepted hypothesis-decoupled reductions of the Section 15 headline
results of `paper/generic-type-i.tex`:

* `propTestStatement_of` (line 16980) from the paper's quantitative two-scalar estimate
  `eq:two-scalar-quantitative` (lines 17037--17060); the lower bound `eq:lower` is derived
  here, not assumed.
* `lemScalarStoppedTimes_of` (line 17062) from the shape-forward decomposition of
  `eq:shape-forward-all-times` (line 17114) and the centre-ball scalar decay.

The remaining two packet results, `lem:stopped-chart-overlap` and
`lem:uniform-fast-secants`, are **not** delivered.  The snapshot does not contain the
Section 16 block/parabolic estimates that imply `CutoffEquations`, nor a bridge from
`bk_strong_stability` to `HarmonicComparisonMap`, nor the seeded/terminal-transfer rates.
The exact missing theorems are recorded in `the project notes` sections 6.1 and 6.2.  Earlier
conditional interfaces for those two results were removed: their hypotheses contained the
conclusions (`CutoffEquations`, the remainder rates), which is not a reduction.

The standalone analytic tools `exp_transport_bound` and `exp_decay_ratio_eq_rpow` are kept;
they are proved unconditionally.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter MeasureTheory Set Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.SpaceOfMetrics
open DifferentialGeometry.Tensor0SBundle
open scoped ENNReal Topology BigOperators Manifold ContDiff

namespace GenericTypeI

universe u uE uH

/-- The measurable structure on the round sphere used by the Gaussian product measure.
`Defs/Marking.lean` declares these as file-local instances; the measure-theory arguments in
this file need them again. -/
local instance section15SphereMeasurableSpace : MeasurableSpace CylinderSphere :=
  borel CylinderSphere

local instance section15SphereBorelSpace : BorelSpace CylinderSphere := ⟨rfl⟩

/-! ## Elementary norm and convergence tools -/

lemma l2NormTensorOn_nonneg (K : Set Cylinder) (A : CylinderTensor 2) :
    0 ≤ l2NormTensorOn K A := Real.sqrt_nonneg _

lemma cylinderC2Distance_nonneg (Q : SmoothRiemannianMetric CylinderModel Cylinder) :
    0 ≤ cylinderC2Distance Q := by
  unfold cylinderC2Distance
  exact Finset.sum_nonneg fun k _ =>
    CheegerGromovCompactness.metricDerivNormSupOn_nonneg _ _ _ _ _

/-- Turn `∀ ε > 0, eventually f ≤ ε` for a nonnegative `f` into `f → 0`. -/
lemma tendsto_zero_of_eventually_le {f : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, f n ≤ ε) :
    Tendsto f atTop (𝓝 0) := by
  rw [tendsto_order]
  constructor
  · intro b hb
    filter_upwards [h 1 (by norm_num)] with n hn
    linarith [hf0 n]
  · intro a ha
    filter_upwards [h (a / 2) (by positivity)] with n hn
    linarith

/-- The `C²` distance is a sum of suprema over the open central tube
`{|x| < 1} = axialTube 1 1 1`, which is contained in every slab `cylinderSlab R` with
`1 ≤ R`.  Each term of the sum is therefore bounded by the corresponding supremum over the
slab. -/
lemma metricDerivNormSupOn_axialTube_le_slab (R : ℝ) (hR : 1 ≤ R) (p : ℕ)
    (g gInf gRef : SmoothRiemannianMetric CylinderModel Cylinder) :
    CheegerGromovCompactness.metricDerivNormSupOn (I := CylinderModel) (M := Cylinder)
      (axialTube 1 1 1) p g gInf gRef ≤
    CheegerGromovCompactness.metricDerivNormSupOn (I := CylinderModel) (M := Cylinder)
      (cylinderSlab R) p g gInf gRef := by
  apply Real.sSup_le
  · rintro r ⟨a, ha, x, hx, rfl⟩
    have hx' : |axial x| < 1 := by simpa [axialTube] using hx
    have hxR : x ∈ cylinderSlab R := by
      simp only [cylinderSlab, Set.mem_ofPred_eq]
      exact le_trans (le_of_lt hx') hR
    exact CheegerGromovCompactness.derivNorm_le_sup
      (isCompact_cylinderSlab R) ha g gInf gRef hxR
  · apply Real.sSup_nonneg
    rintro r ⟨a, ha, x, hx, rfl⟩
    exact Real.sqrt_nonneg _

/-- `C²` convergence on the slab `cylinderSlab R` implies convergence of the `C²` distance of
`cylinderC2Distance` (which is measured on the smaller open tube `{|x| < 1}`). -/
lemma tendsto_cylinderC2Distance_zero
    (R : ℝ) (hR : 1 ≤ R)
    (Q : ℕ → SmoothRiemannianMetric CylinderModel Cylinder)
    (hQ : ∀ k : ℕ, k ≤ 2 → ∀ η : ℝ, 0 < η → ∀ᶠ j : ℕ in atTop,
      CheegerGromovCompactness.metricDerivNormSupOn (I := CylinderModel) (M := Cylinder)
        (cylinderSlab R) k (Q j) cylinderMetric cylinderMetric ≤ η) :
    Tendsto (fun j => cylinderC2Distance (Q j)) atTop (𝓝 0) := by
  apply tendsto_zero_of_eventually_le
  · intro j
    exact cylinderC2Distance_nonneg (Q j)
  · intro ε hε
    have hterm : ∀ k ∈ Finset.range 3,
        ∀ᶠ j : ℕ in atTop,
          CheegerGromovCompactness.metricDerivNormSupOn (I := CylinderModel)
            (M := Cylinder) (axialTube 1 1 1) k (Q j) cylinderMetric
            cylinderMetric ≤ ε / 3 := by
      intro k hk
      have hk2 : k ≤ 2 := by
        simpa using Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      filter_upwards [hQ k hk2 (ε / 3) (by positivity)] with j hj
      exact (metricDerivNormSupOn_axialTube_le_slab R hR k (Q j) cylinderMetric
        cylinderMetric).trans hj
    have hall : ∀ᶠ j : ℕ in atTop, ∀ k ∈ Finset.range 3,
        CheegerGromovCompactness.metricDerivNormSupOn (I := CylinderModel)
          (M := Cylinder) (axialTube 1 1 1) k (Q j) cylinderMetric
          cylinderMetric ≤ ε / 3 :=
      (Finset.eventually_all _).2 hterm
    filter_upwards [hall] with j hj
    unfold cylinderC2Distance
    calc ∑ k ∈ Finset.range 3,
          CheegerGromovCompactness.metricDerivNormSupOn (I := CylinderModel)
            (M := Cylinder) (axialTube 1 1 1) k (Q j) cylinderMetric
            cylinderMetric
        ≤ ∑ k ∈ Finset.range 3, ε / 3 := Finset.sum_le_sum hj
      _ = ε := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring

/-! ## The `L¹`-to-supremum comparison for the scalar measurements -/

/-- The scalar test functional is bounded by the `L¹` norm of its test times the supremum of
`|R(G)-R(Q)|` on the open central subslab.  This is the measure-theory step used in the second
conclusion of `prop:test` (`paper:generic-type-i.tex`, line 17000). -/
lemma abs_scalarTestFunctional_le_sup
    (η : Cylinder → ℝ) (hη : Continuous η)
    (hη_supp : ∀ p : Cylinder, η p ≠ 0 → |axial p| < 1)
    (Q G : SmoothRiemannianMetric CylinderModel Cylinder) :
    |scalarTestFunctional η Q G| ≤
      (∫ p, |η p| ∂cylinderGaussianMeasure) * centralScalarDifferenceSup Q G := by
  let f : Cylinder → ℝ := fun p =>
    metricScalarAt (I := CylinderModel) (M := Cylinder) G p -
      metricScalarAt (I := CylinderModel) (M := Cylinder) Q p
  have hf : Continuous f :=
    (DifferentialGeometry.Geometry.Curvature.metricScalar_smooth
      (I := CylinderModel) (M := Cylinder) G).continuous.sub
      (DifferentialGeometry.Geometry.Curvature.metricScalar_smooth
        (I := CylinderModel) (M := Cylinder) Q).continuous
  have hbddimg : BddAbove ((fun x : Cylinder => |f x|) '' cylinderSlab 1) :=
    (isCompact_cylinderSlab 1).bddAbove_image hf.abs.continuousOn
  have hsub : {r : ℝ | ∃ x : Cylinder, |axial x| < 1 ∧ r = |f x|} ⊆
      (fun x : Cylinder => |f x|) '' cylinderSlab 1 := by
    rintro r ⟨x, hx, rfl⟩
    refine ⟨x, ?_, rfl⟩
    simpa only [cylinderSlab, Set.mem_ofPred_eq] using le_of_lt hx
  have hbdd : BddAbove {r : ℝ | ∃ x : Cylinder, |axial x| < 1 ∧ r = |f x|} :=
    BddAbove.mono hsub hbddimg
  have hS0 : 0 ≤ centralScalarDifferenceSup Q G := by
    rw [centralScalarDifferenceSup]
    exact Real.sSup_nonneg (by
      rintro r ⟨x, hx, rfl⟩
      exact abs_nonneg _)
  have hpoint : ∀ x : Cylinder, |axial x| < 1 → |f x| ≤
      centralScalarDifferenceSup Q G := by
    intro x hx
    exact le_csSup hbdd ⟨x, hx, rfl⟩
  have hsupp : Function.support (fun p : Cylinder => η p * f p) ⊆ cylinderSlab 1 := by
    intro p hp
    have hηp : η p ≠ 0 := by
      intro h0
      exact hp (by simp [h0])
    have hx := hη_supp p hηp
    simpa only [cylinderSlab, Set.mem_ofPred_eq] using le_of_lt hx
  have hcont : Continuous (fun p : Cylinder => η p * f p) := hη.mul hf
  have hint : Integrable (fun p : Cylinder => η p * f p) cylinderGaussianMeasure :=
    hcont.integrable_of_hasCompactSupport (μ := cylinderGaussianMeasure)
      (HasCompactSupport.of_support_subset_isCompact (isCompact_cylinderSlab 1) hsupp)
  have hsupp_abs : Function.support (fun p : Cylinder => |η p|) ⊆ cylinderSlab 1 := by
    intro p hp
    have hηp : η p ≠ 0 := by
      intro h0
      exact hp (by simp [h0])
    have hx := hη_supp p hηp
    simpa only [cylinderSlab, Set.mem_ofPred_eq] using le_of_lt hx
  have hint_abs : Integrable (fun p : Cylinder => |η p|) cylinderGaussianMeasure :=
    hη.abs.integrable_of_hasCompactSupport (μ := cylinderGaussianMeasure)
      (HasCompactSupport.of_support_subset_isCompact (isCompact_cylinderSlab 1) hsupp_abs)
  have hint_absS : Integrable (fun p : Cylinder =>
      |η p| * centralScalarDifferenceSup Q G) cylinderGaussianMeasure :=
    hint_abs.mul_const _
  have hmono : ∀ p : Cylinder, |η p * f p| ≤
      |η p| * centralScalarDifferenceSup Q G := by
    intro p
    by_cases hp : η p = 0
    · simp [hp]
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hpoint p (hη_supp p hp)) (abs_nonneg _)
  calc
    |scalarTestFunctional η Q G| = |∫ p, η p * f p ∂cylinderGaussianMeasure| := by
      simp [scalarTestFunctional, f]
    _ ≤ ∫ p, |η p * f p| ∂cylinderGaussianMeasure :=
      MeasureTheory.abs_integral_le_integral_abs
    _ ≤ ∫ p, |η p| * centralScalarDifferenceSup Q G ∂cylinderGaussianMeasure :=
      integral_mono hint.abs hint_absS hmono
    _ = (∫ p, |η p| ∂cylinderGaussianMeasure) *
        centralScalarDifferenceSup Q G :=
      integral_mul_const _ _

lemma psi_continuous (T : ScalarTestPair) : Continuous T.psi := by
  unfold ScalarTestPair.psi
  exact T.rho_smooth.continuous.mul (T.profile_smooth.continuous.sub continuous_const)

lemma psi_support (T : ScalarTestPair) {p : Cylinder} (hp : T.psi p ≠ 0) :
    |axial p| < 1 := by
  have hr : T.rho p ≠ 0 := by
    intro h0
    exact hp (by simp [ScalarTestPair.psi, h0])
  exact T.support p hr

lemma centralScalarDifferenceSup_nonneg
    (Q G : SmoothRiemannianMetric CylinderModel Cylinder) :
    0 ≤ centralScalarDifferenceSup Q G := by
  rw [centralScalarDifferenceSup]
  exact Real.sSup_nonneg (by
    rintro r ⟨x, hx, rfl⟩
    exact abs_nonneg _)

/-- The quantitative form of `prop:test` (`eq:two-scalar-quantitative`,
`paper/generic-type-i.tex` lines 17037--17060) implies the paper's sequential `PropTestCore`,
**including the lower bound `eq:lower`**.  The lower bound is not an extra hypothesis: apply
the quantitative estimate to the same decomposition with the exact secant coefficients
`b_j = d_j b` and `q_j = d_j ℓ`; the remainder is `v_j - d_j (b dx² + ℓ P g_S) = o(d_j)` by
the `L²` convergence hypothesis, and the `dx²` column is `o(1)` times `|b_j|`.  The two
measurements are then bounded by the central supremum through their fixed `L¹` norms. -/
theorem propTestCore_of_quantitative (T : ScalarTestPair)
    (hQuant : PropTestQuantitativeCore T) : PropTestCore T := by
  intro R hR
  obtain ⟨ε0, C, hε0, hC, hquant⟩ := hQuant R hR
  refine ⟨C, hC, ?_⟩
  intro Q G Csharp hQ hG hCsharp
  have hQlim := tendsto_cylinderC2Distance_zero R hR Q hQ
  have hGlim := tendsto_cylinderC2Distance_zero R hR G hG
  have hωlim : Tendsto (fun j : ℕ =>
      cylinderC2Distance (Q j) + cylinderC2Distance (G j)) atTop (𝓝 0) := by
    simpa using hQlim.add hGlim
  have hω0 : ∀ j : ℕ,
      0 ≤ cylinderC2Distance (Q j) + cylinderC2Distance (G j) := fun j =>
    add_nonneg (cylinderC2Distance_nonneg _) (cylinderC2Distance_nonneg _)
  have hωsmall : ∀ᶠ j : ℕ in atTop,
      cylinderC2Distance (Q j) + cylinderC2Distance (G j) ≤ ε0 := by
    have hlt := hωlim.eventually (isOpen_Iio.mem_nhds hε0)
    filter_upwards [hlt] with j hj
    exact le_of_lt hj
  have hCssmall : ∀ᶠ j : ℕ in atTop,
      l2NormTensorOn (cylinderSlab R) (Csharp j - cylinderSphereTensor) ≤ ε0 :=
    hCsharp ε0 hε0
  refine ⟨fun j => cylinderC2Distance (Q j) + cylinderC2Distance (G j),
    hω0, hωlim, ?_, ?_⟩
  · intro a b q r hdec
    filter_upwards [hωsmall, hCssmall] with j hω hCs
    exact hquant (Q j) (G j) (Csharp j) (a j) (b j) (q j) (r j) hω hCs (hdec j)
  · intro ℓ hℓ
    have hρabs : (∫ p, |T.rho p| ∂cylinderGaussianMeasure) = 1 := by
      rw [show (fun p : Cylinder => |T.rho p|) = T.rho from
        funext fun p => abs_of_nonneg (T.rho_nonneg p)]
      exact T.rho_mass
    set Bρ : ℝ := ∫ p, |T.rho p| ∂cylinderGaussianMeasure with hBρ
    set Bψ : ℝ := ∫ p, |T.psi p| ∂cylinderGaussianMeasure with hBψ
    have hBρpos : 0 < Bρ := by
      rw [hρabs]
      norm_num
    have hBψ0 : 0 ≤ Bψ := by
      rw [hBψ]
      exact integral_nonneg fun p => abs_nonneg _
    set B : ℝ := max Bρ Bψ with hB
    have hBpos : 0 < B := lt_of_lt_of_le hBρpos (le_max_left _ _)
    refine ⟨|ℓ| / (2 * C * B), by positivity, ?_⟩
    intro a d bLim v hd hdec hconv
    have hsupBound : ∀ j : ℕ, twoTestMaximum T (Q j) (G j) ≤
        B * centralScalarDifferenceSup (Q j) (G j) := by
      intro j
      have hsup0 := centralScalarDifferenceSup_nonneg (Q j) (G j)
      refine max_le ?_ ?_
      · calc |scalarTestFunctional T.rho (Q j) (G j)|
            ≤ (∫ p, |T.rho p| ∂cylinderGaussianMeasure) *
                centralScalarDifferenceSup (Q j) (G j) :=
              abs_scalarTestFunctional_le_sup T.rho T.rho_smooth.continuous T.support
                (Q j) (G j)
          _ = Bρ * centralScalarDifferenceSup (Q j) (G j) := by rw [hBρ]
          _ ≤ B * centralScalarDifferenceSup (Q j) (G j) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) hsup0
      · calc |scalarTestFunctional T.psi (Q j) (G j)|
            ≤ (∫ p, |T.psi p| ∂cylinderGaussianMeasure) *
                centralScalarDifferenceSup (Q j) (G j) :=
              abs_scalarTestFunctional_le_sup T.psi (psi_continuous T)
                (fun p hp => psi_support T hp) (Q j) (G j)
          _ = Bψ * centralScalarDifferenceSup (Q j) (G j) := by rw [hBψ]
          _ ≤ B * centralScalarDifferenceSup (Q j) (G j) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) hsup0
    have hflim : Tendsto (fun j : ℕ => l2NormTensorOn (cylinderSlab R)
        ((d j)⁻¹ • v j - propTestLimitTensor T bLim ℓ)) atTop (𝓝 0) :=
      tendsto_zero_of_eventually_le
        (fun j => l2NormTensorOn_nonneg _ _) hconv
    have hCf : ∀ᶠ j : ℕ in atTop,
        C * l2NormTensorOn (cylinderSlab R)
          ((d j)⁻¹ • v j - propTestLimitTensor T bLim ℓ) < |ℓ| / 4 := by
      have h0 : Tendsto (fun j : ℕ => C * l2NormTensorOn (cylinderSlab R)
          ((d j)⁻¹ • v j - propTestLimitTensor T bLim ℓ)) atTop (𝓝 0) := by
        simpa using hflim.const_mul C
      exact h0.eventually (isOpen_Iio.mem_nhds (by positivity : (0 : ℝ) < |ℓ| / 4))
    have hCb : ∀ᶠ j : ℕ in atTop,
        C * (cylinderC2Distance (Q j) + cylinderC2Distance (G j)) * |bLim| < |ℓ| / 4 := by
      have h0 : Tendsto (fun j : ℕ =>
          (C * (cylinderC2Distance (Q j) + cylinderC2Distance (G j))) * |bLim|)
          atTop (𝓝 0) := by
        have h1 := hωlim.const_mul C
        simpa using h1.mul_const |bLim|
      exact h0.eventually (isOpen_Iio.mem_nhds (by positivity : (0 : ℝ) < |ℓ| / 4))
    filter_upwards [hωsmall, hCssmall, hCf, hCb] with j hω hCs hfj hbj
    have hωj : 0 ≤ cylinderC2Distance (Q j) + cylinderC2Distance (G j) := hω0 j
    have hM0 : 0 ≤ twoTestMaximum T (Q j) (G j) := twoTestMaximum_nonneg T (Q j) (G j)
    have hdpos : 0 < d j := hd j
    have hdec' : DecomposesOn (cylinderSlab R) (fun y => T.profile y) (G j) (Q j)
        (Csharp j) cylinderDx2Tensor cylinderSphereTensor (a j) (d j * bLim) (d j * ℓ)
        (v j - d j • propTestLimitTensor T bLim ℓ) := by
      intro y hy vv ww
      have hh := hdec j y hy vv ww
      have hL : tensor2Eval (propTestLimitTensor T bLim ℓ) y vv ww =
          bLim * tensor2Eval cylinderDx2Tensor y vv ww +
            (ℓ * T.profile y) * tensor2Eval cylinderSphereTensor y vv ww :=
        tensor2Eval_propTestLimitTensor T bLim ℓ y vv ww
      have hr : tensor2Eval (v j - d j • propTestLimitTensor T bLim ℓ) y vv ww =
          tensor2Eval (v j) y vv ww -
            d j * (bLim * tensor2Eval cylinderDx2Tensor y vv ww +
              (ℓ * T.profile y) * tensor2Eval cylinderSphereTensor y vv ww) := by
        rw [tensor2Eval_sub, tensor2Eval_smul, hL]
      rw [hh]
      rw [hr]
      ring
    have hq := hquant (Q j) (G j) (Csharp j) (a j) (d j * bLim) (d j * ℓ)
      (v j - d j • propTestLimitTensor T bLim ℓ) hω hCs hdec'
    have hrnorm : l2NormTensorOn (cylinderSlab R)
        (v j - d j • propTestLimitTensor T bLim ℓ) =
        d j * l2NormTensorOn (cylinderSlab R)
          ((d j)⁻¹ • v j - propTestLimitTensor T bLim ℓ) := by
      have hdne : d j ≠ 0 := ne_of_gt hdpos
      have heq : v j - d j • propTestLimitTensor T bLim ℓ =
          d j • ((d j)⁻¹ • v j - propTestLimitTensor T bLim ℓ) := by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ hdne, one_smul]
      rw [heq, l2NormTensorOn_smul, abs_of_pos hdpos]
    have habsℓ : |d j * ℓ| = d j * |ℓ| := by
      rw [abs_mul, abs_of_pos hdpos]
    have habsb : |d j * bLim| = d j * |bLim| := by
      rw [abs_mul, abs_of_pos hdpos]
    have hq' := hq
    rw [hrnorm, habsℓ, habsb] at hq'
    have hmain : d j * |ℓ| ≤ C * (twoTestMaximum T (Q j) (G j) +
        d j * l2NormTensorOn (cylinderSlab R)
          ((d j)⁻¹ • v j - propTestLimitTensor T bLim ℓ) +
        (cylinderC2Distance (Q j) + cylinderC2Distance (G j)) * (d j * |bLim|)) := by
      have h1 : d j * |ℓ| ≤ |a j| + d j * |ℓ| := by linarith [abs_nonneg (a j)]
      exact h1.trans hq'
    have hkey : d j * (|ℓ| / 2) ≤ C * twoTestMaximum T (Q j) (G j) := by
      have hfac : d j * (|ℓ| - C * l2NormTensorOn (cylinderSlab R)
          ((d j)⁻¹ • v j - propTestLimitTensor T bLim ℓ) -
          C * (cylinderC2Distance (Q j) + cylinderC2Distance (G j)) * |bLim|) ≤
          C * twoTestMaximum T (Q j) (G j) := by
        nlinarith [hmain]
      have hpos : |ℓ| / 2 ≤ |ℓ| - C * l2NormTensorOn (cylinderSlab R)
          ((d j)⁻¹ • v j - propTestLimitTensor T bLim ℓ) -
          C * (cylinderC2Distance (Q j) + cylinderC2Distance (G j)) * |bLim| := by
        linarith
      have hstep := mul_le_mul_of_nonneg_left hpos (le_of_lt hdpos)
      linarith
    have hsup0 := centralScalarDifferenceSup_nonneg (Q j) (G j)
    have hMB : C * twoTestMaximum T (Q j) (G j) ≤
        C * (B * centralScalarDifferenceSup (Q j) (G j)) :=
      mul_le_mul_of_nonneg_left (hsupBound j) (le_of_lt hC)
    have hfinal : |ℓ| / (2 * C * B) * d j ≤ centralScalarDifferenceSup (Q j) (G j) := by
      have hCB : 0 < C * B := mul_pos hC hBpos
      have h1 : |ℓ| / (2 * C * B) * d j = (d j * (|ℓ| / 2)) / (C * B) := by
        field_simp
      rw [h1]
      rw [div_le_iff₀ hCB]
      nlinarith [hkey, hMB]
    exact hfinal

theorem propTestStatement_of
    (h : ∀ T : ScalarTestPair, IsAxialTest T → PropTestQuantitativeCore T) :
    PropTestStatement := by
  intro T hT
  exact propTestCore_of_quantitative T (h T hT)

/-! ## `lem:scalar-stopped-times`: the shape-forward decomposition interface -/

/-- The upstream analytic data used by `lem:scalar-stopped-times`
(`paper/generic-type-i.tex`, lines 17062--17130): the shape-forward decomposition of the metric
difference at each stopped slice, with the remainder and the `C²`/`L²` errors uniformly small
as `γ → 0`, and the centre-ball scalar decay of `cor:fast-center-balls`.

This is the output of the preceding comparison/semigroup construction, not the conclusion of
the lemma: the conclusion bounds `|a(s)| + γ e^{λs}|Λ_b(h)|`, whereas the interface supplies

* the exact decomposition `G_s - Q_s = a(s) C_s^♯ + γ e^{λs}(c_b dx² + Λ_b(h) P g_S) + r_s`
  with `a(s) = D.aCoeff s` (eq:shape-forward-all-times, line 17114);
* `|c_b| ≤ C_b` (the bound on `c_b` from the proof of `prop:proper-early-seed`, line 17099);
* `‖r_s‖ ≤ ε_r(γ) γ e^{λs}` (line 17116);
* `‖Q_s-ḡ‖_{C²} + ‖G_s-ḡ‖_{C²} ≤ ε_0(γ)` and `‖C_s^♯ - g_S‖_{L²} ≤ ε_0(γ)` (line 17122);
* `M_s ≤ M_bound e^{-βs}` (the centre-ball comparison, line 17141).

All constants are uniform over the marked pair and over the stopped comparison, and
`ε_r, ε_0 → 0` as `γ → 0`. -/
def LemScalarStoppedTimesInputs
    (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M]
    [ConnectedSpace M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M] [MeasurableSpace M] [BorelSpace M]
    (X : CylinderExponents)
    (L : Marking X (M := M))
    (T : ScalarTestPair) (K : Set (Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M))
    (B₀ Ay δ : ℝ) (C_B : ℝ) (Ccomm : ℝ) (Cexp : ℝ) (ccomm : ℝ) (ctrim : ℝ)
    (eta : ℝ → ℝ) : Prop :=
  IsAxialTest T →
  MatchesAxisKind L.kind T →
  IsCompact K →
  (∀ g ∈ K, (1 : ℝ≥0∞) ≤ maximalTime g.toMetric) →
  0 ≤ B₀ → 0 ≤ Ay → 0 < δ → 0 < C_B → 0 < Ccomm → 0 < ccomm →
  0 < ctrim → ctrim ≤ 1 / 4 → ctrim ≤ (L.cstar : ℝ) → IsEvenCutoffProfile eta →
  ∃ (gstar C_b Mbound : ℝ) (εr ε0 : ℝ → ℝ),
    0 < gstar ∧ gstar < 1 ∧ 0 ≤ C_b ∧ 0 ≤ Mbound ∧
    (∀ γ : ℝ, 0 ≤ εr γ) ∧ (∀ γ : ℝ, 0 ≤ ε0 γ) ∧
    Tendsto εr (𝓝 0) (𝓝 0) ∧ Tendsto ε0 (𝓝 0) (𝓝 0) ∧
    ∀ (gamma : ℝ) (w w' : MarkedWitness X L),
      0 < gamma → gamma ≤ gstar →
      (⟨w.flow.base.metric 0⟩ : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) ∈ K →
      (⟨w'.flow.base.metric 0⟩ : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) ∈ K →
      (∀ s : ℝ, 0 < s → tensorCNormSup L.background 0
        (fastSecant (normalizedInitial w) (normalizedInitial w') gamma) ≤ B₀) →
      (¬ L.kind.isReflected →
        ∀ y y' : ℝ, w.mark_arc = some y → w'.mark_arc = some y' →
          |y' - y| ≤ Ay * gamma ^ X.alpha) →
      (L.kind.isReflected →
        ∀ r : ReflectedAxisData M, L.reflected = some r →
          ∃ P : ReflectedPlaneClass X L w'.chart, P.planeClass = r.planeClass) →
      ∀ (D : StoppedChartData X L w w' gamma ctrim eta),
        (∃ Bfull Blin : ℝ → CylinderTensor 2 → CylinderTensor 2,
          CutoffEquations X.m D.chi D.chi_smooth D.Q D.G ctrim D.S D.F
            Bfull Blin C_B δ Ccomm Cexp ccomm) →
        (∀ s ∈ Set.Icc D.S D.F, ∀ p : Cylinder, |axial p| < 1 →
          letI : MetricSpace M := inducedMetricSpace (w.flow.base.metric (rescaledTime s))
          letI : MetricSpace M := inducedMetricSpace (w'.flow.base.metric (rescaledTime s))
          (riemannianEDistOf (w.flow.base.metric (rescaledTime s))
            (w.chart s p) (w.chart s (p.1, 0))).toReal ≤
            (L.Cstar : ℝ) * Real.exp (-(s / 2)) ∧
          (riemannianEDistOf (w'.flow.base.metric (rescaledTime s))
            (D.comp.toFun s p) (w'.chart s (p.1, 0))).toReal ≤
            (L.Cstar : ℝ) * Real.exp (-(s / 2))) →
        let lam : ℝ := axisLambda L.kind
        let Λbh : ℝ := w.functionals.shape
          (fastSecant (normalizedInitial w) (normalizedInitial w') gamma)
        ∃ (Csharp : ℝ → CylinderTensor 2) (cb : ℝ → ℝ) (r : ℝ → CylinderTensor 2),
          (∀ s ∈ Set.Icc D.S D.F,
            DecomposesOn (cylinderSlab 1) (fun y => T.profile y) (D.G s) (D.Q s)
              (Csharp s) cylinderDx2Tensor cylinderSphereTensor (D.aCoeff s)
              (gamma * Real.exp (lam * s) * cb s)
              (gamma * Real.exp (lam * s) * Λbh) (r s)) ∧
          (∀ s ∈ Set.Icc D.S D.F, |cb s| ≤ C_b) ∧
          (∀ s ∈ Set.Icc D.S D.F,
            l2NormTensorOn (cylinderSlab 1) (r s) ≤
              εr gamma * gamma * Real.exp (lam * s)) ∧
          (∀ s ∈ Set.Icc D.S D.F,
            cylinderC2Distance (D.Q s) + cylinderC2Distance (D.G s) ≤ ε0 gamma) ∧
          (∀ s ∈ Set.Icc D.S D.F,
            l2NormTensorOn (cylinderSlab 1) (Csharp s - cylinderSphereTensor) ≤
              ε0 gamma) ∧
          (∀ s ∈ Set.Icc D.S D.F,
            twoTestMaximum T (D.Q s) (D.G s) ≤ Mbound * Real.exp (-(X.beta * s)))

/-- `lem:scalar-stopped-times` follows from the quantitative `prop:test` and the
shape-forward decomposition interface.  At each stopped slice the two scalar measurements are
the two-test maximum; the quantitative estimate bounds `|a(s)| + |q(s)|`, and the interface
identifies `q(s) = γ e^{λs} Λ_b(h)` and bounds the remainder and the `dx²` column.  The two
conclusions follow respectively from the measurement itself and from the centre-ball decay
`M_s ≤ M_bound e^{-βs}`. -/
theorem lemScalarStoppedTimes_of
    (hQuant : ∀ T : ScalarTestPair, IsAxialTest T → PropTestQuantitativeCore T)
    (hInput : ∀ (M : Type u) [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M]
      [ConnectedSpace M]
      [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M] [MeasurableSpace M] [BorelSpace M]
      (X : CylinderExponents)
      (L : Marking X (M := M))
      (T : ScalarTestPair) (K : Set (Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M))
      (B₀ Ay δ : ℝ) (C_B : ℝ) (Ccomm : ℝ) (Cexp : ℝ) (ccomm : ℝ) (ctrim : ℝ)
      (eta : ℝ → ℝ),
      LemScalarStoppedTimesInputs M X L T K B₀ Ay δ C_B Ccomm Cexp ccomm ctrim eta) :
    LemScalarStoppedTimesStatement.{u} := by
  intro M htop hchart hman hcomp ht2 hconn X L T K B₀ Ay δ C_B Ccomm Cexp ccomm ctrim eta
    hT hkind hK hlife hB0 hAy hδ hCB hCcomm hccomm hct0 hct4 hctc heta
  have hman1 : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M :=
    IsManifold.of_le (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) (n := (∞ : ℕ∞ω))
      (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  have hborel : @BorelSpace M htop (borel M) := @BorelSpace.mk M htop (borel M) rfl
  obtain ⟨gstar, C_b, Mbound, εr, ε0, hgstar0, hgstarlt, hCb0, hM0,
    hεr0, hε00, hεrlim, hε0lim, hdata⟩ :=
    @hInput M htop hchart hman hcomp ht2 hconn hman1 (borel M) hborel
      X L T K B₀ Ay δ C_B Ccomm Cexp ccomm ctrim eta hT hkind hK hlife
      hB0 hAy hδ hCB hCcomm hccomm hct0 hct4 hctc heta
  obtain ⟨ε0t, Ct, hε0t, hCt0, hquant⟩ := hQuant T hT 1 le_rfl
  have hε0ev : ∀ᶠ γ : ℝ in 𝓝 0, ε0 γ < ε0t :=
    hε0lim.eventually (isOpen_Iio.mem_nhds hε0t)
  have hnhds : {γ : ℝ | ε0 γ < ε0t} ∈ 𝓝 (0 : ℝ) := hε0ev
  rw [Metric.mem_nhds_iff] at hnhds
  obtain ⟨δ0, hδ0pos, hδ0ball⟩ := hnhds
  set gstar' : ℝ := min gstar (min (1 / 4) (δ0 / 2)) with hgstar'def
  have hgstar'0 : 0 < gstar' := by
    rw [hgstar'def]
    exact lt_min hgstar0 (lt_min (by norm_num) (by positivity))
  have hgstar'lt : gstar' < 1 := by
    rw [hgstar'def]
    exact lt_of_le_of_lt (min_le_right _ _)
      (lt_of_le_of_lt (min_le_left _ _) (by norm_num))
  have hgstar'le : gstar' ≤ gstar := by
    rw [hgstar'def]
    exact min_le_left _ _
  refine ⟨fun γ => Ct * (εr γ + ε0 γ * C_b), gstar', max Ct (Ct * Mbound),
    hgstar'0, hgstar'lt, lt_of_lt_of_le hCt0 (le_max_left _ _), ?_, ?_, ?_⟩
  · intro γ
    exact mul_nonneg hCt0.le (add_nonneg (hεr0 γ) (mul_nonneg (hε00 γ) hCb0))
  · have h1 : Tendsto (fun γ : ℝ => εr γ + ε0 γ * C_b) (𝓝 0) (𝓝 0) := by
      have h2 : Tendsto (fun γ : ℝ => ε0 γ * C_b) (𝓝 0) (𝓝 0) := by
        simpa using hε0lim.mul_const C_b
      simpa using hεrlim.add h2
    simpa using h1.const_mul Ct
  · intro gamma w w' hγ0 hγg hwK hw'K hsec hmark hrefl D hCut hBall
    dsimp only
    set lam : ℝ := axisLambda L.kind with hlam
    set Λbh : ℝ := w.functionals.shape
      (fastSecant (normalizedInitial w) (normalizedInitial w') gamma) with hΛbh
    have hγgstar : gamma ≤ gstar := le_trans hγg hgstar'le
    have hγδ : gamma < δ0 := by
      have h1 : gamma ≤ δ0 / 2 := le_trans hγg (le_trans (min_le_right _ _) (min_le_right _ _))
      linarith
    have hε0small : ε0 gamma < ε0t := by
      have hγlt : |gamma| < δ0 := by
        rw [abs_of_pos hγ0]
        exact hγδ
      exact hδ0ball (by simpa [Real.dist_eq] using hγlt)
    obtain ⟨Csharp, cb, r, hdec, hcb, hr, hω, hCs, hM⟩ :=
      hdata gamma w w' hγ0 hγgstar hwK hw'K hsec hmark hrefl D hCut hBall
    intro s hs
    have hωs : cylinderC2Distance (D.Q s) + cylinderC2Distance (D.G s) ≤ ε0t :=
      le_of_lt (lt_of_le_of_lt (hω s hs) hε0small)
    have hCss : l2NormTensorOn (cylinderSlab 1) (Csharp s - cylinderSphereTensor) ≤ ε0t :=
      le_of_lt (lt_of_le_of_lt (hCs s hs) hε0small)
    have hq := hquant (D.Q s) (D.G s) (Csharp s) (D.aCoeff s)
      (gamma * Real.exp (lam * s) * cb s) (gamma * Real.exp (lam * s) * Λbh) (r s)
      hωs hCss (hdec s hs)
    have he : 0 < gamma * Real.exp (lam * s) := mul_pos hγ0 (Real.exp_pos _)
    have hbabs : |gamma * Real.exp (lam * s) * cb s| =
        gamma * Real.exp (lam * s) * |cb s| := by
      rw [abs_mul, abs_mul, abs_of_pos hγ0, abs_of_pos (Real.exp_pos _)]
    have hqabs : |gamma * Real.exp (lam * s) * Λbh| =
        gamma * Real.exp (lam * s) * |Λbh| := by
      rw [abs_mul, abs_mul, abs_of_pos hγ0, abs_of_pos (Real.exp_pos _)]
    have hq' := hq
    rw [hbabs, hqabs] at hq'
    have hbnd : |D.aCoeff s| + gamma * Real.exp (lam * s) * |Λbh| ≤
        Ct * twoTestMaximum T (D.Q s) (D.G s) +
          Ct * (εr gamma + ε0 gamma * C_b) * (gamma * Real.exp (lam * s)) := by
      have h1 : Ct * l2NormTensorOn (cylinderSlab 1) (r s) ≤
          Ct * (εr gamma * (gamma * Real.exp (lam * s))) :=
        mul_le_mul_of_nonneg_left (by simpa only [mul_assoc] using hr s hs) hCt0.le
      have hb2 : gamma * Real.exp (lam * s) * |cb s| ≤
          C_b * (gamma * Real.exp (lam * s)) := by
        rw [mul_comm C_b (gamma * Real.exp (lam * s))]
        exact mul_le_mul_of_nonneg_left (hcb s hs) (le_of_lt he)
      have h2 : (cylinderC2Distance (D.Q s) + cylinderC2Distance (D.G s)) *
          (gamma * Real.exp (lam * s) * |cb s|) ≤
          ε0 gamma * (C_b * (gamma * Real.exp (lam * s))) := by
        have hω' := hω s hs
        exact mul_le_mul hω' hb2 (mul_nonneg (le_of_lt he) (abs_nonneg _)) (hε00 gamma)
      have h3 : Ct * ((cylinderC2Distance (D.Q s) + cylinderC2Distance (D.G s)) *
          (gamma * Real.exp (lam * s) * |cb s|)) ≤
          Ct * (ε0 gamma * (C_b * (gamma * Real.exp (lam * s)))) :=
        mul_le_mul_of_nonneg_left h2 hCt0.le
      calc |D.aCoeff s| + gamma * Real.exp (lam * s) * |Λbh|
          ≤ Ct * (twoTestMaximum T (D.Q s) (D.G s) +
              l2NormTensorOn (cylinderSlab 1) (r s) +
              (cylinderC2Distance (D.Q s) + cylinderC2Distance (D.G s)) *
                (gamma * Real.exp (lam * s) * |cb s|)) := hq'
        _ = Ct * twoTestMaximum T (D.Q s) (D.G s) +
              Ct * l2NormTensorOn (cylinderSlab 1) (r s) +
              Ct * ((cylinderC2Distance (D.Q s) + cylinderC2Distance (D.G s)) *
                (gamma * Real.exp (lam * s) * |cb s|)) := by ring
        _ ≤ Ct * twoTestMaximum T (D.Q s) (D.G s) +
              Ct * (εr gamma * (gamma * Real.exp (lam * s))) +
              Ct * (ε0 gamma * (C_b * (gamma * Real.exp (lam * s)))) := by linarith
        _ = Ct * twoTestMaximum T (D.Q s) (D.G s) +
              Ct * (εr gamma + ε0 gamma * C_b) * (gamma * Real.exp (lam * s)) := by ring
    have hMs0 : 0 ≤ twoTestMaximum T (D.Q s) (D.G s) :=
      twoTestMaximum_nonneg T (D.Q s) (D.G s)
    have hCmax : Ct ≤ max Ct (Ct * Mbound) := le_max_left _ _
    have hE0 : 0 ≤ gamma * Real.exp (lam * s) := le_of_lt he
    constructor
    · have hCtM : Ct * twoTestMaximum T (D.Q s) (D.G s) ≤
          max Ct (Ct * Mbound) * twoTestMaximum T (D.Q s) (D.G s) :=
        mul_le_mul_of_nonneg_right hCmax hMs0
      linarith
    · have hβ0 : 0 ≤ Real.exp (-(X.beta * s)) := le_of_lt (Real.exp_pos _)
      have hCtM : Ct * twoTestMaximum T (D.Q s) (D.G s) ≤
          Ct * (Mbound * Real.exp (-(X.beta * s))) :=
        mul_le_mul_of_nonneg_left (hM s hs) hCt0.le
      have hCM : Ct * Mbound ≤ max Ct (Ct * Mbound) := le_max_right _ _
      have hCMe : Ct * Mbound * Real.exp (-(X.beta * s)) ≤
          max Ct (Ct * Mbound) * Real.exp (-(X.beta * s)) :=
        mul_le_mul_of_nonneg_right hCM hβ0
      linarith

/-! ## The integrated scalar transport estimate -/

/-- The exponential-difference bound for a scalar transported by `m' = -m + E` with a forcing
of size `|E(t)| ≤ C_M e^{-βt}` (`paper/generic-type-i.tex`, line 17141 and the Duhamel
formula preceding eq:necessary-two-flow-bound).  This is the analytic step behind the middle
conclusion of `lem:stopped-chart-overlap`; it uses only the Duhamel identity and the
pointwise forcing bound, not the conclusion. -/
lemma exp_transport_bound {u v β CM : ℝ} {E : ℝ → ℝ}
    (huv : u ≤ v) (hβ : β < 1)
    (hE : ∀ t : ℝ, |E t| ≤ CM * Real.exp (-(β * t)))
    (hcont : Continuous E) :
    |∫ t in u..v, Real.exp (-(v - t)) * E t| ≤
      CM * Real.exp (-(β * v)) *
        (1 - Real.exp (-((1 - β) * (v - u)))) / (1 - β) := by
  have hβpos : 0 < 1 - β := by linarith
  have hCM0 : 0 ≤ CM := by
    have h := le_trans (abs_nonneg (E u)) (hE u)
    by_contra hneg
    have hlt : CM * Real.exp (-(β * u)) < 0 :=
      mul_neg_of_neg_of_pos (lt_of_not_ge hneg) (Real.exp_pos _)
    linarith
  have h1 : |∫ t in u..v, Real.exp (-(v - t)) * E t| ≤
      ∫ t in u..v, |Real.exp (-(v - t)) * E t| :=
    intervalIntegral.abs_integral_le_integral_abs huv
  have h2 : (∫ t in u..v, |Real.exp (-(v - t)) * E t|) ≤
      ∫ t in u..v, Real.exp (-(v - t)) * (CM * Real.exp (-(β * t))) := by
    apply intervalIntegral.integral_mono_on (μ := volume) (hab := huv)
    · have hc : Continuous (fun t : ℝ => |Real.exp (-(v - t)) * E t|) := by fun_prop
      exact hc.intervalIntegrable u v
    · have hc : Continuous (fun t : ℝ =>
          Real.exp (-(v - t)) * (CM * Real.exp (-(β * t)))) := by fun_prop
      exact hc.intervalIntegrable u v
    · intro t _
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (hE t) (le_of_lt (Real.exp_pos _))
  have hpt : ∀ t : ℝ, Real.exp (-(v - t)) * (CM * Real.exp (-(β * t))) =
      CM * Real.exp (-v) * Real.exp ((1 - β) * t) := by
    intro t
    have h1 : Real.exp (-(v - t)) = Real.exp (-v) * Real.exp t := by
      rw [show -(v - t) = -v + t by ring, Real.exp_add]
    have h2 : Real.exp t * Real.exp (-(β * t)) = Real.exp ((1 - β) * t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [h1]
    calc Real.exp (-v) * Real.exp t * (CM * Real.exp (-(β * t)))
        = CM * Real.exp (-v) * (Real.exp t * Real.exp (-(β * t))) := by ring
      _ = CM * Real.exp (-v) * Real.exp ((1 - β) * t) := by rw [h2]
  have h3 : (∫ t in u..v, Real.exp (-(v - t)) * (CM * Real.exp (-(β * t)))) =
      CM * Real.exp (-v) * (Real.exp ((1 - β) * v) - Real.exp ((1 - β) * u)) /
        (1 - β) := by
    calc (∫ t in u..v, Real.exp (-(v - t)) * (CM * Real.exp (-(β * t))))
        = ∫ t in u..v, CM * Real.exp (-v) * Real.exp ((1 - β) * t) := by
          apply intervalIntegral.integral_congr
          intro t _
          exact hpt t
      _ = CM * Real.exp (-v) * ∫ t in u..v, Real.exp ((1 - β) * t) := by
          rw [intervalIntegral.integral_const_mul]
      _ = CM * Real.exp (-v) *
          ((1 - β)⁻¹ * (Real.exp ((1 - β) * v) - Real.exp ((1 - β) * u))) := by
          rw [intervalIntegral.integral_comp_mul_left (f := fun x : ℝ => Real.exp x)
            (c := 1 - β) (ne_of_gt hβpos)]
          simp only [smul_eq_mul, integral_exp]
      _ = CM * Real.exp (-v) * (Real.exp ((1 - β) * v) - Real.exp ((1 - β) * u)) /
            (1 - β) := by
          field_simp
  have h4 : CM * Real.exp (-v) *
        (Real.exp ((1 - β) * v) - Real.exp ((1 - β) * u)) / (1 - β) =
      CM * Real.exp (-(β * v)) *
        (1 - Real.exp (-((1 - β) * (v - u)))) / (1 - β) := by
    have hA : Real.exp (-v) * Real.exp ((1 - β) * v) = Real.exp (-(β * v)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hB : Real.exp (-v) * Real.exp ((1 - β) * u) =
        Real.exp (-(β * v)) * Real.exp (-((1 - β) * (v - u))) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have hexpand : Real.exp (-v) *
        (Real.exp ((1 - β) * v) - Real.exp ((1 - β) * u)) =
        Real.exp (-(β * v)) * (1 - Real.exp (-((1 - β) * (v - u)))) := by
      rw [mul_sub, hA, hB]
      ring
    rw [show CM * Real.exp (-v) *
          (Real.exp ((1 - β) * v) - Real.exp ((1 - β) * u)) / (1 - β)
        = CM * (Real.exp (-v) *
          (Real.exp ((1 - β) * v) - Real.exp ((1 - β) * u))) / (1 - β) by ring]
    rw [hexpand]
    ring
  calc |∫ t in u..v, Real.exp (-(v - t)) * E t|
      ≤ ∫ t in u..v, |Real.exp (-(v - t)) * E t| := h1
    _ ≤ ∫ t in u..v, Real.exp (-(v - t)) * (CM * Real.exp (-(β * t))) := h2
    _ = CM * Real.exp (-v) * (Real.exp ((1 - β) * v) - Real.exp ((1 - β) * u)) /
          (1 - β) := h3
    _ = CM * Real.exp (-(β * v)) *
          (1 - Real.exp (-((1 - β) * (v - u)))) / (1 - β) := h4

/-! ## A standalone exponent identity used by the two-flow estimate -/

/-- The exponential ratio `e^{-βH}/(γ e^{λH})` is the power `γ^{D(β+λ)-1}` when
`H = D log(1/γ)`. -/
lemma exp_decay_ratio_eq_rpow {gamma β lam d H : ℝ}
    (hγ0 : 0 < gamma) (hH : H = d * Real.log (1 / gamma)) :
    Real.exp (-(β * H)) / (gamma * Real.exp (lam * H)) =
      gamma ^ (d * (β + lam) - 1) := by
  have hL : Real.log (1 / gamma) = - Real.log gamma := by
    rw [one_div, Real.log_inv]
  have hexp1 : Real.exp (-(β * H)) = gamma ^ (β * d) := by
    rw [hH, hL]
    rw [show -(β * (d * -Real.log gamma)) = Real.log gamma * (β * d) by ring]
    rw [Real.rpow_def_of_pos hγ0]
  have hexp2 : Real.exp (lam * H) = gamma ^ (-(lam * d)) := by
    rw [hH, hL]
    rw [show lam * (d * -Real.log gamma) = Real.log gamma * (-(lam * d)) by ring]
    rw [Real.rpow_def_of_pos hγ0]
  rw [hexp1, hexp2]
  have hmul : gamma * gamma ^ (-(lam * d)) = gamma ^ (1 - lam * d) := by
    rw [show (1 : ℝ) - lam * d = 1 + -(lam * d) by ring]
    rw [Real.rpow_add hγ0]
    simp
  rw [hmul]
  rw [← Real.rpow_sub hγ0]
  congr 1
  ring

end GenericTypeI

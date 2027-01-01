/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowLaplacianChartAlgebraSplit
import RicciFlow.Bamler.Structure.LimitRowGradSqFormulaC1Proof

/-! # (Δ-alg): the chart formula of `Δf` has uniform `C¹` bounds (job J538)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `eq_q_infty_idenitities` (l.5753), at the
row level; Bamler II, arXiv:2008.09298v2, Theorem 9.31 (`Thm_smooth_convergence`).

Target: (Δ-alg) `LimitRowLaplacianFormulaC1Statement` (`LimitRowLaplacianChartAlgebraSplit.lean`),
the twin of the proved (G-2b-alg) `limitRowGradSqFormulaC1` (J499).

*Proof.* A small calculus of "value plus derivative norm at a point" (`LrlcC1At`): it is closed
under sums, products, quotients by a function whose reciprocal is controlled, and continuous linear
functionals of a differentiable map. The formula `lrlcTrace(G, ∂G, Φ, ∂Φ, ∂²Φ)` is a finite sum of
products of the primitives `(G⁻¹)_{ij}`, `∂_mG_{ij}`, `Φ⁻¹`, `∂_iΦ`, `∂_i∂_jΦ`
(`lrlcf_trace_C1`), so a common bound `K` on the primitives bounds the formula by
`lrlcfBound ι K`. Primitives: `(G⁻¹)_{ij}` is an entry functional of the ring inverse of
`A = lrgsfOp G` (`lrlcfEntry_inv`), and coercivity gives `‖A⁻¹‖ ≤ λ⁻¹` and
`‖D(A⁻¹)‖ ≤ λ⁻² ‖DA‖` (`lrlcf_ringInverse_C1`, through `lrgsf_inverse_bound` and
`hasFDerivAt_ringInverse`); `∂_mG_{ij}`, `∂_iΦ`, `∂_i∂_jΦ` are continuous linear functionals of
`DG`, `DΦ`, `D²Φ`, with derivatives `D²G`, `D²Φ`, `D³Φ`; `Φ⁻¹` uses `Φ ≥ c₀`. Uniform inputs on
`B̄(w, ε)`: `limitRowScalarChartGramC3Bound` (`‖DG‖`, `‖D²G‖`), the (KJ-3) hypothesis
(`‖DΦ‖`, `‖D²Φ‖`, `‖D³Φ‖`), `D.chartLower` (coercivity, via `lrgsf_coercive`) and `density_lower`
at `σ = 0` (`Φ ≥ c₀`).

Proved here: `limitRowLaplacianFormulaC1` ((Δ-alg), hypothesis-free),
`limitRowLaplacianChartAlgebra_of_readEq` ((KJ-Δ′) over (Δ-id-pt) alone) and
`weakBckwdsDevRowLocalJetBoundC3'_of_readEq` (hDevWA (J) over (Δ-id-pt) alone).

No `NashRowStarCover`, `NashRowOriginalRadius*`, `Box216BridgeTransport`, CurvBall hypothesis,
`hessTensorAt`, all-`φ` or all-`Δ` hypothesis, and no `ℛ = ℛ*`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry
open DifferentialGeometry.Analysis (coefficientGram coefficientGramCLM)
open scoped Matrix
open DifferentialGeometry.Tensor.Coordinates (chartModelBasis)
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal NNReal Topology RealInnerProductSpace
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## Generic: value plus derivative bounds at a point -/

section Generic

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Value plus derivative bound at a point**: `f` is differentiable at `x` and
`|f x| + ‖Df(x)‖ ≤ K`. -/
def LrlcC1At (f : X → ℝ) (x : X) (K : ℝ) : Prop :=
  DifferentiableAt ℝ f x ∧ ‖f x‖ + ‖fderiv ℝ f x‖ ≤ K

theorem LrlcC1At.mono {f : X → ℝ} {x : X} {K K' : ℝ} (h : LrlcC1At f x K) (hK : K ≤ K') :
    LrlcC1At f x K' :=
  ⟨h.1, h.2.trans hK⟩

theorem LrlcC1At.nonneg {f : X → ℝ} {x : X} {K : ℝ} (h : LrlcC1At f x K) : 0 ≤ K :=
  (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans h.2

theorem lrlcC1At_const (c : ℝ) (x : X) : LrlcC1At (fun _ : X => c) x ‖c‖ := by
  refine ⟨differentiableAt_const c, ?_⟩
  rw [fderiv_const_apply, norm_zero, add_zero]

theorem LrlcC1At.add {f g : X → ℝ} {x : X} {K₁ K₂ : ℝ} (hf : LrlcC1At f x K₁)
    (hg : LrlcC1At g x K₂) : LrlcC1At (fun y => f y + g y) x (K₁ + K₂) := by
  have h : HasFDerivAt (fun y => f y + g y) (fderiv ℝ f x + fderiv ℝ g x) x :=
    hf.1.hasFDerivAt.add hg.1.hasFDerivAt
  refine ⟨h.differentiableAt, ?_⟩
  rw [h.fderiv]
  have := norm_add_le (f x) (g x)
  have := norm_add_le (fderiv ℝ f x) (fderiv ℝ g x)
  linarith [hf.2, hg.2]

theorem LrlcC1At.sub {f g : X → ℝ} {x : X} {K₁ K₂ : ℝ} (hf : LrlcC1At f x K₁)
    (hg : LrlcC1At g x K₂) : LrlcC1At (fun y => f y - g y) x (K₁ + K₂) := by
  have h : HasFDerivAt (fun y => f y - g y) (fderiv ℝ f x - fderiv ℝ g x) x :=
    hf.1.hasFDerivAt.sub hg.1.hasFDerivAt
  refine ⟨h.differentiableAt, ?_⟩
  rw [h.fderiv]
  have := norm_sub_le (f x) (g x)
  have := norm_sub_le (fderiv ℝ f x) (fderiv ℝ g x)
  linarith [hf.2, hg.2]

theorem LrlcC1At.neg {f : X → ℝ} {x : X} {K : ℝ} (hf : LrlcC1At f x K) :
    LrlcC1At (fun y => -f y) x K := by
  have h : HasFDerivAt (fun y => -f y) (-fderiv ℝ f x) x := hf.1.hasFDerivAt.neg
  refine ⟨h.differentiableAt, ?_⟩
  rw [h.fderiv, norm_neg, norm_neg]
  exact hf.2

theorem LrlcC1At.mul {f g : X → ℝ} {x : X} {K₁ K₂ : ℝ} (hf : LrlcC1At f x K₁)
    (hg : LrlcC1At g x K₂) : LrlcC1At (fun y => f y * g y) x (K₁ * K₂) := by
  have h : HasFDerivAt (fun y => f y * g y) (f x • fderiv ℝ g x + g x • fderiv ℝ f x) x :=
    hf.1.hasFDerivAt.mul hg.1.hasFDerivAt
  refine ⟨h.differentiableAt, ?_⟩
  rw [h.fderiv, norm_mul]
  have e2 := norm_add_le (f x • fderiv ℝ g x) (g x • fderiv ℝ f x)
  rw [norm_smul, norm_smul] at e2
  have a0 := norm_nonneg (f x)
  have a1 := norm_nonneg (fderiv ℝ f x)
  have b0 := norm_nonneg (g x)
  have b1 := norm_nonneg (fderiv ℝ g x)
  have hK := mul_le_mul hf.2 hg.2 (by positivity) hf.nonneg
  nlinarith [mul_nonneg a1 b1]

theorem lrlcC1At_sum {ι : Type*} (s : Finset ι) {f : ι → X → ℝ} {x : X} {K : ι → ℝ}
    (h : ∀ i ∈ s, LrlcC1At (f i) x (K i)) :
    LrlcC1At (fun y => ∑ i ∈ s, f i y) x (∑ i ∈ s, K i) := by
  have hd : HasFDerivAt (fun y => ∑ i ∈ s, f i y) (∑ i ∈ s, fderiv ℝ (f i) x) x :=
    HasFDerivAt.fun_sum fun i hi => (h i hi).1.hasFDerivAt
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.fderiv]
  calc ‖∑ i ∈ s, f i x‖ + ‖∑ i ∈ s, fderiv ℝ (f i) x‖
      ≤ ∑ i ∈ s, ‖f i x‖ + ∑ i ∈ s, ‖fderiv ℝ (f i) x‖ :=
        add_le_add (norm_sum_le _ _) (norm_sum_le _ _)
    _ = ∑ i ∈ s, (‖f i x‖ + ‖fderiv ℝ (f i) x‖) := Finset.sum_add_distrib.symm
    _ ≤ ∑ i ∈ s, K i := Finset.sum_le_sum fun i hi => (h i hi).2

theorem LrlcC1At.div {f Φ : X → ℝ} {x : X} {K₁ K₂ : ℝ} (hf : LrlcC1At f x K₁)
    (hΦ : LrlcC1At (fun y => (Φ y)⁻¹) x K₂) :
    LrlcC1At (fun y => f y / Φ y) x (K₁ * K₂) := by
  simp only [div_eq_mul_inv]
  exact hf.mul hΦ

theorem LrlcC1At.div_sq {f Φ : X → ℝ} {x : X} {K₁ K₂ : ℝ} (hf : LrlcC1At f x K₁)
    (hΦ : LrlcC1At (fun y => (Φ y)⁻¹) x K₂) :
    LrlcC1At (fun y => f y / Φ y ^ 2) x (K₁ * (K₂ * K₂)) := by
  have e : (fun y => f y / Φ y ^ 2) = fun y => f y * ((Φ y)⁻¹ * (Φ y)⁻¹) := by
    funext y
    rw [div_eq_mul_inv, sq, mul_inv]
  rw [e]
  exact hf.mul (hΦ.mul hΦ)

/-- **A continuous linear functional of a differentiable map.** -/
theorem lrlcC1At_clm {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (P : W →L[ℝ] ℝ)
    {h : X → W} {x : X} (hh : DifferentiableAt ℝ h x) :
    LrlcC1At (fun y => P (h y)) x (‖P‖ * (‖h x‖ + ‖fderiv ℝ h x‖)) := by
  have hd : HasFDerivAt (fun y => P (h y)) (P.comp (fderiv ℝ h x)) x :=
    P.hasFDerivAt.comp x hh.hasFDerivAt
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.fderiv, mul_add]
  exact add_le_add (P.le_opNorm _) (P.opNorm_comp_le _)

/-- **The reciprocal of a function bounded below by `c₀ > 0`.** -/
theorem lrlcC1At_inv {Φ : X → ℝ} {x : X} (hΦ : DifferentiableAt ℝ Φ x) {c₀ S : ℝ}
    (hc₀ : 0 < c₀) (hΦx : c₀ ≤ Φ x) (hS : ‖fderiv ℝ Φ x‖ ≤ S) :
    LrlcC1At (fun y => (Φ y)⁻¹) x (c₀⁻¹ + c₀⁻¹ ^ 2 * S) := by
  have hpos : 0 < Φ x := hc₀.trans_le hΦx
  have hd : HasFDerivAt (fun y => (Φ y)⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-(Φ x ^ 2)⁻¹)).comp (fderiv ℝ Φ x)) x :=
    (hasFDerivAt_inv hpos.ne').comp x hΦ.hasFDerivAt
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.fderiv]
  have h1 : ‖(Φ x)⁻¹‖ ≤ c₀⁻¹ := by
    rw [norm_inv, Real.norm_eq_abs, abs_of_pos hpos]
    exact inv_anti₀ hc₀ hΦx
  have h2 : ‖(ContinuousLinearMap.toSpanSingleton ℝ (-(Φ x ^ 2)⁻¹)).comp (fderiv ℝ Φ x)‖ ≤
      c₀⁻¹ ^ 2 * S := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [ContinuousLinearMap.norm_toSpanSingleton, norm_neg, norm_inv, norm_pow,
      Real.norm_eq_abs, abs_of_pos hpos, ← inv_pow]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (inv_anti₀ hc₀ hΦx) 2) hS
      (norm_nonneg _) (by positivity)
  linarith

/-- **The ring inverse of a coercive operator family**: `‖A⁻¹‖ ≤ λ⁻¹` and
`‖D(A⁻¹)‖ ≤ λ⁻² ‖DA‖` (`D(A⁻¹) = -A⁻¹ (DA) A⁻¹`). -/
theorem lrlcf_ringInverse_C1 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {A : X → V →L[ℝ] V} {A' : X →L[ℝ] V →L[ℝ] V} {x : X}
    (hA : HasFDerivAt A A' x) {lam : ℝ} (hlam : 0 < lam)
    (hcoer : ∀ u, lam * ‖u‖ ^ 2 ≤ ⟪u, A x u⟫) :
    DifferentiableAt ℝ (fun y => Ring.inverse (A y)) x ∧
      ‖Ring.inverse (A x)‖ + ‖fderiv ℝ (fun y => Ring.inverse (A y)) x‖ ≤
        lam⁻¹ + lam⁻¹ ^ 2 * ‖A'‖ := by
  obtain ⟨U, hUA, hUn⟩ := lrgsf_inverse_bound hlam hcoer
  have hRi : Ring.inverse (A x) = ↑U⁻¹ := by
    rw [← hUA]
    exact Ring.inverse_unit U
  have hI : HasFDerivAt (fun y => Ring.inverse (A y))
      ((-ContinuousLinearMap.mulLeftRight ℝ (V →L[ℝ] V) ↑U⁻¹ ↑U⁻¹).comp A') x := by
    have h := hasFDerivAt_ringInverse (𝕜 := ℝ) U
    rw [hUA] at h
    exact h.comp x hA
  refine ⟨hI.differentiableAt, ?_⟩
  rw [hI.fderiv, hRi]
  have hI'n : ‖(-ContinuousLinearMap.mulLeftRight ℝ (V →L[ℝ] V) ↑U⁻¹ ↑U⁻¹).comp A'‖ ≤
      lam⁻¹ ^ 2 * ‖A'‖ := by
    calc _ ≤ ‖-ContinuousLinearMap.mulLeftRight ℝ (V →L[ℝ] V) ↑U⁻¹ ↑U⁻¹‖ * ‖A'‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (‖(↑U⁻¹ : V →L[ℝ] V)‖ * ‖(↑U⁻¹ : V →L[ℝ] V)‖) * ‖A'‖ := by
          rw [norm_neg]
          exact mul_le_mul_of_nonneg_right
            (ContinuousLinearMap.opNorm_mulLeftRight_apply_apply_le ℝ (V →L[ℝ] V) _ _)
            (norm_nonneg _)
      _ ≤ lam⁻¹ ^ 2 * ‖A'‖ := by
          rw [sq]
          gcongr
  linarith

/-- The matrix inverse is the ring inverse of the operator (for every matrix; both vanish when
the matrix is singular). -/
theorem lrlcf_toEuclideanCLM_inv {ι : Type*} [Fintype ι] [DecidableEq ι] (N : Matrix ι ι ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) N⁻¹ = Ring.inverse (Matrix.toEuclideanCLM (𝕜 := ℝ) N) := by
  by_cases h : IsUnit N.det
  · let U : (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)ˣ :=
      ⟨Matrix.toEuclideanCLM (𝕜 := ℝ) N, Matrix.toEuclideanCLM (𝕜 := ℝ) N⁻¹,
        by rw [← map_mul, Matrix.mul_nonsing_inv _ h, map_one],
        by rw [← map_mul, Matrix.nonsing_inv_mul _ h, map_one]⟩
    exact (Ring.inverse_unit U).symm
  · have h1 : ¬ IsUnit (Matrix.toEuclideanCLM (𝕜 := ℝ) N) := by
      intro hu
      apply h
      have h2 : IsUnit N := by
        have h3 := hu.map (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι)).symm
        simpa using h3
      exact (Matrix.isUnit_iff_isUnit_det _).1 h2
    rw [Ring.inverse_non_unit _ h1, Matrix.nonsing_inv_apply_not_isUnit _ h, map_zero]

/-- **The entry functional** `T ↦ (T e_j)_i` of operators of Euclidean space. -/
def lrlcfEntry {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).comp
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ι) (EuclideanSpace.single j (1 : ℝ)))

/-- **The entries of `G⁻¹`** through the ring inverse of `lrgsfOp G`. -/
theorem lrlcfEntry_inv {ι : Type*} [Fintype ι] [DecidableEq ι] (G : ι → ι → ℝ) (i j : ι) :
    (Matrix.of G)⁻¹ i j = lrlcfEntry i j (Ring.inverse (lrgsfOp ι G)) := by
  rw [lrgsfOp_apply, ← lrlcf_toEuclideanCLM_inv]
  simp [lrlcfEntry]

/-- The explicit bound of `lrlcf_trace_C1`. -/
def lrlcfBound (ι : Type*) [Fintype ι] (K : ℝ) : ℝ :=
  ∑ _i : ι, ∑ _j : ι, K * (K * K + K * K * (K * K) +
    ∑ _l : ι, ‖(1 / 2 : ℝ)‖ * (∑ _m : ι, K * (K + K + K)) * K * K)

/-- **Generic: `C¹` bound of the trace formula** from a common bound `K` on its primitives
`(G⁻¹)_{ij}`, `∂_mG_{ij}`, `Φ⁻¹`, `∂_iΦ`, `∂_i∂_jΦ`. -/
theorem lrlcf_trace_C1 {ι : Type*} [Fintype ι] [DecidableEq ι] (G : X → ι → ι → ℝ)
    (dG : X → ι → ι → ι → ℝ) (Φ : X → ℝ) (ℓ : X → ι → ℝ) (H : X → ι → ι → ℝ) (x : X) (K : ℝ)
    (hinv : ∀ i j, LrlcC1At (fun y => (Matrix.of (G y))⁻¹ i j) x K)
    (hdG : ∀ m i j, LrlcC1At (fun y => dG y m i j) x K)
    (hΦ : LrlcC1At (fun y => (Φ y)⁻¹) x K) (hℓ : ∀ i, LrlcC1At (fun y => ℓ y i) x K)
    (hH : ∀ i j, LrlcC1At (fun y => H y i j) x K) :
    LrlcC1At (fun y => lrlcTrace (G y) (dG y) (Φ y) (ℓ y) (H y)) x (lrlcfBound ι K) := by
  unfold lrlcTrace lrlcfBound
  refine lrlcC1At_sum _ fun i _ => lrlcC1At_sum _ fun j _ => (hinv i j).mul ?_
  refine (((hH i j).neg.div hΦ).add (((hℓ i).mul (hℓ j)).div_sq hΦ)).add ?_
  refine lrlcC1At_sum _ fun l _ => ?_
  refine (((lrlcC1At_const (1 / 2 : ℝ) x).mul ?_).mul (hℓ l)).div hΦ
  exact lrlcC1At_sum _ fun m _ =>
    (hinv l m).mul (((hdG i j m).add (hdG j i m)).sub (hdG m i j))

end Generic

/-! ## The chart primitives -/

section Chart

variable (d : ℕ)

/-- The coordinate vector `(0, e_i)` of the space-time chart, `e = chartModelBasis`. -/
abbrev lrlcfVec (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))) :
    ℝ × EuclideanSpace ℝ (Fin d) :=
  ((0 : ℝ), chartModelBasis (EuclideanSpace ℝ (Fin d)) i)

/-- The functional `T ↦ T(0, e_m)_{ij}` (the partial `∂_mG_{ij}` of `DG`). -/
def lrlcfPG (m i j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))) :
    ((ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) →
      Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) → ℝ)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j :
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) → ℝ) →L[ℝ] ℝ).comp
    ((ContinuousLinearMap.proj i : (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) →
      Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) → ℝ) →L[ℝ]
        (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) → ℝ)).comp
    (ContinuousLinearMap.apply ℝ (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) →
      Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) → ℝ) (lrlcfVec d m)))

/-- The functional `T ↦ T(0, e_i)` (the partial `∂_iΦ` of `DΦ`). -/
def lrlcfPl (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))) :
    ((ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.apply ℝ ℝ (lrlcfVec d i)

/-- The functional `T ↦ T(0, e_i)(0, e_j)` (the partial `∂_i∂_jΦ` of `D²Φ`). -/
def lrlcfPH (i j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))) :
    ((ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ (lrlcfVec d j)).comp
    (ContinuousLinearMap.apply ℝ ((ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ) (lrlcfVec d i))

/-- A common bound on the norms of the primitive functionals. -/
def lrlcfPt : ℝ :=
  ∑ m, ∑ i, ∑ j, ‖lrlcfPG d m i j‖ + ∑ i, ‖lrlcfPl d i‖ + ∑ i, ∑ j, ‖lrlcfPH d i j‖ +
    ∑ i, ∑ j, ‖(lrlcfEntry i j : (EuclideanSpace ℝ
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))) →L[ℝ] EuclideanSpace ℝ
        (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))))) →L[ℝ] ℝ)‖ + 1

theorem lrlcfPt_bounds :
    1 ≤ lrlcfPt d ∧ (∀ m i j, ‖lrlcfPG d m i j‖ ≤ lrlcfPt d) ∧
      (∀ i, ‖lrlcfPl d i‖ ≤ lrlcfPt d) ∧ (∀ i j, ‖lrlcfPH d i j‖ ≤ lrlcfPt d) ∧
      ∀ i j, ‖(lrlcfEntry i j : (EuclideanSpace ℝ
        (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))) →L[ℝ] EuclideanSpace ℝ
          (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))))) →L[ℝ] ℝ)‖ ≤ lrlcfPt d := by
  have a1 : 0 ≤ ∑ m, ∑ i, ∑ j, ‖lrlcfPG d m i j‖ := by positivity
  have a2 : 0 ≤ ∑ i, ‖lrlcfPl d i‖ := by positivity
  have a3 : 0 ≤ ∑ i, ∑ j, ‖lrlcfPH d i j‖ := by positivity
  have a4 : 0 ≤ ∑ i, ∑ j, ‖(lrlcfEntry i j : (EuclideanSpace ℝ
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))) →L[ℝ] EuclideanSpace ℝ
        (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))))) →L[ℝ] ℝ)‖ := by positivity
  refine ⟨by unfold lrlcfPt; linarith, fun m i j => ?_, fun i => ?_, fun i j => ?_,
    fun i j => ?_⟩
  · have h1 := (Finset.single_le_sum (f := fun j => ‖lrlcfPG d m i j‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
      ((Finset.single_le_sum (f := fun i => ∑ j, ‖lrlcfPG d m i j‖)
        (fun _ _ => by positivity) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun m => ∑ i, ∑ j, ‖lrlcfPG d m i j‖)
        (fun _ _ => by positivity) (Finset.mem_univ m)))
    unfold lrlcfPt
    linarith
  · have h1 := Finset.single_le_sum (f := fun i => ‖lrlcfPl d i‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    unfold lrlcfPt
    linarith
  · have h1 := (Finset.single_le_sum (f := fun j => ‖lrlcfPH d i j‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, ‖lrlcfPH d i j‖)
        (fun _ _ => by positivity) (Finset.mem_univ i))
    unfold lrlcfPt
    linarith
  · have h1 := (Finset.single_le_sum (f := fun j => ‖(lrlcfEntry i j : (EuclideanSpace ℝ
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))) →L[ℝ] EuclideanSpace ℝ
        (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))))) →L[ℝ] ℝ)‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, ‖(lrlcfEntry i j : (EuclideanSpace ℝ
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))) →L[ℝ] EuclideanSpace ℝ
        (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))))) →L[ℝ] ℝ)‖)
        (fun _ _ => by positivity) (Finset.mem_univ i))
    unfold lrlcfPt
    linarith

variable {d}

/-- **The pointwise `C¹` bound of the chart formula** from the jets of `G`, `Φ` at `q`,
coercivity `λ` of `G q` and the floor `Φ q ≥ c₀`. -/
theorem lrlcf_pointwise
    {G : ℝ × EuclideanSpace ℝ (Fin d) → Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) →
      Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) → ℝ}
    {Φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {q : ℝ × EuclideanSpace ℝ (Fin d)}
    (hGc : ContDiffAt ℝ ∞ G q) (hΦc : ContDiffAt ℝ ∞ Φ q)
    {S lam c₀ : ℝ} (hlam : 0 < lam) (hc₀ : 0 < c₀)
    (hcoer : ∀ u, lam * ‖u‖ ^ 2 ≤ ⟪u, lrgsfOp _ (G q) u⟫) (hlow : c₀ ≤ Φ q)
    (hΦb : ‖Φ q‖ + ‖iteratedFDeriv ℝ 1 Φ q‖ + ‖iteratedFDeriv ℝ 2 Φ q‖ +
      ‖iteratedFDeriv ℝ 3 Φ q‖ ≤ S)
    (hGb : ‖iteratedFDeriv ℝ 1 G q‖ + ‖iteratedFDeriv ℝ 2 G q‖ +
      ‖iteratedFDeriv ℝ 3 G q‖ ≤ S) :
    LrlcC1At (fun y => lrlcTrace (G y) (fun m i j => fderiv ℝ G y (lrlcfVec d m) i j) (Φ y)
        (fun i => fderiv ℝ Φ y (lrlcfVec d i))
        (fun i j => iteratedFDeriv ℝ 2 Φ y ![lrlcfVec d i, lrlcfVec d j])) q
      (lrlcfBound (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))) (lrlcfPt d * (S + S +
        (lam⁻¹ + lam⁻¹ ^ 2 * (‖lrgsfOp (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))))‖ * S)) +
        (c₀⁻¹ + c₀⁻¹ ^ 2 * S)))) := by
  obtain ⟨hPt1, hPG, hPl, hPH, hPL⟩ := lrlcfPt_bounds d
  set Op := lrgsfOp (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))) with hOp
  -- differentiability
  have hΦd : DifferentiableAt ℝ Φ q := hΦc.differentiableAt (by simp)
  have hdΦ : DifferentiableAt ℝ (fderiv ℝ Φ) q :=
    (hΦc.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hddΦ : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ Φ)) q :=
    ((hΦc.fderiv_right (m := 2) (by simp)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by simp)
  have hGd : DifferentiableAt ℝ G q := hGc.differentiableAt (by simp)
  have hdG : DifferentiableAt ℝ (fderiv ℝ G) q :=
    (hGc.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  -- the derivative norms
  have e1 : ‖fderiv ℝ Φ q‖ = ‖iteratedFDeriv ℝ 1 Φ q‖ := by
    rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ) (x := q) (f := fderiv ℝ Φ)]
    exact norm_iteratedFDeriv_fderiv
  have e2 : ‖fderiv ℝ (fderiv ℝ Φ) q‖ = ‖iteratedFDeriv ℝ 2 Φ q‖ := by
    rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ) (x := q) (f := fderiv ℝ (fderiv ℝ Φ))]
    exact norm_iteratedFDeriv_fderiv.trans norm_iteratedFDeriv_fderiv
  have e3 : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ Φ)) q‖ = ‖iteratedFDeriv ℝ 3 Φ q‖ := by
    rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ) (x := q) (f := fderiv ℝ (fderiv ℝ (fderiv ℝ Φ)))]
    exact norm_iteratedFDeriv_fderiv.trans
      (norm_iteratedFDeriv_fderiv.trans norm_iteratedFDeriv_fderiv)
  have eG1 : ‖fderiv ℝ G q‖ = ‖iteratedFDeriv ℝ 1 G q‖ := by
    rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ) (x := q) (f := fderiv ℝ G)]
    exact norm_iteratedFDeriv_fderiv
  have eG2 : ‖fderiv ℝ (fderiv ℝ G) q‖ = ‖iteratedFDeriv ℝ 2 G q‖ := by
    rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ) (x := q) (f := fderiv ℝ (fderiv ℝ G))]
    exact norm_iteratedFDeriv_fderiv.trans norm_iteratedFDeriv_fderiv
  have hΦ0 := norm_nonneg (Φ q)
  have hΦ1 := norm_nonneg (iteratedFDeriv ℝ 1 Φ q)
  have hΦ2 := norm_nonneg (iteratedFDeriv ℝ 2 Φ q)
  have hΦ3 := norm_nonneg (iteratedFDeriv ℝ 3 Φ q)
  have hG1 := norm_nonneg (iteratedFDeriv ℝ 1 G q)
  have hG2 := norm_nonneg (iteratedFDeriv ℝ 2 G q)
  have hG3 := norm_nonneg (iteratedFDeriv ℝ 3 G q)
  have nΦ1 : ‖fderiv ℝ Φ q‖ ≤ S := by rw [e1]; linarith
  have nΦ2 : ‖fderiv ℝ (fderiv ℝ Φ) q‖ ≤ S := by rw [e2]; linarith
  have nΦ3 : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ Φ)) q‖ ≤ S := by rw [e3]; linarith
  have nG1 : ‖fderiv ℝ G q‖ ≤ S := by rw [eG1]; linarith
  have nG2 : ‖fderiv ℝ (fderiv ℝ G) q‖ ≤ S := by rw [eG2]; linarith
  have hS0 : 0 ≤ S := by linarith
  -- the constants
  set T := S + S + (lam⁻¹ + lam⁻¹ ^ 2 * (‖Op‖ * S)) + (c₀⁻¹ + c₀⁻¹ ^ 2 * S) with hT
  have hT1 : 0 ≤ lam⁻¹ + lam⁻¹ ^ 2 * (‖Op‖ * S) := by positivity
  have hT2 : 0 ≤ c₀⁻¹ + c₀⁻¹ ^ 2 * S := by positivity
  have hT0 : 0 ≤ T := by positivity
  set K := lrlcfPt d * T with hK
  have hPK : ∀ p t : ℝ, 0 ≤ p → p ≤ lrlcfPt d → 0 ≤ t → t ≤ T → p * t ≤ K :=
    fun p t _ hp ht0 ht => mul_le_mul hp ht ht0 (by linarith)
  -- the primitives
  have pinv : ∀ i j, LrlcC1At (fun y => (Matrix.of (G y))⁻¹ i j) q K := by
    intro i j
    have e : (fun y => (Matrix.of (G y))⁻¹ i j) =
        fun y => lrlcfEntry i j (Ring.inverse (Op (G y))) :=
      funext fun y => lrlcfEntry_inv (G y) i j
    rw [e]
    obtain ⟨hd, hb⟩ := lrlcf_ringInverse_C1 (A := fun y => Op (G y))
      (Op.hasFDerivAt.comp q hGd.hasFDerivAt) hlam hcoer
    refine (lrlcC1At_clm (lrlcfEntry i j) hd).mono (hPK _ _ (norm_nonneg _) (hPL i j)
      (by positivity) ?_)
    have hOpn : ‖Op.comp (fderiv ℝ G q)‖ ≤ ‖Op‖ * S :=
      (Op.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left nG1 (norm_nonneg _))
    have : lam⁻¹ ^ 2 * ‖Op.comp (fderiv ℝ G q)‖ ≤ lam⁻¹ ^ 2 * (‖Op‖ * S) :=
      mul_le_mul_of_nonneg_left hOpn (by positivity)
    linarith
  have pdG : ∀ m i j, LrlcC1At (fun y => fderiv ℝ G y (lrlcfVec d m) i j) q K := by
    intro m i j
    exact (lrlcC1At_clm (lrlcfPG d m i j) hdG).mono (hPK _ _ (norm_nonneg _) (hPG m i j)
      (by positivity) (by linarith))
  have pΦ : LrlcC1At (fun y => (Φ y)⁻¹) q K := by
    refine (lrlcC1At_inv hΦd hc₀ hlow nΦ1).mono ?_
    have : T ≤ K := le_mul_of_one_le_left hT0 hPt1
    linarith
  have pl : ∀ i, LrlcC1At (fun y => fderiv ℝ Φ y (lrlcfVec d i)) q K := by
    intro i
    exact (lrlcC1At_clm (lrlcfPl d i) hdΦ).mono (hPK _ _ (norm_nonneg _) (hPl i)
      (by positivity) (by linarith))
  have pH : ∀ i j, LrlcC1At (fun y => iteratedFDeriv ℝ 2 Φ y ![lrlcfVec d i, lrlcfVec d j])
      q K := by
    intro i j
    have e : (fun y => iteratedFDeriv ℝ 2 Φ y ![lrlcfVec d i, lrlcfVec d j]) =
        fun y => lrlcfPH d i j (fderiv ℝ (fderiv ℝ Φ) y) := by
      funext y
      rw [iteratedFDeriv_two_apply]
      rfl
    rw [e]
    exact (lrlcC1At_clm (lrlcfPH d i j) hddΦ).mono (hPK _ _ (norm_nonneg _) (hPH i j)
      (by positivity) (by linarith))
  exact lrlcf_trace_C1 G (fun y m i j => fderiv ℝ G y (lrlcfVec d m) i j) Φ
    (fun y i => fderiv ℝ Φ y (lrlcfVec d i))
    (fun y i j => iteratedFDeriv ℝ 2 Φ y ![lrlcfVec d i, lrlcfVec d j]) q K pinv pdG pΦ pl pH

end Chart

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## (Δ-alg) -/

/-- **(Δ-alg) holds: the chart formula of `Δf` has eventually uniform `C¹` bounds on
`B̄(w, ε)`** (`LimitRowLaplacianFormulaC1Statement`). -/
theorem limitRowLaplacianFormulaC1 : LimitRowLaplacianFormulaC1Statement.{u} E := by
  intro _ Y Z hlim φ R C hZ M a hlt hS hI hIn hcompat D c c' hc' w ε hε hball h3
  classical
  obtain ⟨BG, hBG⟩ := limitRowScalarChartGramC3Bound (E := E) Z hlim φ R C hZ M a hlt hS hI hIn
    hcompat D c c' hc' w ε hε hball
  obtain ⟨BΦ, hBΦ⟩ := h3
  obtain ⟨lam, hlam, k₀, hlower⟩ := D.chartLower c hc' w hε hball
  set Star := limitRowStar Z φ R C M a hI hIn hcompat with hStar
  have hw : w ∈ lrstChartRegion₀ c c' Star := hball (Metric.mem_ball_self (by linarith))
  have hwt : w.1 ∈ c.times := interior_subset hw.1
  set d₀ := c.toSpaceTime (c'.symm w.2, ⟨w.1, hwt⟩) with hd₀
  have hKs : Metric.closedBall w ε ⊆ lrstChartRegion₀ c c' Star :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  set Kc := lrstRead (fun x : R.flow.SpaceTime => x) d₀ c c' '' Metric.closedBall w ε
    with hKcdef
  have hKc : IsCompact Kc := (isCompact_closedBall w ε).image_of_continuousOn
    ((continuousOn_lrstRead_id c c' d₀).mono fun q hq =>
      ⟨interior_subset (hKs hq).1, (hKs hq).2.1⟩)
  have hKcs : Kc ⊆ Star := by
    rintro _ ⟨q, hq, rfl⟩
    exact ((mem_lrstChartRegion₀_iff c c' d₀ _ q).1 (hKs hq)).2.2
  obtain ⟨η, hη, c₀, hc₀, hden⟩ := D.density_lower Kc hKc hKcs
  set S := |BΦ| + |BG| with hSdef
  set lam' := lam / (‖lrgsfCoord c.dim‖ + 1) ^ 2 with hlam'
  have hlam'0 : 0 < lam' := by positivity
  refine ⟨lrlcfBound (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim))))
    (lrlcfPt c.dim * (S + S + (lam'⁻¹ + lam'⁻¹ ^ 2 *
    (‖lrgsfOp (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim))))‖ * S)) +
    (c₀⁻¹ + c₀⁻¹ ^ 2 * S))), ?_⟩
  filter_upwards [hBG, hBΦ, hden, eventually_ge_atTop k₀] with k hGk hΦk hdk hk q hq
  have hq1 : q.1 ∈ c.times := interior_subset (hKs hq).1
  obtain ⟨hGc, hGb⟩ := hGk q hq
  obtain ⟨hΦc, hΦb⟩ := hΦk q hq
  -- coercivity of `G q`
  have hGq : lrsChartGram (Z (φ k)).S.base.metric (Z (φ k)).T
      (lrstRead (D.map k) (Z (φ k)).p c c') q =
      coefficientGramCLM (EuclideanSpace ℝ (Fin c.dim))
      (pullbackMetricCoefficients ((Z (φ k)).S.base.metric ((Z (φ k)).T + q.1))
        (lrstSliceRead (D.map k) c c' q.1 hq1) q.2) := by
    change coefficientGram (pullbackMetricCoefficients
      ((Z (φ k)).S.base.metric ((Z (φ k)).T + q.1))
      (fun z => lrstRead (D.map k) (Z (φ k)).p c c' (q.1, z))) q.2 = _
    rw [lrstRead_slice_eq _ _ c c' hq1]
    rfl
  have hcoer : ∀ u, lam' * ‖u‖ ^ 2 ≤ ⟪u, lrgsfOp _ (lrsChartGram (Z (φ k)).S.base.metric
      (Z (φ k)).T (lrstRead (D.map k) (Z (φ k)).p c c') q) u⟫ := by
    intro u
    rw [hGq]
    exact lrgsf_coercive _ hlam (fun v => hlower k hk q
      (Metric.closedBall_subset_closedBall (by linarith) hq) hq1 v) u
  -- the kernel floor
  have hlow : c₀ ≤ lrphKernelRead (Z (φ k)) (D.map k) c c' q := by
    have hx : lrstRead (fun x : R.flow.SpaceTime => x) d₀ c c' q =
        c.toSpaceTime (c'.symm q.2, ⟨q.1, hq1⟩) := lrstRead_id_of_mem c c' d₀ hq1
    have h0 := hdk 0 ⟨by linarith, by linarith⟩ _ ⟨q, hq, rfl⟩
    rw [hx, add_zero] at h0
    unfold lrphKernelRead
    simp only [hq1, ↓reduceDIte]
    exact h0
  have hΦS : ‖lrphKernelRead (Z (φ k)) (D.map k) c c' q‖ +
      ‖iteratedFDeriv ℝ 1 (lrphKernelRead (Z (φ k)) (D.map k) c c') q‖ +
      ‖iteratedFDeriv ℝ 2 (lrphKernelRead (Z (φ k)) (D.map k) c c') q‖ +
      ‖iteratedFDeriv ℝ 3 (lrphKernelRead (Z (φ k)) (D.map k) c c') q‖ ≤ S :=
    hΦb.trans (by linarith [le_abs_self BΦ, abs_nonneg BG])
  have hGS : ‖iteratedFDeriv ℝ 1 (lrsChartGram (Z (φ k)).S.base.metric (Z (φ k)).T
        (lrstRead (D.map k) (Z (φ k)).p c c')) q‖ +
      ‖iteratedFDeriv ℝ 2 (lrsChartGram (Z (φ k)).S.base.metric (Z (φ k)).T
        (lrstRead (D.map k) (Z (φ k)).p c c')) q‖ +
      ‖iteratedFDeriv ℝ 3 (lrsChartGram (Z (φ k)).S.base.metric (Z (φ k)).T
        (lrstRead (D.map k) (Z (φ k)).p c c')) q‖ ≤ S :=
    hGb.trans (by linarith [le_abs_self BG, abs_nonneg BΦ])
  exact (lrlcf_pointwise hGc hΦc hlam'0 hc₀ hcoer hlow hΦS hGS).2

/-- **(KJ-Δ′) over (Δ-id-pt) alone.** -/
theorem limitRowLaplacianChartAlgebra_of_readEq
    (hpt : LimitRowLaplacianReadEqFormulaStatement.{u} E) :
    LimitRowLaplacianChartAlgebraStatement.{u} E :=
  limitRowLaplacianChartAlgebra_of_children hpt limitRowLaplacianFormulaC1

/-- **hDevWA (J) over (Δ-id-pt) alone**: (KJ-g′) is the proved `limitRowGradSqChartAlgebra` and
(Δ-alg) is `limitRowLaplacianFormulaC1`. -/
theorem weakBckwdsDevRowLocalJetBoundC3'_of_readEq
    (hpt : LimitRowLaplacianReadEqFormulaStatement.{u} E) :
    WeakBckwdsDevRowLocalJetBoundC3Statement'.{u} E :=
  weakBckwdsDevRowLocalJetBoundC3'_of_laplacianChildren hpt limitRowLaplacianFormulaC1

end RicciFlow.Bamler.Structure

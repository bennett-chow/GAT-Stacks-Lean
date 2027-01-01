/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenPassing
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenStartupKernel
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenStartupDet
import RicciFlow.Bamler.Structure.StrongSplittingProperties
import RicciFlow.Bamler.Structure.ExponentialPotential

/-! # The startup of the `k`-coordinate stopping test

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Cl_splitting_macr_scale` and
`Lem_R_omega_n2_omega` (line 6560), at the macroscopic radii of the stopping test
(line 6766). This file proves `SplitPassingStartupStatementGen E n`
(`splitPassingStartupGen`).

At a retained point `(q, t)`, `t ∈ [-2, -1]`, with potential `≤ G`, and a radius
`r ∈ [rmin, 1/10]`, every time `v` of the window `[t - r², t - σ r²]` has age
`t - v ≥ σ rmin²`, so the conjugate measure `ν_{q,t;v}` is dominated by
`C e^{f/16} ν_{0;v}` (`conjugate_measure_le_weighted_macro_at_retained_pole_gen`). At the
base pole the strong splitting map has weighted Gram errors and weighted Hessian sums of
size `ε'` (`IsStrongSplittingMap.quantitative_properties`, Bamler HK
`Prop_properties_splitting_map`). The prefix Jacobians satisfy
`|ω_l - 1| ≤ |det G_l - 1| ≤ 2 c_k Ξ`, with `Ξ = Σ_{i,j} (|G_ij - δ_ij| + |G_ij - δ_ij|^{k+1})`
(`abs_det_sub_one_le_entries`). Hence at the retained pole:

* every prefix mean `∫ |ω_l| dν_{q;v}` is within `4 c_k C k² ε'` of `1`, so the prefix
  denominators are `≥ r²/4` and the endpoint drops are `≤ 8 c_k C k² ε'`;
* the Hessian term is `≤ 4 C (k + 1) ε'`;
* the scalar term is `≤ C (n δ / (2θ) + θ B / 2)` by `|R| |ω_k| w ≤ R²/(2θ) + θ |ω_k|² w² / 2`,
  the small scalar square `∫∫ R² ≤ n δ` and `|ω_k|² ≤ 1 + |det G_k - 1|`.

Choosing `ε'`, then `θ`, then `δ` small makes the cost `≤ 3σ/16 < σ/4`, which is at most
`σ r⁻²` times the smallest prefix denominator.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Entropy RicciFlow.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## Pointwise bounds -/

/-- The Gram error `⟨∇y_i, ∇y_j⟩ - δ_ij` at time `v`. -/
def splitStartupGramError {k : ℕ} (X : ClosedUnitRicciSource.{u} E)
    (y : Fin k → ℝ → X.data.M → ℝ) (i j : Fin k) (v : ℝ) (x : X.data.M) : ℝ :=
  (X.data.S.base.metric v).inner x
    (gradientFun (X.data.S.base.metric v) (y i v) x)
    (gradientFun (X.data.S.base.metric v) (y j v) x) - (if i = j then 1 else 0)

/-- The total Gram error `Ξ = Σ_{i,j} (|G_ij - δ_ij| + |G_ij - δ_ij|^{k+1})`. -/
def splitStartupError {k : ℕ} (X : ClosedUnitRicciSource.{u} E)
    (y : Fin k → ℝ → X.data.M → ℝ) (v : ℝ) (x : X.data.M) : ℝ :=
  ∑ i : Fin k, ∑ j : Fin k, (|splitStartupGramError X y i j v x| +
    |splitStartupGramError X y i j v x| ^ (k + 1))

theorem splitStartupError_nonneg {k : ℕ} (X : ClosedUnitRicciSource.{u} E)
    (y : Fin k → ℝ → X.data.M → ℝ) (v : ℝ) (x : X.data.M) :
    0 ≤ splitStartupError X y v x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    add_nonneg (abs_nonneg _) (pow_nonneg (abs_nonneg _) _)

/-- A sum over `Fin l` of a nonnegative function pulled back by `Fin.castLE` is at most the
sum over `Fin k`. -/
theorem sum_castLE_le {l k : ℕ} (hl : l ≤ k) (h : Fin k → ℝ) (h0 : ∀ i, 0 ≤ h i) :
    ∑ i : Fin l, h (Fin.castLE hl i) ≤ ∑ i : Fin k, h i := by
  have hmap : ∑ i : Fin l, h (Fin.castLE hl i) =
      ∑ i ∈ (Finset.univ : Finset (Fin l)).map (Fin.castLEEmb hl), h i := by
    rw [Finset.sum_map]
    rfl
  rw [hmap]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => h0 i)

/-- The prefix Gram determinant is within `2 c_k Ξ` of `1`. -/
theorem abs_splitPrefixGramDet_sub_one_le {k : ℕ} (X : ClosedUnitRicciSource.{u} E)
    (y : Fin k → ℝ → X.data.M → ℝ) (l : Fin (k + 1)) (v : ℝ) (x : X.data.M) :
    |(Matrix.of (fun i j : Fin l.val =>
      (X.data.S.base.metric v).inner x
        (gradientFun (X.data.S.base.metric v) (splitPrefixCoordinatesGen y l i v) x)
        (gradientFun (X.data.S.base.metric v) (splitPrefixCoordinatesGen y l j v) x))).det - 1|
      ≤ 2 * detPerturbationConstant k * splitStartupError X y v x := by
  have hl : l.val ≤ k := Nat.le_of_lt_succ l.isLt
  set M := Matrix.of (fun i j : Fin l.val =>
      (X.data.S.base.metric v).inner x
        (gradientFun (X.data.S.base.metric v) (splitPrefixCoordinatesGen y l i v) x)
        (gradientFun (X.data.S.base.metric v) (splitPrefixCoordinatesGen y l j v) x)) with hM
  have hentry (i j : Fin l.val) : M i j - (1 : Matrix (Fin l.val) (Fin l.val) ℝ) i j =
      splitStartupGramError X y (Fin.castLE hl i) (Fin.castLE hl j) v x := by
    rw [hM, Matrix.of_apply, Matrix.one_apply, splitStartupGramError]
    simp only [splitPrefixCoordinatesGen, Fin.castLE_inj]
  have h1 := abs_det_sub_one_le_entries M
  simp only [hentry] at h1
  let φ := fun i j : Fin k => |splitStartupGramError X y i j v x| +
    |splitStartupGramError X y i j v x| ^ (k + 1)
  have hterm (i j : Fin k) : |splitStartupGramError X y i j v x| +
      |splitStartupGramError X y i j v x| ^ (l.val + 1) ≤ 2 * φ i j := by
    have := pow_le_self_add_pow (abs_nonneg (splitStartupGramError X y i j v x))
      (Nat.le_add_left 1 l.val) (by omega : l.val + 1 ≤ k + 1)
    dsimp only [φ]
    linarith only [this, abs_nonneg (splitStartupGramError X y i j v x),
      pow_nonneg (abs_nonneg (splitStartupGramError X y i j v x)) (k + 1)]
  have hφ0 (i j : Fin k) : 0 ≤ φ i j := add_nonneg (abs_nonneg _) (pow_nonneg (abs_nonneg _) _)
  have hsum : ∑ i : Fin l.val, ∑ j : Fin l.val,
      (|splitStartupGramError X y (Fin.castLE hl i) (Fin.castLE hl j) v x| +
        |splitStartupGramError X y (Fin.castLE hl i) (Fin.castLE hl j) v x| ^ (l.val + 1)) ≤
      2 * splitStartupError X y v x := by
    calc
      _ ≤ ∑ i : Fin l.val, ∑ j : Fin l.val, 2 * φ (Fin.castLE hl i) (Fin.castLE hl j) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm _ _
      _ ≤ ∑ i : Fin l.val, ∑ j : Fin k, 2 * φ (Fin.castLE hl i) j :=
        Finset.sum_le_sum fun i _ =>
          sum_castLE_le hl (fun j => 2 * φ (Fin.castLE hl i) j)
            (fun j => mul_nonneg (by norm_num) (hφ0 _ _))
      _ ≤ ∑ i : Fin k, ∑ j : Fin k, 2 * φ i j :=
        sum_castLE_le hl (fun i => ∑ j : Fin k, 2 * φ i j)
          (fun i => Finset.sum_nonneg fun j _ => mul_nonneg (by norm_num) (hφ0 _ _))
      _ = 2 * splitStartupError X y v x := by
        rw [splitStartupError, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  have hc := detPerturbationConstant_mono hl
  have hc0 := detPerturbationConstant_nonneg l.val
  have hE0 := splitStartupError_nonneg X y v x
  have hS0 : 0 ≤ ∑ i : Fin l.val, ∑ j : Fin l.val,
      (|splitStartupGramError X y (Fin.castLE hl i) (Fin.castLE hl j) v x| +
        |splitStartupGramError X y (Fin.castLE hl i) (Fin.castLE hl j) v x| ^ (l.val + 1)) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      add_nonneg (abs_nonneg _) (pow_nonneg (abs_nonneg _) _)
  calc
    _ ≤ _ := h1
    _ ≤ detPerturbationConstant l.val * (2 * splitStartupError X y v x) :=
      mul_le_mul_of_nonneg_left hsum hc0
    _ ≤ detPerturbationConstant k * (2 * splitStartupError X y v x) :=
      mul_le_mul_of_nonneg_right hc (by linarith only [hE0])
    _ = _ := by ring

/-- `|ω_l - 1| ≤ 2 c_k Ξ`. -/
theorem abs_splitPrefixJacobianGen_sub_one_le {k : ℕ} (X : ClosedUnitRicciSource.{u} E)
    (y : Fin k → ℝ → X.data.M → ℝ) (l : Fin (k + 1)) (v : ℝ) (x : X.data.M) :
    |splitPrefixJacobianGen X y l v x - 1| ≤
      2 * detPerturbationConstant k * splitStartupError X y v x :=
  (abs_sqrt_sub_one_le_real _).trans (abs_splitPrefixGramDet_sub_one_le X y l v x)

/-- `|ω_l|² ≤ 1 + 2 c_k Ξ`. -/
theorem splitPrefixJacobianGen_sq_le {k : ℕ} (X : ClosedUnitRicciSource.{u} E)
    (y : Fin k → ℝ → X.data.M → ℝ) (l : Fin (k + 1)) (v : ℝ) (x : X.data.M) :
    splitPrefixJacobianGen X y l v x ^ 2 ≤
      1 + 2 * detPerturbationConstant k * splitStartupError X y v x := by
  have h := sqrt_sq_le_one_add_abs_sub_one (Matrix.of (fun i j : Fin l.val =>
      (X.data.S.base.metric v).inner x
        (gradientFun (X.data.S.base.metric v) (splitPrefixCoordinatesGen y l i v) x)
        (gradientFun (X.data.S.base.metric v) (splitPrefixCoordinatesGen y l j v) x))).det
  have h2 := abs_splitPrefixGramDet_sub_one_le X y l v x
  exact h.trans (by linarith only [h2])

theorem splitPrefixJacobianGen_nonneg {k : ℕ} (X : ClosedUnitRicciSource.{u} E)
    (y : Fin k → ℝ → X.data.M → ℝ) (l : Fin (k + 1)) (v : ℝ) (x : X.data.M) :
    0 ≤ splitPrefixJacobianGen X y l v x := Real.sqrt_nonneg _

theorem splitHessianWeightGen_nonneg {k : ℕ} (X : ClosedUnitRicciSource.{u} E)
    (y : Fin k → ℝ → X.data.M → ℝ) (v : ℝ) (x : X.data.M) :
    0 ≤ splitHessianWeightGen X y v x := by
  unfold splitHessianWeightGen
  apply Finset.sum_nonneg
  intro l _
  split_ifs
  · apply mul_nonneg
    · exact Finset.sum_nonneg fun i _ => by
        split_ifs
        · exact normSq0S_nonneg _ _ _ _
        · exact le_rfl
    · exact Finset.sum_nonneg fun i _ => by
        split_ifs
        · exact pow_nonneg (Real.sqrt_nonneg _) _
        · exact le_rfl
  · exact le_rfl

/-- The Hessian weight is at most the sum over `l` of the full Hessian sum times the full
gradient power sum. -/
theorem splitHessianWeightGen_le {k : ℕ} (X : ClosedUnitRicciSource.{u} E)
    (y : Fin k → ℝ → X.data.M → ℝ) (v : ℝ) (x : X.data.M) :
    splitHessianWeightGen X y v x ≤ ∑ l : Fin (k + 1),
      (∑ i : Fin k, normSq0S (X.data.S.base.metric v) x 2
        (hessTensorAt (X.data.S.base.metric v) (y i v) x)) *
      (∑ j : Fin k, Real.sqrt (normGradSqFun (X.data.S.base.metric v) (y j v) x) ^
        (((l.val - 2 : ℕ)) : ℝ)) := by
  unfold splitHessianWeightGen
  apply Finset.sum_le_sum
  intro l _
  have hH0 : 0 ≤ ∑ i : Fin k, normSq0S (X.data.S.base.metric v) x 2
      (hessTensorAt (X.data.S.base.metric v) (y i v) x) :=
    Finset.sum_nonneg fun _ _ => normSq0S_nonneg _ _ _ _
  have hG0 : 0 ≤ ∑ j : Fin k, Real.sqrt (normGradSqFun (X.data.S.base.metric v) (y j v) x) ^
      (((l.val - 2 : ℕ)) : ℝ) :=
    Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (Real.sqrt_nonneg _) _
  split_ifs with h2
  · apply mul_le_mul _ _ _ hH0
    · apply Finset.sum_le_sum
      intro i _
      split_ifs
      · exact le_rfl
      · exact normSq0S_nonneg _ _ _ _
    · apply Finset.sum_le_sum
      intro i _
      rw [Real.rpow_natCast]
      split_ifs
      · exact le_rfl
      · exact pow_nonneg (Real.sqrt_nonneg _) _
    · exact Finset.sum_nonneg fun i _ => by
        split_ifs
        · exact pow_nonneg (Real.sqrt_nonneg _) _
        · exact le_rfl
  · exact mul_nonneg hH0 hG0


/-! ## Integral helpers -/

/-- Monotonicity of time integrals of moving conjugate integrals of continuous integrands. -/
theorem ClosedUnitRicciSource.startup_moving_integral_mono (X : ClosedUnitRicciSource.{u} E)
    (htime : X.time = 0) (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular)
    {T : ℝ} (z : X.data.M) (haT : X.kernelStart < T) (hT0 : T ≤ 0) {u₁ u₂ : ℝ}
    (hu : u₁ ≤ u₂) (hsub : Icc u₁ u₂ ⊆ Icc X.kernelStart T) (f₁ f₂ : ℝ → X.data.M → ℝ)
    (h₁ : ContinuousOn (Function.uncurry f₁) (Icc u₁ u₂ ×ˢ univ))
    (h₂ : ContinuousOn (Function.uncurry f₂) (Icc u₁ u₂ ×ˢ univ))
    (hle : ∀ v ∈ Icc u₁ u₂, ∀ x, f₁ v x ≤ f₂ v x) :
    (∫ v in u₁..u₂, ∫ x, f₁ v x
      ∂conjugateKernelMeasure X.data.S.base.metric X.kernel T z v) ≤
      ∫ v in u₁..u₂, ∫ x, f₂ v x ∂conjugateKernelMeasure X.data.S.base.metric X.kernel T z v := by
  have hK : IsEvolvingHeatKernel X.data.S.base.metric X.kernelStart 0 X.kernel := by
    simpa only [htime] using X.isKernel
  have hJ' : Icc X.kernelStart 0 ⊆ X.domain.regular := by simpa only [htime] using hJ
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ'
  have hc₁ := hK.continuousOn_conjugate_moving_integral hg haT hT0 z hsub f₁ h₁
  have hc₂ := hK.continuousOn_conjugate_moving_integral hg haT hT0 z hsub f₂ h₂
  apply intervalIntegral.integral_mono_on hu (hc₁.intervalIntegrable_of_Icc hu)
    (hc₂.intervalIntegrable_of_Icc hu)
  intro v hv
  let : IsProbabilityMeasure (conjugateKernelMeasure X.data.S.base.metric X.kernel T z v) :=
    hK.isProbabilityMeasure_conjugate (hsub hv).1 (hsub hv).2 hT0 z
  have hi₁ := (continuousOn_univ.mp (h₁.uncurry_left v hv)).integrable_of_hasCompactSupport
    (μ := conjugateKernelMeasure X.data.S.base.metric X.kernel T z v)
    (HasCompactSupport.of_compactSpace _)
  have hi₂ := (continuousOn_univ.mp (h₂.uncurry_left v hv)).integrable_of_hasCompactSupport
    (μ := conjugateKernelMeasure X.data.S.base.metric X.kernel T z v)
    (HasCompactSupport.of_compactSpace _)
  exact integral_mono hi₁ hi₂ (hle v hv)

/-- A pointwise-in-time upper bound integrates. -/
theorem ClosedUnitRicciSource.startup_moving_integral_le_const (X : ClosedUnitRicciSource.{u} E)
    (htime : X.time = 0) (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular)
    {T : ℝ} (z : X.data.M) (haT : X.kernelStart < T) (hT0 : T ≤ 0) {u₁ u₂ : ℝ}
    (hu : u₁ ≤ u₂) (hsub : Icc u₁ u₂ ⊆ Icc X.kernelStart T) (f : ℝ → X.data.M → ℝ)
    (hf : ContinuousOn (Function.uncurry f) (Icc u₁ u₂ ×ˢ univ)) (B : ℝ)
    (hle : ∀ v ∈ Icc u₁ u₂,
      (∫ x, f v x ∂conjugateKernelMeasure X.data.S.base.metric X.kernel T z v) ≤ B) :
    (∫ v in u₁..u₂, ∫ x, f v x
      ∂conjugateKernelMeasure X.data.S.base.metric X.kernel T z v) ≤ (u₂ - u₁) * B := by
  have hK : IsEvolvingHeatKernel X.data.S.base.metric X.kernelStart 0 X.kernel := by
    simpa only [htime] using X.isKernel
  have hJ' : Icc X.kernelStart 0 ⊆ X.domain.regular := by simpa only [htime] using hJ
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ'
  have hc := hK.continuousOn_conjugate_moving_integral hg haT hT0 z hsub f hf
  have hh := intervalIntegral.integral_mono_on hu (hc.intervalIntegrable_of_Icc hu)
    (intervalIntegrable_const (μ := MeasureTheory.volume)) hle
  rwa [intervalIntegral.integral_const, smul_eq_mul] at hh

/-- A pointwise-in-time lower bound integrates. -/
theorem ClosedUnitRicciSource.startup_const_le_moving_integral (X : ClosedUnitRicciSource.{u} E)
    (htime : X.time = 0) (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular)
    {T : ℝ} (z : X.data.M) (haT : X.kernelStart < T) (hT0 : T ≤ 0) {u₁ u₂ : ℝ}
    (hu : u₁ ≤ u₂) (hsub : Icc u₁ u₂ ⊆ Icc X.kernelStart T) (f : ℝ → X.data.M → ℝ)
    (hf : ContinuousOn (Function.uncurry f) (Icc u₁ u₂ ×ˢ univ)) (B : ℝ)
    (hle : ∀ v ∈ Icc u₁ u₂,
      B ≤ ∫ x, f v x ∂conjugateKernelMeasure X.data.S.base.metric X.kernel T z v) :
    (u₂ - u₁) * B ≤ ∫ v in u₁..u₂, ∫ x, f v x
      ∂conjugateKernelMeasure X.data.S.base.metric X.kernel T z v := by
  have hK : IsEvolvingHeatKernel X.data.S.base.metric X.kernelStart 0 X.kernel := by
    simpa only [htime] using X.isKernel
  have hJ' : Icc X.kernelStart 0 ⊆ X.domain.regular := by simpa only [htime] using hJ
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ'
  have hc := hK.continuousOn_conjugate_moving_integral hg haT hT0 z hsub f hf
  have hh := intervalIntegral.integral_mono_on hu
    (intervalIntegrable_const (μ := MeasureTheory.volume)) (hc.intervalIntegrable_of_Icc hu) hle
  rwa [intervalIntegral.integral_const, smul_eq_mul] at hh

/-- **Single-time transfer** from a retained pole to the weighted base measure. -/
theorem ClosedUnitRicciSource.startup_integral_le_weighted
    (hn : 0 < Module.finrank ℝ E) (A F : ℝ) {α d : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hd : 0 < d)
    (X : ClosedUnitRicciSource.{u} E) (htime : X.time = 0)
    {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 512))
    (ha : X.kernelStart ≤ splittingStart X.time δ 1)
    (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular)
    (hN : -A ≤ X.entropy) (hstatic : X.almostStatic δ)
    {t v : ℝ} (ht : t ∈ Icc (-2 : ℝ) (-1))
    (hgap : t - v ∈ Icc d (1 / 10 : ℝ)) (q : X.data.M)
    (hq : Real.exp (-F / 4) / 2 ≤
      Real.exp (-kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint q / 4))
    (h : X.data.M → ℝ) (hc : Continuous h) (h0 : ∀ x, 0 ≤ h x) :
    (∫ x, h x ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t q v) ≤
      retainedKernelComparisonConstantGen (Module.finrank ℝ E) A F α d *
        ∫ x, h x * Real.exp (α * kernelPotential X.data.S.base.metric X.kernel v 0
          X.data.basepoint x)
          ∂conjugateKernelMeasure X.data.S.base.metric X.kernel 0 X.data.basepoint v := by
  let g := X.data.S.base.metric
  let K := X.kernel
  let p := X.data.basepoint
  let a := X.kernelStart
  let C := retainedKernelComparisonConstantGen (Module.finrank ℝ E) A F α d
  have hC : 0 < C := retainedKernelComparisonConstantGen_pos _ _ _ _ _
  have hK : IsEvolvingHeatKernel g a 0 K := by simpa only [g, K, a, htime] using X.isKernel
  have hinv : 3 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    linarith only [hδ.2]
  have haδ : a ≤ -δ⁻¹ := by
    simpa only [a, splittingStart, htime, one_pow, mul_one, zero_sub] using ha
  have hav : a ≤ v := by linarith only [haδ, hinv, ht.1, hgap.2]
  have hv0 : v < 0 := by linarith only [ht.2, hgap.1, hd]
  let ν0 := conjugateKernelMeasure g K 0 p v
  let : IsProbabilityMeasure ν0 := hK.isProbabilityMeasure_conjugate hav hv0.le le_rfl p
  let w := fun x => Real.exp (α * kernelPotential g K v 0 p x)
  have hf := (kernelPotential_contMDiff hK hav hv0 le_rfl p).continuous
  have hw : Continuous w := Real.continuous_exp.comp (continuous_const.mul hf)
  have hw0 (x : X.data.M) : 0 ≤ w x := Real.exp_nonneg _
  have hiw : Integrable h (ν0.withDensity (fun x => ENNReal.ofReal (w x))) := by
    apply (integrable_withDensity_iff hw.measurable.ennreal_ofReal (by simp)).mpr
    have hi : Integrable (fun x => h x * w x) ν0 :=
      (hc.mul hw).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    simpa only [ENNReal.toReal_ofReal (hw0 _), smul_eq_mul, mul_comm] using hi
  have hdom := X.conjugate_measure_le_weighted_macro_at_retained_pole_gen hn A F
    hα hd htime hδ ha hJ hN hstatic ht hgap q hq
  have hm := integral_mono_measure hdom (Filter.Eventually.of_forall h0)
    (hiw.smul_measure ENNReal.ofReal_ne_top)
  rw [integral_smul_measure, ENNReal.toReal_ofReal hC.le, smul_eq_mul,
    integral_withDensity_eq_integral_toReal_smul hw.measurable.ennreal_ofReal (by simp)] at hm
  simp only [ENNReal.toReal_ofReal (hw0 _), smul_eq_mul] at hm
  have heq : (∫ x, w x * h x ∂ν0) = ∫ x, h x * w x ∂ν0 := by
    apply integral_congr_ae
    filter_upwards with x
    exact mul_comm _ _
  rw [heq] at hm
  exact hm

/-- **Time-integrated transfer.** -/
theorem ClosedUnitRicciSource.startup_interval_integral_le_weighted
    (hn : 0 < Module.finrank ℝ E) (A F : ℝ) {α d : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hd : 0 < d)
    (X : ClosedUnitRicciSource.{u} E) (htime : X.time = 0)
    {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 512))
    (ha : X.kernelStart ≤ splittingStart X.time δ 1)
    (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular)
    (hN : -A ≤ X.entropy) (hstatic : X.almostStatic δ)
    {t : ℝ} (ht : t ∈ Icc (-2 : ℝ) (-1)) (q : X.data.M)
    (hq : Real.exp (-F / 4) / 2 ≤
      Real.exp (-kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint q / 4))
    {u₁ u₂ : ℝ} (hu : u₁ ≤ u₂) (hwin : ∀ v ∈ Icc u₁ u₂, t - v ∈ Icc d (1 / 10 : ℝ))
    (H : ℝ → X.data.M → ℝ) (hH : ContinuousOn (Function.uncurry H) (Icc u₁ u₂ ×ˢ univ))
    (hHw : ContinuousOn (Function.uncurry (fun v x => H v x * Real.exp (α *
      kernelPotential X.data.S.base.metric X.kernel v 0 X.data.basepoint x)))
      (Icc u₁ u₂ ×ˢ univ))
    (H0 : ∀ v x, 0 ≤ H v x) :
    (∫ v in u₁..u₂, ∫ x, H v x ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t q v) ≤
      retainedKernelComparisonConstantGen (Module.finrank ℝ E) A F α d *
        ∫ v in u₁..u₂, ∫ x, H v x * Real.exp (α * kernelPotential X.data.S.base.metric
          X.kernel v 0 X.data.basepoint x)
          ∂conjugateKernelMeasure X.data.S.base.metric X.kernel 0 X.data.basepoint v := by
  have hK : IsEvolvingHeatKernel X.data.S.base.metric X.kernelStart 0 X.kernel := by
    simpa only [htime] using X.isKernel
  have hJ' : Icc X.kernelStart 0 ⊆ X.domain.regular := by simpa only [htime] using hJ
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ'
  have hinv : 3 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    linarith only [hδ.2]
  have haδ : X.kernelStart ≤ -δ⁻¹ := by
    simpa only [splittingStart, htime, one_pow, mul_one, zero_sub] using ha
  have hsubt : Icc u₁ u₂ ⊆ Icc X.kernelStart t := fun v hv => by
    have hh := hwin v hv
    exact ⟨by linarith only [haδ, hinv, ht.1, hh.2], by linarith only [hh.1, hd]⟩
  have hsub0 : Icc u₁ u₂ ⊆ Icc X.kernelStart 0 := fun v hv =>
    ⟨(hsubt hv).1, (hsubt hv).2.trans (by linarith only [ht.2])⟩
  have hat : X.kernelStart < t := by linarith only [haδ, hinv, ht.1]
  have hc₁ := hK.continuousOn_conjugate_moving_integral hg hat (by linarith only [ht.2]) q
    hsubt H hH
  have hc₂ := hK.continuousOn_conjugate_moving_integral hg (hat.trans_le
    (by linarith only [ht.2])) le_rfl X.data.basepoint hsub0 _ hHw
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hu (hc₁.intervalIntegrable_of_Icc hu)
    ((hc₂.intervalIntegrable_of_Icc hu).const_mul _)
  intro v hv
  exact X.startup_integral_le_weighted hn A F hα hd htime hδ ha hJ hN hstatic ht (hwin v hv) q
    hq (H v) (continuousOn_univ.mp (hH.uncurry_left v hv)) (H0 v)

/-- `if c then f else 0` is continuous on a set when `f` is (for constant `c`). -/
theorem continuousOn_ite_zero {α : Type*} [TopologicalSpace α] {s : Set α} (c : Prop)
    [Decidable c] {f : α → ℝ} (hf : c → ContinuousOn f s) :
    ContinuousOn (fun z => if c then f z else 0) s := by
  by_cases hc : c
  · simpa only [hc, ite_true] using hf hc
  · simpa only [hc, ite_false] using continuousOn_const

/-! ## The startup threshold -/

/-- **Startup on one original row.** For a potential cutoff `G`, `σ ≤ 1/2` and
`rmin ≤ 1/10` there is a threshold `δ₀` such that on every normalized original row with
error `δ ≤ δ₀` the `k`-coordinate stopping defect is `≤ 0` at every point of the slices
`[-2, -1]` with potential `≤ G` and every radius of `[rmin, 1/10]`. -/
theorem exists_split_startup_threshold_gen (hn : 0 < Module.finrank ℝ E) (A G : ℝ)
    {σ rmin : ℝ} (hσ : σ ∈ Ioc (0 : ℝ) (1 / 2)) (hrmin : rmin ∈ Ioc (0 : ℝ) (1 / 10))
    (k : ℕ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (X : ClosedUnitRicciSource.{u} E), X.time = 0 →
    ∀ δ ∈ Ioc (0 : ℝ) δ₀,
    X.kernelStart ≤ splittingStart X.time δ 1 →
    Icc X.kernelStart X.time ⊆ X.domain.regular →
    -A ≤ X.entropy → X.almostStatic δ →
    ∀ (y : Fin k → ℝ → X.data.M → ℝ),
    IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y →
    ∀ t ∈ Icc (-2 : ℝ) (-1), ∀ q : X.data.M,
    kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint q ≤ G →
    ∀ r ∈ Icc rmin (1 / 10 : ℝ), splitStoppingDefectGen X y t q σ r ≤ 0 := by
  classical
  set nn : ℕ := Module.finrank ℝ E with hnn
  have hnr : (0 : ℝ) < nn := by exact_mod_cast hn
  have : NeZero (Module.finrank ℝ E) := ⟨Nat.pos_iff_ne_zero.mp hn⟩
  have hσ0 : 0 < σ := hσ.1
  let α : ℝ := 1 / 16
  have hα : α ∈ Ioo (0 : ℝ) 1 := by norm_num [α]
  let gap : ℝ := σ * rmin ^ 2
  have hgap : 0 < gap := mul_pos hσ0 (sq_pos_of_pos hrmin.1)
  let C := retainedKernelComparisonConstantGen nn A G α gap
  have hC : 0 < C := retainedKernelComparisonConstantGen_pos _ _ _ _ _
  let ck := detPerturbationConstant k
  have hck : 0 ≤ ck := detPerturbationConstant_nonneg k
  let Kd : ℝ := 4 * ck * C * (k : ℝ) ^ 2
  let Kc : ℝ := 4 * C * ((k : ℝ) + 1) + 8 * ((k : ℝ) + 1) * ck * C * (k : ℝ) ^ 2
  have hlim (K' : ℝ) : Tendsto (fun e : ℝ => K' * e) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun e : ℝ => K' * e := continuous_const.mul continuous_id
    have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa only [mul_zero] using h
  have hev : ∀ᶠ e in 𝓝[>] (0 : ℝ), (e < 1 / 4 ∧ ((k : ℝ) + 1) ≤ e⁻¹) ∧
      (Kd * e < 1 / 2 ∧ Kc * e < σ / 16) :=
    ((((hlim 1).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).mono
      fun e he => by simpa only [one_mul] using he).and
      (tendsto_inv_nhdsGT_zero.eventually (eventually_ge_atTop _))).and
      (((hlim Kd).eventually (gt_mem_nhds (by norm_num))).and
      ((hlim Kc).eventually (gt_mem_nhds (by linarith only [hσ0]))))
  obtain ⟨ε', ⟨⟨hε4, hεk⟩, hεd, hεc⟩, hε0⟩ := (hev.and self_mem_nhdsWithin).exists
  have hε0' : 0 < ε' := hε0
  have hε' : ε' ∈ Ioo (0 : ℝ) 1 := ⟨hε0', by linarith only [hε4]⟩
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hεinv1 : (1 : ℝ) ≤ ε'⁻¹ := by linarith only [hεk, hk0]
  let B₀ : ℝ := Real.exp (((nn : ℝ) + 3) / 8) + 4 * ck * (k : ℝ) ^ 2 * ε'
  have hB₀ : 0 < B₀ := by positivity
  let θ : ℝ := σ / (8 * C * (B₀ + 1))
  have hθ : 0 < θ := div_pos hσ0 (by positivity)
  let δ₁ : ℝ := σ * θ / (8 * C * ((nn : ℝ) + 1))
  have hδ₁ : 0 < δ₁ := div_pos (mul_pos hσ0 hθ) (by positivity)
  let tol := strongSplittingPropertiesTolerance nn ε'
  have htol : 0 < tol := strongSplittingPropertiesTolerance_pos nn hε0'
  refine ⟨min (1 / 512) (min (min tol ε') δ₁),
    lt_min (by norm_num) (lt_min (lt_min htol hε0') hδ₁), ?_⟩
  intro X htime δ hδ ha hJ hN hstatic y hy t ht q hqG r hr
  have hδ512 : δ ≤ 1 / 512 := hδ.2.trans (min_le_left _ _)
  have hδtol : δ ≤ tol :=
    hδ.2.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hδε : δ ≤ ε' :=
    hδ.2.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hδδ₁ : δ ≤ δ₁ := hδ.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδI : δ ∈ Ioc (0 : ℝ) (1 / 512) := ⟨hδ.1, hδ512⟩
  have hδ8 : δ ∈ Ioc (0 : ℝ) (1 / 8) := ⟨hδ.1, by linarith only [hδ512]⟩
  let S := X.data.S
  let g := S.base.metric
  let K := X.kernel
  let p := X.data.basepoint
  let a := X.kernelStart
  have hK : IsEvolvingHeatKernel g a 0 K := by simpa only [g, S, K, a, htime] using X.isKernel
  have hJ' : Icc a 0 ⊆ X.domain.regular := by simpa only [a, htime] using hJ
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ'
  have hflow : Ioo a 0 ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hJ'
  have hcarrier : Icc a 0 ⊆ X.domain.carrier := hJ'.trans X.domain.regular_subset
  have hinv : 512 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    linarith only [hδ512]
  have hεinvδ : ε'⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ.1 hδε
  have haδ : a ≤ -δ⁻¹ := by
    simpa only [a, splittingStart, htime, one_pow, mul_one, zero_sub] using ha
  have ha0 : a ≤ splittingStart 0 δ 1 := by simpa only [htime] using ha
  have hq : Real.exp (-G / 4) / 2 ≤ Real.exp (-kernelPotential X.data.S.base.metric
      X.kernel t 0 X.data.basepoint q / 4) := by
    have h1 : Real.exp (-G / 4) ≤ Real.exp (-kernelPotential X.data.S.base.metric
        X.kernel t 0 X.data.basepoint q / 4) :=
      Real.exp_le_exp.mpr (by linarith only [hqG])
    linarith only [h1, Real.exp_pos (-G / 4)]
  have haT0 : a < 0 := by linarith only [haδ, hinv]
  have hat : a < t := by linarith only [haδ, hinv, ht.1]
  -- radii and the window
  have hr0 : 0 < r := hrmin.1.trans_le hr.1
  have hrsq : 0 < r ^ 2 := by positivity
  have hr2 : r ^ 2 ≤ 1 / 100 := by nlinarith only [hr.2, hr0]
  have hrmin2 : rmin ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hrmin.1.le hr.1 2
  have hσr : σ * r ^ 2 ≤ r ^ 2 / 2 := by nlinarith only [hσ.2, hrsq]
  have hσr0 : 0 ≤ σ * r ^ 2 := by positivity
  have hs₀h₀ : t - r ^ 2 ≤ t - r ^ 2 / 2 := by linarith only [hrsq]
  have hh₀d₀ : t - r ^ 2 / 2 ≤ t - σ * r ^ 2 := by linarith only [hσr]
  have hs₀d₀ : t - r ^ 2 ≤ t - σ * r ^ 2 := hs₀h₀.trans hh₀d₀
  have hwin : ∀ v ∈ Icc (t - r ^ 2) (t - σ * r ^ 2), t - v ∈ Icc gap (1 / 10 : ℝ) := by
    intro v hv
    have hm := mul_le_mul_of_nonneg_left hrmin2 hσ0.le
    exact ⟨by linarith only [hv.2, hm], by linarith only [hv.1, hr2]⟩
  have hsubWh : Icc (t - r ^ 2) (t - r ^ 2 / 2) ⊆ Icc (t - r ^ 2) (t - σ * r ^ 2) :=
    Icc_subset_Icc le_rfl hh₀d₀
  -- the time bands
  let Q := Icc (-4 : ℝ) (-1 / 2)
  let Jδ := Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1)
  let Bε := Icc (splittingStart 0 ε' 1) (splittingEnd 0 ε' 1)
  have hWQ : Icc (t - r ^ 2) (t - σ * r ^ 2) ⊆ Q := fun v hv =>
    ⟨by linarith only [hv.1, ht.1, hr2], by linarith only [hv.2, ht.2, hσr0]⟩
  have hεinv4 : 4 ≤ ε'⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hε0']
    linarith only [hε4]
  have hQB : Q ⊆ Bε := fun v hv => by
    simp only [Bε, splittingStart, splittingEnd, one_pow, mul_one, zero_sub]
    exact ⟨by linarith only [hv.1, hεinv4], by linarith only [hv.2, hε4]⟩
  have hBJ : Bε ⊆ Jδ := fun v hv => by
    simp only [Bε, Jδ, splittingStart, splittingEnd, one_pow, mul_one, zero_sub] at hv ⊢
    exact ⟨by linarith only [hv.1, hεinvδ], by linarith only [hv.2, hδε]⟩
  have hJa : Jδ ⊆ Icc a 0 := fun v hv => by
    simp only [Jδ, splittingStart, splittingEnd, one_pow, mul_one, zero_sub] at hv
    exact ⟨haδ.trans hv.1, by linarith only [hv.2, hδ.1]⟩
  have hJo : Jδ ⊆ Ico a 0 := fun v hv => by
    simp only [Jδ, splittingStart, splittingEnd, one_pow, mul_one, zero_sub] at hv
    exact ⟨haδ.trans hv.1, by linarith only [hv.2, hδ.1]⟩
  have hJlt : splittingStart 0 δ 1 < splittingEnd 0 δ 1 :=
    (splitting_time_order (T := (0 : ℝ)) hδ.1 (by linarith only [hδ512])
      (by norm_num : (0 : ℝ) < 1)).1
  have hWJ : Icc (t - r ^ 2) (t - σ * r ^ 2) ⊆ Jδ := hWQ.trans (hQB.trans hBJ)
  -- continuity on `Jδ`
  have hmetricJ := hg.contMDiffOn.mono (prod_mono hJa Subset.rfl)
  have hpair (i j : Fin k) : ContinuousOn (fun z : ℝ × X.data.M => (g z.1).inner z.2
      (gradientFun (g z.1) (y i z.1) z.2) (gradientFun (g z.1) (y j z.1) z.2)) (Jδ ×ˢ univ) :=
    gradient_pairing_continuousOn_family g hmetricJ (y i) (y j) (hy.smooth i) (hy.smooth j)
  have hDc (i j : Fin k) : ContinuousOn (Function.uncurry (splitStartupGramError X y i j))
      (Jδ ×ˢ univ) := (hpair i j).sub continuousOn_const
  have hΞc : ContinuousOn (Function.uncurry (splitStartupError X y)) (Jδ ×ˢ univ) := by
    change ContinuousOn (fun z : ℝ × X.data.M => ∑ i : Fin k, ∑ j : Fin k,
      (|splitStartupGramError X y i j z.1 z.2| +
        |splitStartupGramError X y i j z.1 z.2| ^ (k + 1))) (Jδ ×ˢ univ)
    refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
    exact (hDc i j).abs.add ((hDc i j).abs.pow (k + 1))
  have hωc (l : Fin (k + 1)) :
      ContinuousOn (Function.uncurry (splitPrefixJacobianGen X y l)) (Jδ ×ˢ univ) := by
    change ContinuousOn (fun z : ℝ × X.data.M => Real.sqrt (Matrix.of (fun i j : Fin l.val =>
      (g z.1).inner z.2
        (gradientFun (g z.1) (splitPrefixCoordinatesGen y l i z.1) z.2)
        (gradientFun (g z.1) (splitPrefixCoordinatesGen y l j z.1) z.2))).det) (Jδ ×ˢ univ)
    simp only [Matrix.det_apply', Matrix.of_apply]
    exact (continuousOn_finsetSum _ fun σ' _ => continuousOn_const.mul
      (continuousOn_finsetProd _ fun i _ => hpair _ _)).sqrt
  have hhess (i : Fin k) : ContinuousOn (fun z : ℝ × X.data.M => normSq0S (g z.1) z.2 2
      (hessTensorAt (g z.1) (y i z.1) z.2)) (Jδ ×ˢ univ) :=
    hessTensorAt_normSq_family_continuousOn g (uniqueDiffOn_Icc hJlt) hmetricJ
      (X.data.isSolution.smoothMetric.metricTensor_cont.mono (hJa.trans hcarrier)) (y i)
      (hy.smooth i)
  have hgrad (i : Fin k) : ContinuousOn (fun z : ℝ × X.data.M =>
      Real.sqrt (normGradSqFun (g z.1) (y i z.1) z.2)) (Jδ ×ˢ univ) :=
    (contMDiffOn_gradient_energy_of_joint_metric_within_normed g hmetricJ
      (hy.smooth i)).continuousOn.sqrt
  have hHc : ContinuousOn (Function.uncurry (splitHessianWeightGen X y)) (Jδ ×ˢ univ) := by
    change ContinuousOn (fun z : ℝ × X.data.M => ∑ l : Fin (k + 1), if 2 ≤ l.val then
      (∑ i : Fin k, if i.val < l.val then
        normSq0S (g z.1) z.2 2 (hessTensorAt (g z.1) (y i z.1) z.2) else 0) *
      (∑ i : Fin k, if i.val < l.val then
        Real.sqrt (normGradSqFun (g z.1) (y i z.1) z.2) ^ (l.val - 2) else 0)
      else 0) (Jδ ×ˢ univ)
    refine continuousOn_finsetSum _ fun l _ => continuousOn_ite_zero _ fun _ => ?_
    refine ContinuousOn.mul ?_ ?_
    · refine continuousOn_finsetSum _ fun i _ => continuousOn_ite_zero _ fun _ => ?_
      exact hhess i
    · refine continuousOn_finsetSum _ fun i _ => continuousOn_ite_zero _ fun _ => ?_
      exact (hgrad i).pow _
  let Xl : Fin (k + 1) → ℝ → X.data.M → ℝ := fun l v x =>
    (∑ i : Fin k, normSq0S (g v) x 2 (hessTensorAt (g v) (y i v) x)) *
      (∑ j : Fin k, Real.sqrt (normGradSqFun (g v) (y j v) x) ^ (((l.val - 2 : ℕ)) : ℝ))
  have hXl0c (l : Fin (k + 1)) : ContinuousOn (Function.uncurry (Xl l)) (Jδ ×ˢ univ) :=
    (continuousOn_finsetSum _ fun i _ => hhess i).mul
      (continuousOn_finsetSum _ fun j _ => (hgrad j).rpow_const
        (fun _ _ => Or.inr (Nat.cast_nonneg _)))
  have hX0 (l : Fin (k + 1)) (v : ℝ) (x : X.data.M) : 0 ≤ Xl l v x :=
    mul_nonneg (Finset.sum_nonneg fun _ _ => normSq0S_nonneg _ _ _ _)
      (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (Real.sqrt_nonneg _) _)
  have hRc : ContinuousOn (fun z : ℝ × X.data.M => metricScalarAt (g z.1) z.2)
      (Jδ ×ˢ univ) := (contMDiffOn_scalar_of_joint_metric_normed g hmetricJ).continuousOn
  have hfc := (kernelPotential_contMDiffOn_earlier hK le_rfl p).mono
    (prod_mono hJo Subset.rfl)
  have hwc (β : ℝ) : ContinuousOn (fun z : ℝ × X.data.M =>
      Real.exp (β * kernelPotential g K z.1 0 p z.2)) (Jδ ×ˢ univ) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hfc.continuousOn)
  -- single-time facts
  have hprob0 (v : ℝ) (hv : v ∈ Jδ) :
      IsProbabilityMeasure (conjugateKernelMeasure g K 0 p v) :=
    hK.isProbabilityMeasure_conjugate (hJa hv).1 (hJa hv).2 le_rfl p
  have hcont (F : ℝ → X.data.M → ℝ) (hF : ContinuousOn (Function.uncurry F) (Jδ ×ˢ univ))
      (v : ℝ) (hv : v ∈ Jδ) : Continuous (F v) := continuousOn_univ.mp (hF.uncurry_left v hv)
  have hint0 (F : ℝ → X.data.M → ℝ) (hF : ContinuousOn (Function.uncurry F) (Jδ ×ˢ univ))
      (v : ℝ) (hv : v ∈ Jδ) : Integrable (F v) (conjugateKernelMeasure g K 0 p v) := by
    let := hprob0 v hv
    exact (hcont F hF v hv).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hprops (β : ℝ) (hβ : β ∈ Icc (0 : ℝ) (1 / 8)) :=
    hy.quantitative_properties X.data.isSolution hK hg ha0 le_rfl hflow hcarrier hδ.1 hε'
      one_pos hδtol hβ
  -- the weighted Gram error at the base pole
  have hbaseΞ (β : ℝ) (hβ : β ∈ Icc (0 : ℝ) (1 / 8)) (v : ℝ) (hv : v ∈ Q) :
      (∫ x, splitStartupError X y v x * Real.exp (β * kernelPotential g K v 0 p x)
        ∂conjugateKernelMeasure g K 0 p v) ≤ 2 * (k : ℝ) ^ 2 * ε' := by
    have hvJ : v ∈ Jδ := hBJ (hQB hv)
    have h1 := (hprops β hβ).1
    let w := fun x => Real.exp (β * kernelPotential g K v 0 p x)
    have hD1 (i j : Fin k) : Integrable (fun x => |splitStartupGramError X y i j v x| * w x)
        (conjugateKernelMeasure g K 0 p v) :=
      hint0 (fun v x => |splitStartupGramError X y i j v x| *
        Real.exp (β * kernelPotential g K v 0 p x)) ((hDc i j).abs.mul (hwc β)) v hvJ
    have hD2 (i j : Fin k) : Integrable
        (fun x => |splitStartupGramError X y i j v x| ^ (k + 1) * w x)
        (conjugateKernelMeasure g K 0 p v) :=
      hint0 (fun v x => |splitStartupGramError X y i j v x| ^ (k + 1) *
        Real.exp (β * kernelPotential g K v 0 p x)) (((hDc i j).abs.pow _).mul (hwc β)) v hvJ
    have hb1 (i j : Fin k) : (∫ x, |splitStartupGramError X y i j v x| * w x
        ∂conjugateKernelMeasure g K 0 p v) ≤ ε' := by
      have hh := h1 i j v (hQB hv) 1 ⟨le_rfl, hεinv1⟩
      simp only [Real.rpow_one] at hh
      exact hh
    have hb2 (i j : Fin k) : (∫ x, |splitStartupGramError X y i j v x| ^ (k + 1) * w x
        ∂conjugateKernelMeasure g K 0 p v) ≤ ε' := by
      have hh := h1 i j v (hQB hv) ((k + 1 : ℕ) : ℝ)
        ⟨by exact_mod_cast Nat.le_add_left 1 k, by push_cast; exact hεk⟩
      simp only [Real.rpow_natCast] at hh
      exact hh
    have hexp : (fun x => splitStartupError X y v x * w x) = fun x =>
        ∑ i : Fin k, ∑ j : Fin k, (|splitStartupGramError X y i j v x| * w x +
          |splitStartupGramError X y i j v x| ^ (k + 1) * w x) := by
      funext x
      simp only [splitStartupError, Finset.sum_mul, add_mul]
    have hI (i j : Fin k) : Integrable (fun x => |splitStartupGramError X y i j v x| * w x +
        |splitStartupGramError X y i j v x| ^ (k + 1) * w x)
        (conjugateKernelMeasure g K 0 p v) := (hD1 i j).add (hD2 i j)
    change (∫ x, splitStartupError X y v x * w x ∂conjugateKernelMeasure g K 0 p v) ≤ _
    rw [hexp, integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hI i j))]
    calc
      _ = ∑ i : Fin k, ∑ j : Fin k,
          ((∫ x, |splitStartupGramError X y i j v x| * w x
            ∂conjugateKernelMeasure g K 0 p v) +
          ∫ x, |splitStartupGramError X y i j v x| ^ (k + 1) * w x
            ∂conjugateKernelMeasure g K 0 p v) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum _ (fun j _ => hI i j)]
        exact Finset.sum_congr rfl fun j _ => integral_add (hD1 i j) (hD2 i j)
      _ ≤ ∑ _i : Fin k, ∑ _j : Fin k, (ε' + ε') :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => add_le_add (hb1 i j) (hb2 i j)
      _ = 2 * (k : ℝ) ^ 2 * ε' := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  -- transfer of the prefix errors to the retained pole
  have hprefix (l : Fin (k + 1)) (v : ℝ) (hv : v ∈ Icc (t - r ^ 2) (t - σ * r ^ 2)) :
      |(∫ x, splitPrefixJacobianGen X y l v x ∂conjugateKernelMeasure g K t q v) - 1| ≤
        Kd * ε' := by
    have hvJ : v ∈ Jδ := hWJ hv
    have hav : a ≤ v := (hJa hvJ).1
    have hvt : v ≤ t := by linarith only [hv.2, hσr0]
    let : IsProbabilityMeasure (conjugateKernelMeasure g K t q v) :=
      hK.isProbabilityMeasure_conjugate hav hvt (by linarith only [ht.2]) q
    have hωv : Continuous (splitPrefixJacobianGen X y l v) := hcont _ (hωc l) v hvJ
    have hΞv : Continuous (splitStartupError X y v) := hcont _ hΞc v hvJ
    have hiω : Integrable (splitPrefixJacobianGen X y l v)
        (conjugateKernelMeasure g K t q v) :=
      hωv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hiΞ : Integrable (fun x => 2 * ck * splitStartupError X y v x)
        (conjugateKernelMeasure g K t q v) :=
      (continuous_const.mul hΞv).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hsub : (∫ x, splitPrefixJacobianGen X y l v x ∂conjugateKernelMeasure g K t q v) - 1 =
        ∫ x, (splitPrefixJacobianGen X y l v x - 1) ∂conjugateKernelMeasure g K t q v := by
      rw [integral_sub hiω (integrable_const 1), integral_const, probReal_univ, one_smul]
    rw [hsub]
    have htr : (∫ x, 2 * ck * splitStartupError X y v x ∂conjugateKernelMeasure g K t q v) ≤
        C * ∫ x, 2 * ck * splitStartupError X y v x *
          Real.exp (α * kernelPotential g K v 0 p x) ∂conjugateKernelMeasure g K 0 p v :=
      X.startup_integral_le_weighted hn A G hα hgap htime hδI ha hJ hN hstatic ht
        (hwin v hv) q hq (fun x => 2 * ck * splitStartupError X y v x)
        (continuous_const.mul hΞv)
        (fun x => mul_nonneg (by positivity) (splitStartupError_nonneg X y v x))
    have hbase := hbaseΞ α (by norm_num [α]) v (hWQ hv)
    have hmul : (∫ x, 2 * ck * splitStartupError X y v x *
        Real.exp (α * kernelPotential g K v 0 p x) ∂conjugateKernelMeasure g K 0 p v) =
        2 * ck * ∫ x, splitStartupError X y v x * Real.exp (α * kernelPotential g K v 0 p x)
          ∂conjugateKernelMeasure g K 0 p v := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
    calc
      _ ≤ ∫ x, |splitPrefixJacobianGen X y l v x - 1| ∂conjugateKernelMeasure g K t q v :=
        abs_integral_le_integral_abs
      _ ≤ ∫ x, 2 * ck * splitStartupError X y v x ∂conjugateKernelMeasure g K t q v :=
        integral_mono (hiω.sub (integrable_const 1)).abs hiΞ
          (fun x => abs_splitPrefixJacobianGen_sub_one_le X y l v x)
      _ ≤ C * (2 * ck * (2 * (k : ℝ) ^ 2 * ε')) := by
        rw [hmul] at htr
        refine htr.trans ?_
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbase (by positivity))
          hC.le
      _ = Kd * ε' := by ring
  -- the denominators
  have hden (l : Fin (k + 1)) : r ^ 2 / 4 ≤ ∫ v in (t - r ^ 2)..(t - r ^ 2 / 2), ∫ x,
      splitPrefixJacobianGen X y l v x ∂conjugateKernelMeasure g K t q v := by
    have hsubt : Icc (t - r ^ 2) (t - r ^ 2 / 2) ⊆ Icc a t := fun v hv =>
      ⟨(hJa (hWJ (hsubWh hv))).1, by linarith only [hv.2, hrsq]⟩
    have hh := X.startup_const_le_moving_integral htime hJ q
      hat (by linarith only [ht.2]) hs₀h₀ hsubt
      (splitPrefixJacobianGen X y l) ((hωc l).mono (prod_mono (hsubWh.trans hWJ) Subset.rfl))
      (1 / 2) (fun v hv => by
        have := hprefix l v (hsubWh hv)
        have h2 : 1 / 2 ≤ ∫ x, splitPrefixJacobianGen X y l v x
            ∂conjugateKernelMeasure g K t q v := by
          linarith only [(abs_le.mp this).1, hεd]
        exact h2)
    calc
      r ^ 2 / 4 = (t - r ^ 2 / 2 - (t - r ^ 2)) * (1 / 2) := by ring
      _ ≤ _ := hh
  -- the endpoint drops
  have hdrop : (∑ l : Fin (k + 1),
      ((∫ x, splitPrefixJacobianGen X y l (t - r ^ 2) x
          ∂conjugateKernelMeasure g K t q (t - r ^ 2)) -
        ∫ x, splitPrefixJacobianGen X y l (t - σ * r ^ 2) x
          ∂conjugateKernelMeasure g K t q (t - σ * r ^ 2))) ≤
      ((k : ℝ) + 1) * (2 * (Kd * ε')) := by
    calc
      _ ≤ ∑ _l : Fin (k + 1), 2 * (Kd * ε') := by
        apply Finset.sum_le_sum
        intro l _
        have h1 := hprefix l (t - r ^ 2) ⟨le_rfl, hs₀d₀⟩
        have h2 := hprefix l (t - σ * r ^ 2) ⟨hs₀d₀, le_rfl⟩
        linarith only [(abs_le.mp h1).2, (abs_le.mp h2).1]
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
  have hWa0 : Icc (t - r ^ 2) (t - σ * r ^ 2) ⊆ Icc a 0 := hWJ.trans hJa
  -- the Hessian term
  have hXl (l : Fin (k + 1)) : (∫ v in (t - r ^ 2)..(t - σ * r ^ 2), ∫ x, Xl l v x *
      Real.exp (α * kernelPotential g K v 0 p x) ∂conjugateKernelMeasure g K 0 p v) ≤ ε' := by
    have hpl : (((l.val - 2 : ℕ)) : ℝ) ∈ Icc (0 : ℝ) ε'⁻¹ := by
      refine ⟨Nat.cast_nonneg _, le_trans ?_ hεk⟩
      have : l.val - 2 ≤ k := (Nat.sub_le _ _).trans (Nat.le_of_lt_succ l.isLt)
      have h' : (((l.val - 2 : ℕ)) : ℝ) ≤ k := by exact_mod_cast this
      linarith only [h']
    have h3 := (hprops α (by norm_num [α])).2.2 (((l.val - 2 : ℕ)) : ℝ) hpl 0
      ⟨le_rfl, inv_nonneg.mpr hε0'.le⟩
    simp only [Real.rpow_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at h3
    let Y := fun v x => Xl l v x * (k : ℝ) * Real.exp (α * kernelPotential g K v 0 p x)
    have hYc : ContinuousOn (Function.uncurry Y) (Jδ ×ˢ univ) :=
      ((hXl0c l).mul continuousOn_const).mul (hwc α)
    have hY0 (v : ℝ) (x : X.data.M) : 0 ≤ Y v x :=
      mul_nonneg (mul_nonneg (hX0 l v x) hk0) (Real.exp_pos _).le
    have hle : ∀ v ∈ Icc (t - r ^ 2) (t - σ * r ^ 2), ∀ x,
        Xl l v x * Real.exp (α * kernelPotential g K v 0 p x) ≤ Y v x := by
      intro v _ x
      rcases Nat.eq_zero_or_pos k with hk | hk
      · have hz : Xl l v x = 0 := by
          subst hk
          simp only [Xl, Finset.univ_eq_empty, Finset.sum_empty, zero_mul]
        simp only [Y, hz, zero_mul, le_refl]
      · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
        have hw0 := (Real.exp_pos (α * kernelPotential g K v 0 p x)).le
        have hx := hX0 l v x
        have hh := mul_le_mul_of_nonneg_left hk1 (mul_nonneg hx hw0)
        calc
          Xl l v x * Real.exp (α * kernelPotential g K v 0 p x) =
              Xl l v x * Real.exp (α * kernelPotential g K v 0 p x) * 1 := by ring
          _ ≤ Xl l v x * Real.exp (α * kernelPotential g K v 0 p x) * k := hh
          _ = Y v x := by dsimp only [Y]; ring
    have hm := X.startup_moving_integral_mono htime hJ p haT0 le_rfl hs₀d₀ hWa0
      (fun v x => Xl l v x * Real.exp (α * kernelPotential g K v 0 p x)) Y
      (((hXl0c l).mul (hwc α)).mono (prod_mono hWJ Subset.rfl))
      (hYc.mono (prod_mono hWJ Subset.rfl)) hle
    have hBεlt : splittingStart 0 ε' 1 < splittingEnd 0 ε' 1 :=
      (splitting_time_order (T := (0 : ℝ)) hε0' hε'.2 (by norm_num : (0 : ℝ) < 1)).1
    have hYi := (hK.continuousOn_conjugate_moving_integral hg haT0 le_rfl p
      (hBJ.trans hJa) Y (hYc.mono (prod_mono hBJ Subset.rfl))).intervalIntegrable_of_Icc
        (μ := volume) hBεlt.le
    have hint := intervalIntegral.integral_mono_interval
      (hQB (hWQ ⟨le_rfl, hs₀d₀⟩)).1 hs₀d₀ (hQB (hWQ ⟨hs₀d₀, le_rfl⟩)).2
      (Filter.Eventually.of_forall fun v => integral_nonneg fun x => hY0 v x) hYi
    exact hm.trans (hint.trans h3)
  have hhessT : (∫ v in (t - r ^ 2)..(t - σ * r ^ 2), ∫ x, splitHessianWeightGen X y v x
      ∂conjugateKernelMeasure g K t q v) ≤ C * (((k : ℝ) + 1) * ε') := by
    have htr := X.startup_interval_integral_le_weighted hn A G hα hgap htime hδI ha hJ hN
      hstatic ht q hq hs₀d₀ hwin (splitHessianWeightGen X y)
      (hHc.mono (prod_mono hWJ Subset.rfl))
      ((hHc.mul (hwc α)).mono (prod_mono hWJ Subset.rfl))
      (splitHessianWeightGen_nonneg X y)
    refine htr.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    let Z := fun v x => ∑ l : Fin (k + 1),
      Xl l v x * Real.exp (α * kernelPotential g K v 0 p x)
    have hZc : ContinuousOn (Function.uncurry Z) (Jδ ×ˢ univ) :=
      continuousOn_finsetSum _ fun l _ => (hXl0c l).mul (hwc α)
    have hm := X.startup_moving_integral_mono htime hJ p haT0 le_rfl hs₀d₀ hWa0
      (fun v x => splitHessianWeightGen X y v x * Real.exp (α * kernelPotential g K v 0 p x)) Z
      (((hHc.mul (hwc α))).mono (prod_mono hWJ Subset.rfl))
      (hZc.mono (prod_mono hWJ Subset.rfl)) (fun v _ x => by
        dsimp only [Z]
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (splitHessianWeightGen_le X y v x)
          (Real.exp_pos _).le)
    refine hm.trans ?_
    have hsplit : (∫ v in (t - r ^ 2)..(t - σ * r ^ 2), ∫ x, Z v x
        ∂conjugateKernelMeasure g K 0 p v) = ∑ l : Fin (k + 1),
          ∫ v in (t - r ^ 2)..(t - σ * r ^ 2), ∫ x, Xl l v x *
            Real.exp (α * kernelPotential g K v 0 p x) ∂conjugateKernelMeasure g K 0 p v := by
      have hpt : ∀ v ∈ Set.uIcc (t - r ^ 2) (t - σ * r ^ 2),
          (∫ x, Z v x ∂conjugateKernelMeasure g K 0 p v) = ∑ l : Fin (k + 1),
            ∫ x, Xl l v x * Real.exp (α * kernelPotential g K v 0 p x)
              ∂conjugateKernelMeasure g K 0 p v := by
        intro v hv
        rw [Set.uIcc_of_le hs₀d₀] at hv
        exact integral_finsetSum _ fun l _ =>
          hint0 (fun v x => Xl l v x * Real.exp (α * kernelPotential g K v 0 p x))
            ((hXl0c l).mul (hwc α)) v (hWJ hv)
      rw [intervalIntegral.integral_congr hpt]
      exact intervalIntegral.integral_finsetSum fun l _ =>
        (hK.continuousOn_conjugate_moving_integral hg haT0 le_rfl p hWa0
          (fun v x => Xl l v x * Real.exp (α * kernelPotential g K v 0 p x))
          (((hXl0c l).mul (hwc α)).mono (prod_mono hWJ Subset.rfl))).intervalIntegrable_of_Icc
          hs₀d₀
    have hsum := Finset.sum_le_sum fun l (_ : l ∈ (Finset.univ : Finset (Fin (k + 1)))) => hXl l
    have hconst : ∑ _l : Fin (k + 1), ε' = ((k : ℝ) + 1) * ε' := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    exact (le_of_eq hsplit).trans (hsum.trans (le_of_eq hconst))
  -- the scalar term
  have hscal : (∫ v in (t - r ^ 2)..(t - σ * r ^ 2), ∫ x, |metricScalarAt (g v) x| *
      splitPrefixJacobianGen X y (Fin.last k) v x ∂conjugateKernelMeasure g K t q v) ≤
      C * ((nn : ℝ) * δ / (2 * θ) + θ * B₀ / 2) := by
    have hRωc : ContinuousOn (Function.uncurry (fun v x => |metricScalarAt (g v) x| *
        splitPrefixJacobianGen X y (Fin.last k) v x)) (Jδ ×ˢ univ) :=
      hRc.abs.mul (hωc (Fin.last k))
    have htr := X.startup_interval_integral_le_weighted hn A G hα hgap htime hδI ha hJ hN
      hstatic ht q hq hs₀d₀ hwin _ (hRωc.mono (prod_mono hWJ Subset.rfl))
      ((hRωc.mul (hwc α)).mono (prod_mono hWJ Subset.rfl))
      (fun v x => mul_nonneg (abs_nonneg _) (splitPrefixJacobianGen_nonneg X y _ v x))
    refine htr.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    let F1 := fun v x => metricScalarAt (g v) x ^ 2
    let F2 := fun v x => splitPrefixJacobianGen X y (Fin.last k) v x ^ 2 *
      Real.exp ((1 / 8) * kernelPotential g K v 0 p x)
    have hF1c : ContinuousOn (Function.uncurry F1) (Jδ ×ˢ univ) := hRc.pow 2
    have hF2c : ContinuousOn (Function.uncurry F2) (Jδ ×ˢ univ) :=
      ((hωc (Fin.last k)).pow 2).mul (hwc (1 / 8))
    let F := fun v x => F1 v x / (2 * θ) + θ / 2 * F2 v x
    have hFc : ContinuousOn (Function.uncurry F) (Jδ ×ˢ univ) :=
      (hF1c.div_const _).add (continuousOn_const.mul hF2c)
    have hm := X.startup_moving_integral_mono htime hJ p haT0 le_rfl hs₀d₀ hWa0
      (fun v x => |metricScalarAt (g v) x| * splitPrefixJacobianGen X y (Fin.last k) v x *
        Real.exp (α * kernelPotential g K v 0 p x)) F
      ((hRωc.mul (hwc α)).mono (prod_mono hWJ Subset.rfl))
      (hFc.mono (prod_mono hWJ Subset.rfl)) (fun v _ x => by
        set u := |metricScalarAt (g v) x|
        set b := splitPrefixJacobianGen X y (Fin.last k) v x *
          Real.exp (α * kernelPotential g K v 0 p x)
        have hb2 : b ^ 2 = F2 v x := by
          dsimp only [b, F2]
          rw [mul_pow, ← Real.exp_nat_mul]
          congr 2
          push_cast
          ring
        have hu2 : u ^ 2 = F1 v x := sq_abs _
        have hkey : F v x - u * b = (u - θ * b) ^ 2 / (2 * θ) := by
          dsimp only [F]
          rw [← hb2, ← hu2]
          field_simp
          ring
        have hnn : 0 ≤ (u - θ * b) ^ 2 / (2 * θ) := by positivity
        change u * splitPrefixJacobianGen X y (Fin.last k) v x *
          Real.exp (α * kernelPotential g K v 0 p x) ≤ F v x
        have : u * splitPrefixJacobianGen X y (Fin.last k) v x *
            Real.exp (α * kernelPotential g K v 0 p x) = u * b := by
          dsimp only [b]; ring
        rw [this]
        linarith only [hkey, hnn])
    refine hm.trans ?_
    have hF1i := (hK.continuousOn_conjugate_moving_integral hg haT0 le_rfl p hWa0 F1
      (hF1c.mono (prod_mono hWJ Subset.rfl))).intervalIntegrable_of_Icc (μ := volume) hs₀d₀
    have hF2i := (hK.continuousOn_conjugate_moving_integral hg haT0 le_rfl p hWa0 F2
      (hF2c.mono (prod_mono hWJ Subset.rfl))).intervalIntegrable_of_Icc (μ := volume) hs₀d₀
    have hlin : (∫ v in (t - r ^ 2)..(t - σ * r ^ 2), ∫ x, F v x
        ∂conjugateKernelMeasure g K 0 p v) =
        (∫ v in (t - r ^ 2)..(t - σ * r ^ 2), ∫ x, F1 v x ∂conjugateKernelMeasure g K 0 p v) /
          (2 * θ) +
        θ / 2 * ∫ v in (t - r ^ 2)..(t - σ * r ^ 2), ∫ x, F2 v x
          ∂conjugateKernelMeasure g K 0 p v := by
      have hpt : ∀ v ∈ Set.uIcc (t - r ^ 2) (t - σ * r ^ 2),
          (∫ x, F v x ∂conjugateKernelMeasure g K 0 p v) =
            (∫ x, F1 v x ∂conjugateKernelMeasure g K 0 p v) / (2 * θ) +
              θ / 2 * ∫ x, F2 v x ∂conjugateKernelMeasure g K 0 p v := by
        intro v hv
        rw [Set.uIcc_of_le hs₀d₀] at hv
        have h1 := hint0 F1 hF1c v (hWJ hv)
        have h2 := hint0 F2 hF2c v (hWJ hv)
        dsimp only [F]
        rw [integral_add (h1.div_const _) (h2.const_mul _), integral_div, integral_const_mul]
      rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_add
        (hF1i.div_const _) (hF2i.const_mul _), intervalIntegral.integral_div,
        intervalIntegral.integral_const_mul]
    refine (le_of_eq hlin).trans ?_
    -- the scalar square
    have hsq := X.original_macro_scalar_square_integrable_and_le_gen hn htime hδ8 ha hJ hstatic
    dsimp only at hsq
    have hF1le : (∫ v in (t - r ^ 2)..(t - σ * r ^ 2), ∫ x, F1 v x
        ∂conjugateKernelMeasure g K 0 p v) ≤ (nn : ℝ) * δ := by
      have hQi : IntervalIntegrable (fun v => ∫ x, F1 v x ∂conjugateKernelMeasure g K 0 p v)
          volume (-4) (-1 / 2) :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr hsq.1
      have hh := intervalIntegral.integral_mono_interval (hWQ ⟨le_rfl, hs₀d₀⟩).1 hs₀d₀
        (hWQ ⟨hs₀d₀, le_rfl⟩).2
        (Filter.Eventually.of_forall fun v => integral_nonneg fun x => sq_nonneg _) hQi
      exact hh.trans hsq.2
    -- the Jacobian square
    have hF2le : (∫ v in (t - r ^ 2)..(t - σ * r ^ 2), ∫ x, F2 v x
        ∂conjugateKernelMeasure g K 0 p v) ≤ (t - σ * r ^ 2 - (t - r ^ 2)) * B₀ := by
      apply X.startup_moving_integral_le_const htime hJ p haT0 le_rfl hs₀d₀ hWa0 F2
        (hF2c.mono (prod_mono hWJ Subset.rfl)) B₀
      intro v hv
      have hvJ := hWJ hv
      have hav : a ≤ v := (hJa hvJ).1
      have hv0 : v < 0 := by linarith only [hv.2, ht.2, hσr0]
      have hRv (x : X.data.M) : -1 ≤ metricScalarAt (S.base.metric v) x := by
        have hh := hstatic.scalar_lower v (by simpa only [htime] using hvJ) x
        simp only [one_pow, inv_one, mul_one] at hh
        linarith only [hh, hδ512]
      have hexp := integral_exp_kernelPotential_le S X.data.isSolution hflow hg hK hav hv0
        le_rfl p (α := 1 / 8) (by norm_num) hRv
      have hexp' : (∫ x, Real.exp ((1 / 8) * kernelPotential g K v 0 p x)
          ∂conjugateKernelMeasure g K 0 p v) ≤ Real.exp (((nn : ℝ) + 3) / 8) := by
        refine hexp.trans (Real.exp_le_exp.mpr ?_)
        have hv3 : -3 ≤ v := by linarith only [hv.1, ht.1, hr2]
        rw [← hnn]
        linarith only [hv3]
      have hbase := hbaseΞ (1 / 8) (by norm_num) v (hWQ hv)
      have hw8 : ContinuousOn (Function.uncurry (fun v x =>
          Real.exp ((1 / 8) * kernelPotential g K v 0 p x))) (Jδ ×ˢ univ) := hwc (1 / 8)
      have hiw := hint0 _ hw8 v hvJ
      have hiΞ := hint0 (fun v x => splitStartupError X y v x *
        Real.exp ((1 / 8) * kernelPotential g K v 0 p x)) (hΞc.mul hw8) v hvJ
      have hiF2 := hint0 F2 hF2c v hvJ
      have hmono : (∫ x, F2 v x ∂conjugateKernelMeasure g K 0 p v) ≤
          ∫ x, (Real.exp ((1 / 8) * kernelPotential g K v 0 p x) +
            2 * ck * (splitStartupError X y v x *
              Real.exp ((1 / 8) * kernelPotential g K v 0 p x)))
            ∂conjugateKernelMeasure g K 0 p v := by
        refine integral_mono hiF2 (hiw.add (hiΞ.const_mul _)) fun x => ?_
        have h := splitPrefixJacobianGen_sq_le X y (Fin.last k) v x
        have hw0 := (Real.exp_pos ((1 / 8) * kernelPotential g K v 0 p x)).le
        have hh := mul_le_mul_of_nonneg_right h hw0
        dsimp only [F2, ck]
        linarith only [hh]
      refine hmono.trans ?_
      rw [integral_add hiw (hiΞ.const_mul _), integral_const_mul]
      have hb2 := mul_le_mul_of_nonneg_left hbase (by positivity : (0 : ℝ) ≤ 2 * ck)
      dsimp only [B₀]
      linarith only [hexp', hb2]
    have hlen : t - σ * r ^ 2 - (t - r ^ 2) ≤ 1 := by linarith only [hr2, hσr0]
    have hlen0 : 0 ≤ t - σ * r ^ 2 - (t - r ^ 2) := by linarith only [hs₀d₀]
    have h1 : (∫ v in (t - r ^ 2)..(t - σ * r ^ 2), ∫ x, F1 v x
        ∂conjugateKernelMeasure g K 0 p v) / (2 * θ) ≤ (nn : ℝ) * δ / (2 * θ) :=
      div_le_div_of_nonneg_right hF1le (by positivity)
    have h2 : θ / 2 * ∫ v in (t - r ^ 2)..(t - σ * r ^ 2), ∫ x, F2 v x
        ∂conjugateKernelMeasure g K 0 p v ≤ θ * B₀ / 2 := by
      have := mul_le_mul_of_nonneg_left (hF2le.trans
        (mul_le_of_le_one_left hB₀.le hlen)) (by positivity : (0 : ℝ) ≤ θ / 2)
      linarith only [this]
    linarith only [h1, h2]
  -- assembly
  have hinf : r ^ 2 / 4 ≤ ⨅ l : Fin (k + 1), ∫ v in (t - r ^ 2)..(t - r ^ 2 / 2), ∫ x,
      splitPrefixJacobianGen X y l v x ∂conjugateKernelMeasure g K t q v := le_ciInf hden
  have hσinf : σ / 4 ≤ σ / r ^ 2 * ⨅ l : Fin (k + 1),
      ∫ v in (t - r ^ 2)..(t - r ^ 2 / 2), ∫ x,
        splitPrefixJacobianGen X y l v x ∂conjugateKernelMeasure g K t q v := by
    have hh := mul_le_mul_of_nonneg_left hinf (div_nonneg hσ0.le hrsq.le)
    have he : σ / r ^ 2 * (r ^ 2 / 4) = σ / 4 := by field_simp [hrsq.ne']
    linarith only [hh, he]
  have hA1 : C * ((nn : ℝ) * δ / (2 * θ)) ≤ σ / 16 := by
    have hh : C * ((nn : ℝ) * δ / (2 * θ)) ≤ C * ((nn : ℝ) * δ₁ / (2 * θ)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hδδ₁ hnr.le) (by positivity)) hC.le
    have hn1 : (nn : ℝ) + 1 ≠ 0 := by positivity
    have he : C * ((nn : ℝ) * δ₁ / (2 * θ)) = σ * nn / (16 * ((nn : ℝ) + 1)) := by
      dsimp only [δ₁]
      field_simp [hC.ne', hθ.ne', hn1]
      ring
    have hl : σ * nn / (16 * ((nn : ℝ) + 1)) ≤ σ / 16 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [hσ0, hnr]
    linarith only [hh, he, hl]
  have hA2 : C * (θ * B₀ / 2) ≤ σ / 16 := by
    have hb1 : B₀ + 1 ≠ 0 := by positivity
    have he : C * (θ * B₀ / 2) = σ * B₀ / (16 * (B₀ + 1)) := by
      dsimp only [θ]
      field_simp [hC.ne', hb1]
      ring
    have hl : σ * B₀ / (16 * (B₀ + 1)) ≤ σ / 16 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [hσ0, hB₀]
    linarith only [he, hl]
  have hKc : 4 * (C * (((k : ℝ) + 1) * ε')) + ((k : ℝ) + 1) * (2 * (Kd * ε')) = Kc * ε' := by
    dsimp only [Kc, Kd]
    ring
  have hcost := add_le_add (add_le_add hscal (mul_le_mul_of_nonneg_left hhessT
    (by norm_num : (0 : ℝ) ≤ 4))) hdrop
  have hfin : C * ((nn : ℝ) * δ / (2 * θ) + θ * B₀ / 2) + 4 * (C * (((k : ℝ) + 1) * ε')) +
      ((k : ℝ) + 1) * (2 * (Kd * ε')) ≤ σ / 4 := by
    have he : C * ((nn : ℝ) * δ / (2 * θ) + θ * B₀ / 2) + 4 * (C * (((k : ℝ) + 1) * ε')) +
        ((k : ℝ) + 1) * (2 * (Kd * ε')) =
        C * ((nn : ℝ) * δ / (2 * θ)) + C * (θ * B₀ / 2) + Kc * ε' := by
      rw [← hKc]
      ring
    rw [he]
    linarith only [hA1, hA2, hεc, hσ0]
  have key : (∫ v in (t - r ^ 2)..(t - σ * r ^ 2), ∫ x, |metricScalarAt (g v) x| *
      splitPrefixJacobianGen X y (Fin.last k) v x ∂conjugateKernelMeasure g K t q v) +
      4 * (∫ v in (t - r ^ 2)..(t - σ * r ^ 2), ∫ x, splitHessianWeightGen X y v x
        ∂conjugateKernelMeasure g K t q v) +
      (∑ l : Fin (k + 1),
        ((∫ x, splitPrefixJacobianGen X y l (t - r ^ 2) x
            ∂conjugateKernelMeasure g K t q (t - r ^ 2)) -
          ∫ x, splitPrefixJacobianGen X y l (t - σ * r ^ 2) x
            ∂conjugateKernelMeasure g K t q (t - σ * r ^ 2))) -
      σ / r ^ 2 * (⨅ l : Fin (k + 1), ∫ v in (t - r ^ 2)..(t - r ^ 2 / 2), ∫ x,
        splitPrefixJacobianGen X y l v x ∂conjugateKernelMeasure g K t q v) ≤ 0 := by
    linarith only [hcost, hfin, hσinf]
  exact key

/-! ## The startup child -/

/-- **`SplitPassingStartupStatementGen` holds.** The threshold of
`exists_split_startup_threshold_gen` is eventually above the row errors `δ i → 0`. -/
theorem splitPassingStartupGen {n : ℕ} : SplitPassingStartupStatementGen.{u} E n := by
  intro hdim hn A G σ hσ rmin hrmin X δ y hrows
  have hpos : 0 < Module.finrank ℝ E := by omega
  obtain ⟨δ₀, hδ₀, hmain⟩ := exists_split_startup_threshold_gen.{u} hpos A G hσ hrmin (n - 2)
  have hev : ∀ᶠ i in atTop, δ i < δ₀ := hrows.tolerance_tendsto.eventually (gt_mem_nhds hδ₀)
  filter_upwards [hev] with i hi
  intro t ht x hx r hr
  have htime := hrows.time_eq i
  exact hmain (X i) htime (δ i) ⟨hrows.tolerance_pos i, hi.le⟩
    (by simpa only [htime] using hrows.kernel_start i)
    (by simpa only [htime] using hrows.regular i) (hrows.entropy i) (hrows.static i)
    (y i) (hrows.split i) t ht x hx r hr

end RicciFlow.Bamler.Structure

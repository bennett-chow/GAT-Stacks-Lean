/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.StrongSplittingGramLp
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenStartupDet
import RicciFlow.Bamler.Structure.SplittingCoordinatesScaling
import RicciFlow.Geometry.Operator.CotangentExteriorPrefixAffineAction
import RicciFlow.Geometry.Operator.CotangentExteriorPrefixNorm
import RicciFlow.Geometry.Operator.Gradient.PairingScaling
import RicciFlow.Geometry.Operator.Gradient.PairingRegularity

/-! # The `k`-coordinate Gram Jacobian: rescaling, affine action and `L²` error

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Cl_rprime_A_b` (line 6774ff.).
For `k` coordinates `y` on a metric family `g`, `scalarStoppingGramJacobian g y t x` is
`|ω_k| = (det (⟨∇y_i, ∇y_j⟩)_{i,j<k})^{1/2}`. This file proves, for every `k`:

* parabolic invariance under `rescaledMetricFamily` and `rescaledSplittingCoordinates`
  (`k`-coordinate form of `unregularized_prefix_jacobians_rescaled`);
* `|ω_k(B(y - c))| = |det B| |ω_k(y)|` for lower triangular `B`
  (`k`-coordinate form of `regularizedOrderedTwoJacobian_zero_centered_lowerTriangular`);
* joint continuity on a smooth band;
* the `L²` error `∫ (|ω_k| - 1)² dν ≤ 4 c_k² k⁴ √(9δ/ε) 3^{1/ε}` of a strong
  `(k, δ, r)`-splitting map at every time of the `ε`-band, when `2k + 2 ≤ ε⁻¹`
  (`k`-coordinate form of `integral_ordered_two_jacobian_error_sq_le_on_epsilon_band`).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open scoped Manifold ContDiff Matrix ENNReal
namespace RicciFlow.Bamler.Structure

section Pointwise
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- `|ω_k| = |dy_0 ∧ … ∧ dy_{k-1}|` at time `t`: the square root of the Gram determinant of
the `k` gradients of `y` for the metric `g t` (`1` for `k = 0`). -/
def scalarStoppingGramJacobian (g : ℝ → SmoothRiemannianMetric I M) {k : ℕ}
    (y : Fin k → ℝ → M → ℝ) (t : ℝ) (x : M) : ℝ :=
  Real.sqrt (Matrix.of (fun i j : Fin k =>
    (g t).inner x (gradientFun (g t) (y i t) x) (gradientFun (g t) (y j t) x))).det

theorem scalarStoppingGramJacobian_nonneg (g : ℝ → SmoothRiemannianMetric I M) {k : ℕ}
    (y : Fin k → ℝ → M → ℝ) (t : ℝ) (x : M) : 0 ≤ scalarStoppingGramJacobian g y t x :=
  Real.sqrt_nonneg _

/-- **Parabolic invariance.** Coordinates and metric rescale together, so the Gram Jacobian of
the rescaled coordinates at rescaled time `s` is the original one at `t₀ + s / c`. -/
theorem scalarStoppingGramJacobian_rescaled (g : ℝ → SmoothRiemannianMetric I M) {k : ℕ}
    (y : Fin k → ℝ → M → ℝ) {c : ℝ} (hc : 0 < c) (t₀ s : ℝ) (x : M)
    (hy : ∀ i, MDifferentiableAt I 𝓘(ℝ) (y i (t₀ + s / c)) x) :
    scalarStoppingGramJacobian (rescaledMetricFamily g c hc t₀)
      (rescaledSplittingCoordinates c t₀ y) s x =
      scalarStoppingGramJacobian g y (t₀ + s / c) x := by
  have hz (i : Fin k) : rescaledSplittingCoordinates c t₀ y i s =
      Real.sqrt c • y i (t₀ + s / c) := by
    funext w
    rfl
  have hgrad (i : Fin k) : gradientFun (g (t₀ + s / c))
      (rescaledSplittingCoordinates c t₀ y i s) x =
      Real.sqrt c • gradientFun (g (t₀ + s / c)) (y i (t₀ + s / c)) x := by
    rw [hz]
    exact gradientFun_const_smul _ _ (hy i)
  have hpair (i j : Fin k) : (rescaledMetricFamily g c hc t₀ s).inner x
      (gradientFun (rescaledMetricFamily g c hc t₀ s)
        (rescaledSplittingCoordinates c t₀ y i s) x)
      (gradientFun (rescaledMetricFamily g c hc t₀ s)
        (rescaledSplittingCoordinates c t₀ y j s) x) =
      (g (t₀ + s / c)).inner x (gradientFun (g (t₀ + s / c)) (y i (t₀ + s / c)) x)
        (gradientFun (g (t₀ + s / c)) (y j (t₀ + s / c)) x) := by
    change (scaleMetric c hc (g (t₀ + s / c))).inner x
      (gradientFun (scaleMetric c hc (g (t₀ + s / c)))
        (rescaledSplittingCoordinates c t₀ y i s) x)
      (gradientFun (scaleMetric c hc (g (t₀ + s / c)))
        (rescaledSplittingCoordinates c t₀ y j s) x) = _
    rw [gradient_pairing_scaleMetric, hgrad i, hgrad j]
    simp only [map_smul, smul_apply, smul_eq_mul]
    rw [← mul_assoc (Real.sqrt c), ← pow_two, Real.sq_sqrt hc.le,
      ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  unfold scalarStoppingGramJacobian
  congr 2
  ext i j
  exact hpair i j

/-- **Centered lower triangular action.** `|ω_k(B(y - c))| = |det B| |ω_k(y)|`, also where
both Jacobians vanish. -/
theorem scalarStoppingGramJacobian_centered_lowerTriangular
    (g : ℝ → SmoothRiemannianMetric I M) {k : ℕ} (y : Fin k → ℝ → M → ℝ)
    (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.IsLowerTriangular)
    (c : Fin k → ℝ) (t : ℝ) (x : M)
    (hy : ∀ j, MDifferentiableAt I 𝓘(ℝ) (y j t) x) :
    scalarStoppingGramJacobian g (fun i r z => ∑ j, A i j * (y j r z - c j)) t x =
      |A.det| * scalarStoppingGramJacobian g y t x := by
  have hleft := prefix_gradient_gram_sqrt_eq_cotangent_exterior_norm (g t)
    (fun i z => ∑ j, A i j * (y j t z - c j)) (le_refl k) x
  have hright := prefix_gradient_gram_sqrt_eq_cotangent_exterior_norm (g t)
    (fun i => y i t) (le_refl k) x
  have haction := cotangent_exterior_prefix_norm_centered_row_action_of_isLowerTriangular
    I (g t) (le_refl k) A hA (fun i => y i t) c x hy
  simp only [Fin.castLE_refl] at hleft hright haction
  unfold scalarStoppingGramJacobian
  rw [hleft, hright, Matrix.det_of_isLowerTriangular A hA]
  exact haction

end Pointwise

section Band
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [CompactSpace M] in
/-- Joint continuity of the Gram Jacobian on a band where the metric and the coordinates are
smooth. -/
theorem scalarStoppingGramJacobian_continuousOn (g : ℝ → SmoothRiemannianMetric I M)
    {a b : ℝ} (hg : MetricFamilyLocallySmoothOn g a b) {s : Set ℝ} (hs : s ⊆ Icc a b)
    {k : ℕ} (y : Fin k → ℝ → M → ℝ)
    (hy : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (y i))
      (s ×ˢ univ)) :
    ContinuousOn (Function.uncurry (scalarStoppingGramJacobian g y)) (s ×ˢ univ) := by
  have hmetric := hg.contMDiffOn.mono (prod_mono hs Subset.rfl)
  have hpair (i j : Fin k) : ContinuousOn (fun z : ℝ × M => (g z.1).inner z.2
      (gradientFun (g z.1) (y i z.1) z.2) (gradientFun (g z.1) (y j z.1) z.2))
      (s ×ˢ univ) :=
    (gradient_pairing_contMDiffOn_family g hmetric (y i) (y j) (hy i) (hy j)).continuousOn
  have hM : ContinuousOn (fun z : ℝ × M => Matrix.of (fun i j : Fin k =>
      (g z.1).inner z.2 (gradientFun (g z.1) (y i z.1) z.2)
        (gradientFun (g z.1) (y j z.1) z.2))) (s ×ˢ univ) :=
    continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => hpair i j
  exact Real.continuous_sqrt.comp_continuousOn ((continuous_id.matrix_det).comp_continuousOn hM)

/-- Pointwise: `(√det G - 1)² ≤ c_k² k² Σ_{i,j} (2 a_ij² + 2 a_ij^{2k+2})`, with
`a_ij = |⟨∇y_i, ∇y_j⟩ - δ_ij|`. -/
theorem sqrt_det_sub_one_sq_le_gramErrors {k : ℕ}
    (G : Matrix (Fin k) (Fin k) ℝ) :
    (Real.sqrt G.det - 1) ^ 2 ≤
      detPerturbationConstant k ^ 2 * (k : ℝ) ^ 2 * ∑ i, ∑ j,
        (2 * |G i j - (1 : Matrix (Fin k) (Fin k) ℝ) i j| ^ 2 +
          2 * |G i j - (1 : Matrix (Fin k) (Fin k) ℝ) i j| ^ (2 * k + 2)) := by
  set c := detPerturbationConstant k
  have hc0 : 0 ≤ c := detPerturbationConstant_nonneg k
  set b : Fin k → Fin k → ℝ := fun i j => |G i j - (1 : Matrix (Fin k) (Fin k) ℝ) i j| +
    |G i j - (1 : Matrix (Fin k) (Fin k) ℝ) i j| ^ (k + 1) with hb
  have hb0 (i j : Fin k) : 0 ≤ b i j := add_nonneg (abs_nonneg _) (pow_nonneg (abs_nonneg _) _)
  have h1 : |Real.sqrt G.det - 1| ≤ c * ∑ i, ∑ j, b i j :=
    (abs_sqrt_sub_one_le_real _).trans (abs_det_sub_one_le_entries G)
  have hS0 : 0 ≤ ∑ i, ∑ j, b i j := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    hb0 i j
  have h2 : (Real.sqrt G.det - 1) ^ 2 ≤ c ^ 2 * (∑ i, ∑ j, b i j) ^ 2 := by
    rw [← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hcs : (∑ i, ∑ j, b i j) ^ 2 ≤ (k : ℝ) ^ 2 * ∑ i, ∑ j, b i j ^ 2 := by
    have hout := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin k)))
      (f := fun i => ∑ j, b i j)
    have hin (i : Fin k) := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin k)))
      (f := fun j => b i j)
    simp only [Finset.card_univ, Fintype.card_fin] at hout hin
    calc (∑ i, ∑ j, b i j) ^ 2 ≤ (k : ℝ) * ∑ i, (∑ j, b i j) ^ 2 := hout
      _ ≤ (k : ℝ) * ∑ i, (k : ℝ) * ∑ j, b i j ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hin i) (Nat.cast_nonneg k)
      _ = (k : ℝ) ^ 2 * ∑ i, ∑ j, b i j ^ 2 := by
        rw [← Finset.mul_sum]
        ring
  have hsq (i j : Fin k) : b i j ^ 2 ≤
      2 * |G i j - (1 : Matrix (Fin k) (Fin k) ℝ) i j| ^ 2 +
        2 * |G i j - (1 : Matrix (Fin k) (Fin k) ℝ) i j| ^ (2 * k + 2) := by
    set a := |G i j - (1 : Matrix (Fin k) (Fin k) ℝ) i j|
    have hpow : a ^ (2 * k + 2) = (a ^ (k + 1)) ^ 2 := by rw [← pow_mul]; ring_nf
    rw [hpow, hb]
    nlinarith only [sq_nonneg (a - a ^ (k + 1))]
  have hsum : ∑ i, ∑ j, b i j ^ 2 ≤ ∑ i, ∑ j,
      (2 * |G i j - (1 : Matrix (Fin k) (Fin k) ℝ) i j| ^ 2 +
        2 * |G i j - (1 : Matrix (Fin k) (Fin k) ℝ) i j| ^ (2 * k + 2)) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hsq i j
  calc (Real.sqrt G.det - 1) ^ 2 ≤ c ^ 2 * (∑ i, ∑ j, b i j) ^ 2 := h2
    _ ≤ c ^ 2 * ((k : ℝ) ^ 2 * ∑ i, ∑ j, b i j ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg c)
    _ ≤ c ^ 2 * ((k : ℝ) ^ 2 * ∑ i, ∑ j,
        (2 * |G i j - (1 : Matrix (Fin k) (Fin k) ℝ) i j| ^ 2 +
          2 * |G i j - (1 : Matrix (Fin k) (Fin k) ℝ) i j| ^ (2 * k + 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (sq_nonneg _))
          (sq_nonneg c)
    _ = _ := by ring

/-- **`L²` Jacobian error of a strong splitting map.** At every time of the `ε`-band, with
`2k + 2 ≤ ε⁻¹`, `∫ (|ω_k| - 1)² dν ≤ 4 c_k² k⁴ √(9δ/ε) 3^{1/ε}`. It is uniform in the source,
pole, radius and time; its right side tends to zero with `δ`. -/
theorem IsStrongSplittingMap.integral_scalarStoppingGramJacobian_error_sq_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r t : ℝ} {p : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r p y)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo (splittingStart T δ r) T ⊆ J.regular)
    (hcarrier : Icc (splittingStart T δ r) (splittingEnd T δ r) ⊆ J.carrier)
    (hδ : 0 < δ) (hε : ε ∈ Ioo (0 : ℝ) 1) (hsmall : δ ≤ ε ^ 2 / 32)
    (hk : (2 * k + 2 : ℝ) ≤ ε⁻¹) (hr : 0 < r)
    (ht : t ∈ Icc (splittingStart T ε r) (splittingEnd T ε r)) :
    (∫ x, (scalarStoppingGramJacobian S.base.metric y t x - 1) ^ 2
      ∂conjugateKernelMeasure S.base.metric K T p t) ≤
      4 * detPerturbationConstant k ^ 2 * (k : ℝ) ^ 4 *
        (Real.sqrt (9 * δ / ε) * (3 : ℝ) ^ ε⁻¹) := by
  have hε1 : ε < 1 := hε.2
  have hεsq : ε ^ 2 ≤ ε := by
    nlinarith only [mul_nonneg hε.1.le (sub_nonneg.mpr hε1.le)]
  have hδε : δ ≤ ε := by linarith only [hsmall, hεsq, hε.1]
  have hδ1 : δ < 1 := hδε.trans_lt hε1
  have hsub : Icc (splittingStart T ε r) (splittingEnd T ε r) ⊆
      Icc (splittingStart T δ r) (splittingEnd T δ r) :=
    Icc_subset_Icc (sub_le_sub_left (mul_le_mul_of_nonneg_right
      (inv_anti₀ hδ hδε) (sq_nonneg r)) T)
      (sub_le_sub_left (mul_le_mul_of_nonneg_right hδε (sq_nonneg r)) T)
  have htδ := hsub ht
  have hord := splitting_time_order (T := T) hδ hδ1 hr
  have htT := htδ.2.trans_lt hord.2
  let g := S.base.metric t
  let ν := conjugateKernelMeasure S.base.metric K T p t
  let Er := Real.sqrt (9 * δ / ε) * (3 : ℝ) ^ ε⁻¹
  let c := detPerturbationConstant k
  let _ : IsProbabilityMeasure ν := hK.isProbabilityMeasure_conjugate
    (ha.trans htδ.1) htT.le hTb p
  have hmetric := hg.contMDiffOn.mono (prod_mono
    (show Icc (splittingStart T δ r) (splittingEnd T δ r) ⊆ Icc a b from
      fun u hu => ⟨ha.trans hu.1, (hu.2.trans hord.2.le).trans hTb⟩) Subset.rfl)
  have hpair (i j : Fin k) : Continuous (fun x => g.inner x
      (gradientFun g (y i t) x) (gradientFun g (y j t) x)) := by
    have hh := (gradient_pairing_contMDiffOn_family S.base.metric hmetric
      (y i) (y j) (hy.smooth i) (hy.smooth j)).continuousOn
    exact hh.comp_continuous (continuous_const.prodMk continuous_id)
      (fun x => ⟨htδ, mem_univ x⟩)
  let A : Fin k → Fin k → M → ℝ := fun i j x => |g.inner x
    (gradientFun g (y i t) x) (gradientFun g (y j t) x) - (1 : Matrix (Fin k) (Fin k) ℝ) i j|
  have hA (i j : Fin k) : Continuous (A i j) := ((hpair i j).sub continuous_const).abs
  have hint (i j : Fin k) (m : ℕ) : Integrable (fun x => A i j x ^ m) ν :=
    ((hA i j).pow m).integrable_of_hasCompactSupport (μ := ν)
      (HasCompactSupport.of_compactSpace _)
  have hbound (i j : Fin k) (m : ℕ) (hm1 : 1 ≤ m) (hm : (m : ℝ) ≤ ε⁻¹) :
      (∫ x, A i j x ^ m ∂ν) ≤ Er := by
    have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have h := hy.gram_rpow_integral_le_on_epsilon_band hS hK hg ha hTb hflow hcarrier
      hδ hε hsmall hr ht ⟨hm1', hm⟩ i j
    simpa only [A, g, ν, Er, Matrix.one_apply, Real.rpow_natCast] using h
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hterm (i j : Fin k) :
      (∫ x, (2 * A i j x ^ 2 + 2 * A i j x ^ (2 * k + 2)) ∂ν) ≤ 4 * Er := by
    rw [integral_add ((hint i j 2).const_mul 2) ((hint i j _).const_mul 2),
      integral_const_mul, integral_const_mul]
    have h2 := hbound i j 2 (by norm_num) (by push_cast; linarith only [hk, hk0])
    have h3 := hbound i j (2 * k + 2) (by omega) (by push_cast; exact hk)
    linarith only [h2, h3]
  have hiT (i j : Fin k) : Integrable (fun x => 2 * A i j x ^ 2 + 2 * A i j x ^ (2 * k + 2)) ν :=
    ((hint i j 2).const_mul 2).add ((hint i j _).const_mul 2)
  have hiRow (i : Fin k) : Integrable
      (fun x => ∑ j, (2 * A i j x ^ 2 + 2 * A i j x ^ (2 * k + 2))) ν :=
    integrable_finsetSum _ fun j _ => hiT i j
  have hiSum : Integrable
      (fun x => ∑ i, ∑ j, (2 * A i j x ^ 2 + 2 * A i j x ^ (2 * k + 2))) ν :=
    integrable_finsetSum _ fun i _ => hiRow i
  have hSum : (∫ x, ∑ i, ∑ j, (2 * A i j x ^ 2 + 2 * A i j x ^ (2 * k + 2)) ∂ν) ≤
      (k : ℝ) * ((k : ℝ) * (4 * Er)) := by
    rw [integral_finsetSum _ fun i _ => hiRow i]
    have hrow (i : Fin k) :
        (∫ x, ∑ j, (2 * A i j x ^ 2 + 2 * A i j x ^ (2 * k + 2)) ∂ν) ≤ (k : ℝ) * (4 * Er) := by
      rw [integral_finsetSum _ fun j _ => hiT i j]
      have hh := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k))) fun j _ => hterm i j
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hh
    have hh := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k))) fun i _ => hrow i
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hh
  have hU : Continuous (fun x => scalarStoppingGramJacobian S.base.metric y t x) :=
    Real.continuous_sqrt.comp
      (continuous_pi fun i => continuous_pi fun j => hpair i j).matrix_det
  have hiU : Integrable (fun x => (scalarStoppingGramJacobian S.base.metric y t x - 1) ^ 2) ν :=
    ((hU.sub continuous_const).pow 2).integrable_of_hasCompactSupport (μ := ν)
      (HasCompactSupport.of_compactSpace _)
  have hpoint (x : M) : (scalarStoppingGramJacobian S.base.metric y t x - 1) ^ 2 ≤
      c ^ 2 * (k : ℝ) ^ 2 * ∑ i, ∑ j, (2 * A i j x ^ 2 + 2 * A i j x ^ (2 * k + 2)) :=
    sqrt_det_sub_one_sq_le_gramErrors _
  have hmono := integral_mono hiU (hiSum.const_mul (c ^ 2 * (k : ℝ) ^ 2)) hpoint
  rw [integral_const_mul] at hmono
  have hc2 : 0 ≤ c ^ 2 * (k : ℝ) ^ 2 := by positivity
  calc _ ≤ _ := hmono
    _ ≤ c ^ 2 * (k : ℝ) ^ 2 * ((k : ℝ) * ((k : ℝ) * (4 * Er))) :=
        mul_le_mul_of_nonneg_left hSum hc2
    _ = _ := by ring

end Band
end RicciFlow.Bamler.Structure

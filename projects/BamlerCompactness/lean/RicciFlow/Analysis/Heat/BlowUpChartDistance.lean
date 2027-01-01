/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.Topology.Order.IntermediateValue
import DifferentialGeometry.Geometry.Metric.Distance.Basic
import DifferentialGeometry.Geometry.Metric.Coordinates.ChartGram

/-!
# A uniform chart comparison for Riemannian distances

Geometric input of the direct second-moment proof of journal Proposition 9.18 (Bamler,
*Compactness theory of the space of super Ricci flows*, Inventiones 2023, `Prop_H_dim_bound`; see
the project notes). For a Riemannian metric
`g` on a manifold `M` and the extended chart `e = extChartAt I p`, a linear map `L` from the model
space to a normed space and constants `R, κ > 0` with `κ |L (De(y) v)| ≤ |v|_{g(y)}` on the chart
region `{|L (e(y) - e(p))| ≤ R}`, a point at `g`-distance less than `κ (R - |L (e(b) - e(p))|)` from
`b` stays in that region and its distance from `b` is at least `κ |L (e(a) - e(b))|`. This is
Mathlib's proof of `Manifold.setOfPred_riemannianEDist_lt_subset_nhds` with a sharp constant.

The comparison is applied with `L` a linear isometry from the chart Gram form of `g` at `p` onto
Euclidean space, for metrics `g_s` near `g_t` (the Gram matrices converge), so `κ` can be taken
arbitrarily close to `1`.

The file imports no module of `DifferentialGeometry` that installs a global norm on tangent spaces,
so the norm on `TangentSpace I y` in `riemannianEDistOf` is the one of the Riemannian metric.

## Main results

- `RicciFlow.Analysis.Heat.BlowUp.exists_continuousLinearEquiv_inner_eq`: a positive definite
  symmetric bilinear form on a finite-dimensional space is the pullback of the Euclidean inner
  product by a continuous linear equivalence.
- `chartGramForm`, `inner_eq_chartGramForm`: the frame expansion
  `g(y)(v, v) = Σ_{ij} G_{ij}(y) c_i c_j`, `c = De(y) v` in the chart basis.
- `exists_chartIsometry`: the isometry `L` from the chart Gram form at the centre.
- `eventually_sq_mul_le_chartGramForm`: Gram forms near a positive definite one dominate
  `κ² |L ·|²`.
- `riemannianEDistOf_chart_escape`: the distance comparison.
-/

open Set Filter MeasureTheory Topology Manifold Bundle
open DifferentialGeometry DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff ENNReal RealInnerProductSpace

noncomputable section

namespace RicciFlow.Analysis.Heat.BlowUp

section LinearAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Euclidean coordinates for a positive definite form.** A positive definite symmetric bilinear
form `β` on a finite-dimensional real normed space is `⟪L u, L w⟫` for a continuous linear
equivalence `L` onto Euclidean space (normalize an orthogonal basis of `β`). -/
theorem exists_continuousLinearEquiv_inner_eq (β : LinearMap.BilinForm ℝ E)
    (hsymm : ∀ u w, β u w = β w u) (hpos : ∀ w, w ≠ 0 → 0 < β w w) :
    ∃ L : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ∀ u w, ⟪L u, L w⟫ = β u w := by
  have : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis (B := β)
    (LinearMap.isSymm_def.2 fun x y => by simpa using hsymm x y)
  set d : Fin (Module.finrank ℝ E) → ℝ := fun i => β (v i) (v i)
  have hd (i : Fin (Module.finrank ℝ E)) : 0 < d i := hpos _ (v.ne_zero i)
  -- the linear map `w ↦ (√dᵢ · vᵢ*(w))ᵢ`
  let ℓ : E →ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    (EuclideanSpace.equiv (Fin (Module.finrank ℝ E)) ℝ).symm.toLinearEquiv.toLinearMap ∘ₗ
      (LinearMap.pi fun i => Real.sqrt (d i) • v.coord i)
  have hℓ (w : E) (i : Fin (Module.finrank ℝ E)) : ℓ w i = Real.sqrt (d i) * v.repr w i := by
    simp [ℓ]
  have hβ (u w : E) : β u w = ∑ i, d i * v.repr u i * v.repr w i := by
    conv_lhs => rw [← v.sum_repr u, ← v.sum_repr w]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp only [d]; ring
    · intro j _ hji
      rw [show β (v j) (v i) = 0 from hv hji]
      ring
    · simp
  have hinner (u w : E) : ⟪ℓ u, ℓ w⟫ = β u w := by
    rw [hβ, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hℓ, hℓ, RCLike.inner_apply, conj_trivial]
    have h := Real.mul_self_sqrt (hd i).le
    calc Real.sqrt (d i) * v.repr w i * (Real.sqrt (d i) * v.repr u i)
        = (Real.sqrt (d i) * Real.sqrt (d i)) * v.repr u i * v.repr w i := by ring
      _ = d i * v.repr u i * v.repr w i := by rw [h]
  have hinj : Function.Injective ℓ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    by_contra hne
    have h := hinner w w
    rw [hw, inner_zero_left] at h
    exact (hpos w hne).ne h
  let L₀ : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    LinearMap.linearEquivOfInjective ℓ hinj (by simp)
  exact ⟨L₀.toContinuousLinearEquiv, fun u w => hinner u w⟩

end LinearAlgebra

section Frame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **The chart Gram form** of `g` at `y` in the chart at `p`: the bilinear form on the model space
with matrix `chartGramMatrix g p y` in the chart basis `chartModelBasis E`. -/
def chartGramForm (g : SmoothRiemannianMetric I M) (p y : M) : LinearMap.BilinForm ℝ E :=
  Matrix.toBilin (chartModelBasis E) (chartGramMatrix g p y)

/-- The chart Gram form in coordinates. -/
theorem chartGramForm_apply (g : SmoothRiemannianMetric I M) (p y : M) (u w : E) :
    chartGramForm g p y u w = ∑ i, ∑ j, (chartModelBasis E).repr u i * chartGramMatrix g p y i j *
      (chartModelBasis E).repr w j :=
  Matrix.toBilin_apply _ _ _ _

/-- The chart Gram form evaluated on the chart basis is the chart Gram matrix. -/
theorem chartGramForm_basis (g : SmoothRiemannianMetric I M) (p y : M) (i j) :
    chartGramForm g p y (chartModelBasis E i) (chartModelBasis E j) =
      chartGramMatrix g p y i j := by
  classical
  rw [chartGramForm_apply]
  simp only [Module.Basis.repr_self, Finsupp.single_apply]
  rw [Finset.sum_eq_single i (fun k _ hk => by simp [Ne.symm hk]) (by simp),
    Finset.sum_eq_single j (fun k _ hk => by simp [Ne.symm hk]) (by simp)]
  simp

/-- **The frame expansion.** For `y` in the chart domain at `p` and a tangent vector `v` at `y`,
`g(y)(v, v)` is the chart Gram form at `y` of `De(y) v`, `e = extChartAt I p`. -/
theorem inner_eq_chartGramForm (g : SmoothRiemannianMetric I M) (p : M) {y : M}
    (hy : y ∈ (chartAt H p).source) (v : TangentSpace I y) :
    g.inner y v v = chartGramForm g p y (mfderiv I 𝓘(ℝ, E) (extChartAt I p) y v)
      (mfderiv I 𝓘(ℝ, E) (extChartAt I p) y v) := by
  have hb : y ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
    rwa [trivializationAt_baseSet_eq_chartAt_source]
  set w : E := mfderiv I 𝓘(ℝ, E) (extChartAt I p) y v
  set c : Fin (Module.finrank ℝ E) → ℝ := fun i => (chartModelBasis E).repr w i
  have hv : v = ∑ i, c i • chartBasisVecFiber (I := I) p i y := by
    have h1 := (trivializationAt E (TangentSpace I) p).symmL_continuousLinearMapAt (R := ℝ) hb v
    rw [TangentBundle.continuousLinearMapAt_trivializationAt hy] at h1
    rw [← h1]
    change (trivializationAt E (TangentSpace I) p).symmL ℝ y w = _
    conv_lhs => rw [← (chartModelBasis E).sum_repr w]
    rw [map_sum]
    simp only [map_smul, chartBasisVecFiber, c]
  have h := chartGramMatrix_dotProduct_mulVec (I := I) g p y c
  rw [← hv] at h
  rw [← h, chartGramForm_apply]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum, c]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **The isometry at the centre.** The chart Gram form of `g` at the centre `p` of the chart is
`⟪L u, L w⟫` for a continuous linear equivalence `L` onto Euclidean space. -/
theorem exists_chartIsometry (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ L : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
      ∀ u w, ⟪L u, L w⟫ = chartGramForm g p p u w := by
  have hb : p ∈ (trivializationAt E (TangentSpace I) p).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt' p
  have hG := chartGramMatrix_posDef (I := I) g p hb
  refine exists_continuousLinearEquiv_inner_eq _ (fun u w => ?_) (fun w hw => ?_)
  · rw [chartGramForm_apply, chartGramForm_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have h := (chartGramMatrix_isHermitian (I := I) g p p).apply i j
    simp only [star_trivial] at h
    rw [h]
    ring
  · set c : Fin (Module.finrank ℝ E) → ℝ := fun i => (chartModelBasis E).repr w i
    have hc : c ≠ 0 := by
      intro h0
      apply hw
      rw [← (chartModelBasis E).sum_repr w]
      exact Finset.sum_eq_zero fun i _ => by
        rw [show (chartModelBasis E).repr w i = c i from rfl, h0, Pi.zero_apply, zero_smul]
    have h := hG.dotProduct_mulVec_pos hc
    rw [chartGramForm_apply]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum] at h
    refine h.trans_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    simp only [c]
    ring

end Frame

section Comparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Nearby Gram forms dominate `κ² |L ·|²`.** Let `G x` be matrices converging entrywise to
`G₀` along a filter, and `L` a continuous linear equivalence with `|L w|²` equal to the form of
`G₀` in a basis `b`. Then for every `0 ≤ κ < 1`, eventually the form of `G x` is at least
`κ² |L w|²` for all `w`. -/
theorem eventually_sq_mul_le_toBilin {d : ℕ} (b : Module.Basis (Fin d) ℝ E) {X : Type*}
    {l : Filter X} {G : X → Matrix (Fin d) (Fin d) ℝ} {G₀ : Matrix (Fin d) (Fin d) ℝ}
    (hG : ∀ i j, Tendsto (fun x => G x i j) l (𝓝 (G₀ i j))) (L : E ≃L[ℝ] F)
    (hL : ∀ w, ‖L w‖ ^ 2 = Matrix.toBilin b G₀ w w) {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ < 1) :
    ∀ᶠ x in l, ∀ w, κ ^ 2 * ‖L w‖ ^ 2 ≤ Matrix.toBilin b (G x) w w := by
  set C₁ : ℝ := ∑ i, ‖LinearMap.toContinuousLinearMap (b.coord i)‖
  set CL : ℝ := ‖(L.symm : F →L[ℝ] E)‖
  have hC₁ : 0 ≤ C₁ := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hCL : 0 ≤ CL := norm_nonneg _
  set K : ℝ := (C₁ * CL) ^ 2 + 1
  have hK : 0 < K := by positivity
  set ε : ℝ := (1 - κ ^ 2) / K
  have hε : 0 < ε := div_pos (by nlinarith) hK
  have hev : ∀ᶠ x in l, ∀ i j, |G x i j - G₀ i j| < ε := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    have := (hG i j).eventually (Metric.ball_mem_nhds _ hε)
    filter_upwards [this] with x hx
    simpa [Real.dist_eq] using hx
  filter_upwards [hev] with x hx w
  set c : Fin d → ℝ := fun i => b.repr w i
  have hci (i : Fin d) : |c i| ≤ ‖LinearMap.toContinuousLinearMap (b.coord i)‖ * ‖w‖ := by
    have := (LinearMap.toContinuousLinearMap (b.coord i)).le_opNorm w
    simpa [c, Real.norm_eq_abs] using this
  have hsum : ∑ i, |c i| ≤ C₁ * ‖w‖ := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => hci i
  have hw : ‖w‖ ≤ CL * ‖L w‖ := by
    have := (L.symm : F →L[ℝ] E).le_opNorm (L w)
    simpa using this
  have hdiff : |Matrix.toBilin b (G x) w w - Matrix.toBilin b G₀ w w| ≤ ε * (∑ i, |c i|) ^ 2 := by
    rw [Matrix.toBilin_apply, Matrix.toBilin_apply, ← Finset.sum_sub_distrib]
    calc |∑ i, (∑ j, c i * G x i j * c j - ∑ j, c i * G₀ i j * c j)|
        ≤ ∑ i, |∑ j, c i * G x i j * c j - ∑ j, c i * G₀ i j * c j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, ε * (|c i| * |c j|) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [show c i * G x i j * c j - c i * G₀ i j * c j = (G x i j - G₀ i j) * (c i * c j)
            by ring, abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_right (hx i j).le (by positivity)
      _ = ε * (∑ i, |c i|) ^ 2 := by
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
  have hsq : (∑ i, |c i|) ^ 2 ≤ (C₁ * CL) ^ 2 * ‖L w‖ ^ 2 := by
    have h0 : 0 ≤ ∑ i, |c i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    have : ∑ i, |c i| ≤ C₁ * CL * ‖L w‖ := by
      calc ∑ i, |c i| ≤ C₁ * ‖w‖ := hsum
        _ ≤ C₁ * (CL * ‖L w‖) := mul_le_mul_of_nonneg_left hw hC₁
        _ = C₁ * CL * ‖L w‖ := by ring
    calc (∑ i, |c i|) ^ 2 ≤ (C₁ * CL * ‖L w‖) ^ 2 := pow_le_pow_left₀ h0 this 2
      _ = (C₁ * CL) ^ 2 * ‖L w‖ ^ 2 := by ring
  have hεK : ε * ((C₁ * CL) ^ 2 * ‖L w‖ ^ 2) ≤ (1 - κ ^ 2) * ‖L w‖ ^ 2 := by
    have h1 : ε * (C₁ * CL) ^ 2 ≤ 1 - κ ^ 2 := by
      have : ε * K = 1 - κ ^ 2 := div_mul_cancel₀ _ hK.ne'
      nlinarith [sq_nonneg (C₁ * CL)]
    nlinarith [sq_nonneg ‖L w‖]
  have := abs_le.1 hdiff
  rw [← hL] at this
  nlinarith [mul_le_mul_of_nonneg_left hsq hε.le]

end Comparison

section Escape

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Chart length comparison along a path.** With a Riemannian structure on `M`, if a `C¹` path
`γ` stays on `[0, t₁]` in the chart region at `p` where `κ |L (De(y) v)| ≤ |v|`, then
`|L e(γ t₁) - L e(γ 0)|` is at most `κ⁻¹` times the length of `γ` on `[0, t₁]`. -/
theorem enorm_chart_sub_le_pathELength [RiemannianBundle (fun x : M => TangentSpace I x)]
    (p : M) (L : E →L[ℝ] F) {κ : ℝ} (hκ : 0 < κ) {S : Set M} (hS : S ⊆ (extChartAt I p).source)
    (hG : ∀ y ∈ S, ∀ v : TangentSpace I y,
      κ * ‖L (mfderiv I 𝓘(ℝ, E) (extChartAt I p) y v)‖ ≤ ‖v‖)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ) {t₁ : ℝ} (ht₁ : 0 ≤ t₁)
    (hγS : ∀ t ∈ Icc 0 t₁, γ t ∈ S) :
    ‖L (extChartAt I p (γ t₁)) - L (extChartAt I p (γ 0))‖ₑ ≤
      ENNReal.ofReal κ⁻¹ * pathELength I γ 0 t₁ := by
  rcases ht₁.eq_or_lt with rfl | ht₁'
  · simp
  have hsrc : ∀ t ∈ Icc 0 t₁, γ t ∈ (chartAt H p).source := fun t ht => by
    have h := hS (hγS t ht)
    rwa [extChartAt_source] at h
  set e := extChartAt I p
  have hC : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 (e ∘ γ) (Icc 0 t₁) :=
    contMDiffOn_extChartAt.comp (I' := I) (t := (chartAt H p).source) hγ.contMDiffOn
      (fun t ht => hsrc t ht)
  have hCd : ContDiffOn ℝ 1 (e ∘ γ) (Icc 0 t₁) := by rwa [← contMDiffOn_iff_contDiffOn]
  have hLd : ContDiffOn ℝ 1 (L ∘ (e ∘ γ)) (Icc 0 t₁) := L.contDiff.comp_contDiffOn hCd
  have hκ' : 0 ≤ κ⁻¹ := inv_nonneg.2 hκ.le
  calc ‖L (e (γ t₁)) - L (e (γ 0))‖ₑ = ‖(L ∘ (e ∘ γ)) t₁ - (L ∘ (e ∘ γ)) 0‖ₑ := rfl
    _ ≤ ∫⁻ t in Icc 0 t₁, ‖derivWithin (L ∘ (e ∘ γ)) (Icc 0 t₁) t‖ₑ :=
        enorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc hLd ht₁
    _ ≤ ∫⁻ t in Icc 0 t₁, ENNReal.ofReal κ⁻¹ * ‖mfderiv[Icc 0 t₁] γ t 1‖ₑ := by
        refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
        have hU : UniqueDiffWithinAt ℝ (Icc 0 t₁) t := uniqueDiffOn_Icc ht₁' t ht
        have hdw : derivWithin (L ∘ (e ∘ γ)) (Icc 0 t₁) t =
            L (derivWithin (e ∘ γ) (Icc 0 t₁) t) := by
          have hd := ((hCd t ht).differentiableWithinAt (by simp)).hasDerivWithinAt
          exact (L.hasFDerivAt.comp_hasDerivWithinAt t hd).derivWithin hU
        have hmf : derivWithin (e ∘ γ) (Icc 0 t₁) t =
            mfderiv I 𝓘(ℝ, E) e (γ t) (mfderiv[Icc 0 t₁] γ t 1) := by
          have h1 : mfderiv[Icc 0 t₁] (e ∘ γ) t =
              (mfderiv I 𝓘(ℝ, E) e (γ t)).comp (mfderiv[Icc 0 t₁] γ t) := by
            apply mfderiv_comp_mfderivWithin
            · exact mdifferentiableAt_extChartAt (hsrc t ht)
            · exact (hγ.mdifferentiable one_ne_zero).mdifferentiableAt.mdifferentiableWithinAt
            · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
              exact hU
          have h2 : mfderiv[Icc 0 t₁] (e ∘ γ) t 1 =
              mfderiv I 𝓘(ℝ, E) e (γ t) (mfderiv[Icc 0 t₁] γ t 1) := congr($h1 1)
          rw [← h2]
          simp only [← fderivWithin_derivWithin, mfderivWithin_eq_fderivWithin]
          rfl
        rw [hdw, hmf]
        have hv := hG (γ t) (hγS t ht) (mfderiv[Icc 0 t₁] γ t 1)
        have hle : ‖L (mfderiv I 𝓘(ℝ, E) e (γ t) (mfderiv[Icc 0 t₁] γ t 1))‖ ≤
            κ⁻¹ * ‖mfderiv[Icc 0 t₁] γ t 1‖ := by
          rw [le_inv_mul_iff₀ hκ]
          exact hv
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hκ']
        exact ENNReal.ofReal_le_ofReal hle
    _ = ENNReal.ofReal κ⁻¹ * pathELength I γ 0 t₁ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          pathELength_eq_lintegral_mfderivWithin_Icc]

/-- **The uniform chart distance comparison.** Let `e = extChartAt I p`, `L` a continuous linear
equivalence from the model space, and `R, κ > 0` such that the region `|L (z - e(p))| ≤ R` of the
model space lies in the chart target and `κ² |L (De(y) v)|² ≤ g(y)(v, v)` on the corresponding
region of `M`. If `d_g(b, a) < κ (R - |L (e(b) - e(p))|)` for some `b` in the chart domain, then
`a` lies in the chart domain with `|L (e(a) - e(p))| < R`, and
`κ |L (e(a) - e(b))| ≤ d_g(b, a)`. -/
theorem riemannianEDistOf_chart_escape [T2Space M] [FiniteDimensional ℝ E]
    (g : SmoothRiemannianMetric I M) (p : M) (L : E ≃L[ℝ] F) {R κ : ℝ} (hκ : 0 < κ)
    (hZ : ∀ z, ‖L (z - extChartAt I p p)‖ ≤ R → z ∈ (extChartAt I p).target)
    (hG : ∀ y ∈ (extChartAt I p).source, ‖L (extChartAt I p y - extChartAt I p p)‖ ≤ R →
      ∀ v : TangentSpace I y,
        κ ^ 2 * ‖L (mfderiv I 𝓘(ℝ, E) (extChartAt I p) y v)‖ ^ 2 ≤ g.inner y v v)
    {a b : M} (hb : b ∈ (extChartAt I p).source)
    (hd : riemannianEDistOf g b a <
      ENNReal.ofReal (κ * (R - ‖L (extChartAt I p b - extChartAt I p p)‖))) :
    a ∈ (extChartAt I p).source ∧ ‖L (extChartAt I p a - extChartAt I p p)‖ < R ∧
      ENNReal.ofReal (κ * ‖L (extChartAt I p a - extChartAt I p b)‖) ≤
        riemannianEDistOf g b a := by
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  set e := extChartAt I p with he
  set rb := ‖L (e b - e p)‖ with hrb
  have hpos : 0 < κ * (R - rb) := ENNReal.ofReal_pos.1 (zero_le.trans_lt hd)
  have hnorm (y : M) (v : TangentSpace I y) : ‖v‖ = Real.sqrt (g.inner y v v) := by
    rw [norm_eq_sqrt_real_inner]
    rfl
  set S : Set M := {y | y ∈ e.source ∧ ‖L (e y - e p)‖ ≤ R}
  have hG' : ∀ y ∈ S, ∀ v : TangentSpace I y,
      κ * ‖(L : E →L[ℝ] F) (mfderiv I 𝓘(ℝ, E) e y v)‖ ≤ ‖v‖ := by
    rintro y ⟨hy, hyR⟩ v
    rw [hnorm]
    refine Real.le_sqrt_of_sq_le ?_
    have := hG y hy hyR v
    calc (κ * ‖(L : E →L[ℝ] F) (mfderiv I 𝓘(ℝ, E) e y v)‖) ^ 2 =
        κ ^ 2 * ‖L (mfderiv I 𝓘(ℝ, E) e y v)‖ ^ 2 := by simp [mul_pow]
      _ ≤ g.inner y v v := this
  have key : ∀ r : ℝ≥0∞, riemannianEDistOf g b a < r → r ≤ ENNReal.ofReal (κ * (R - rb)) →
      a ∈ e.source ∧ ‖L (e a - e p)‖ < R ∧ ENNReal.ofReal (κ * ‖L (e a - e b)‖) < r := by
    intro r hr hrR
    have hr' : Manifold.riemannianEDist I b a < r := hr
    obtain ⟨γ, hγ0, hγ1, hγs, hγl, -, -⟩ :=
      Manifold.exists_lt_locally_constant_of_riemannianEDist_lt hr' zero_lt_one
    have hrtop : r ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hrR
    set ρ := κ⁻¹ * r.toReal with hρdef
    have hρ : ρ ≤ R - rb := by
      have h1 : r.toReal ≤ κ * (R - rb) := ENNReal.toReal_le_of_le_ofReal hpos.le hrR
      rw [hρdef, inv_mul_le_iff₀ hκ]
      exact h1
    set R₁ := rb + ρ with hR₁def
    have hR₁ : R₁ ≤ R := by rw [hR₁def]; linarith
    set Z : Set E := {z | ‖L (z - e p)‖ ≤ R₁}
    have hZt : Z ⊆ e.target := fun z hz => hZ z (le_trans hz hR₁)
    have hZc : IsCompact Z := by
      refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
      · exact isClosed_le (continuous_norm.comp (L.continuous.comp
          (continuous_id.sub continuous_const))) continuous_const
      · refine (Metric.isBounded_closedBall (x := e p) (r := ‖(L.symm : F →L[ℝ] E)‖ * R₁)).subset
          fun z hz => ?_
        rw [Metric.mem_closedBall, dist_eq_norm]
        calc ‖z - e p‖ = ‖(L.symm : F →L[ℝ] E) (L (z - e p))‖ := by simp
          _ ≤ ‖(L.symm : F →L[ℝ] E)‖ * ‖L (z - e p)‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ ‖(L.symm : F →L[ℝ] E)‖ * R₁ := mul_le_mul_of_nonneg_left hz (norm_nonneg _)
    set u := e.symm '' Z
    have hu : IsClosed u :=
      (hZc.image_of_continuousOn ((continuousOn_extChartAt_symm p).mono hZt)).isClosed
    have hu_mem : ∀ y ∈ u, y ∈ e.source ∧ ‖L (e y - e p)‖ ≤ R₁ := by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨e.map_target (hZt hz), by rw [e.right_inv (hZt hz)]; exact hz⟩
    have huS : u ⊆ S := fun y hy => ⟨(hu_mem y hy).1, (hu_mem y hy).2.trans hR₁⟩
    have hest : ∀ t₁ ∈ Icc (0 : ℝ) 1, Icc 0 t₁ ⊆ γ ⁻¹' u →
        ‖L (e (γ t₁) - e p)‖ < R₁ ∧ ‖L (e (γ t₁) - e b)‖ < ρ := by
      intro t₁ ht₁ hsub
      have h := enorm_chart_sub_le_pathELength p (L : E →L[ℝ] F) hκ (S := S)
        (fun y hy => hy.1) hG' hγs ht₁.1 (fun t ht => huS (hsub ht))
      have hlen : pathELength I γ 0 t₁ < r :=
        (pathELength_mono le_rfl ht₁.2).trans_lt hγl
      have h2 : ‖L (e (γ t₁)) - L (e (γ 0))‖ₑ < ENNReal.ofReal ρ := by
        refine h.trans_lt ?_
        rw [hρdef, ENNReal.ofReal_mul (inv_nonneg.2 hκ.le), ENNReal.ofReal_toReal hrtop]
        exact (ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_pos.2 (inv_pos.2 hκ)).ne'
          ENNReal.ofReal_ne_top).2 hlen
      rw [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg _), hγ0,
        ← map_sub] at h2
      refine ⟨?_, h2⟩
      calc ‖L (e (γ t₁) - e p)‖ = ‖L (e (γ t₁) - e b) + L (e b - e p)‖ := by
            rw [← map_add, sub_add_sub_cancel]
        _ ≤ ‖L (e (γ t₁) - e b)‖ + ‖L (e b - e p)‖ := norm_add_le _ _
        _ < ρ + rb := by linarith
        _ = R₁ := by rw [hR₁def]; ring
    have hall : Icc (0 : ℝ) 1 ⊆ γ ⁻¹' u := by
      have hclosed : IsClosed (γ ⁻¹' u ∩ Icc 0 1) :=
        (hu.preimage hγs.continuous).inter isClosed_Icc
      have h0 : (0 : ℝ) ∈ γ ⁻¹' u := by
        change γ 0 ∈ u
        rw [hγ0]
        refine ⟨e b, ?_, e.left_inv hb⟩
        change ‖L (e b - e p)‖ ≤ R₁
        rw [hR₁def]
        have : 0 ≤ ρ := mul_nonneg (inv_nonneg.2 hκ.le) ENNReal.toReal_nonneg
        linarith
      refine hclosed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset h0 fun t₁ ht₁ hsub => ?_
      obtain ⟨hlt, -⟩ := hest t₁ (Ico_subset_Icc_self ht₁) hsub
      have hsrc : γ t₁ ∈ e.source := (hu_mem _ (hsub ⟨ht₁.1, le_rfl⟩)).1
      have hv : IsOpen (e.source ∩ e ⁻¹' {z | ‖L (z - e p)‖ < R₁}) :=
        isOpen_extChartAt_preimage' p (isOpen_lt (continuous_norm.comp (L.continuous.comp
          (continuous_id.sub continuous_const))) continuous_const)
      have hvu : e.source ∩ e ⁻¹' {z | ‖L (z - e p)‖ < R₁} ⊆ u :=
        fun y hy => ⟨e y, le_of_lt (show ‖L (e y - e p)‖ < R₁ from hy.2), e.left_inv hy.1⟩
      have hnhds : γ ⁻¹' (e.source ∩ e ⁻¹' {z | ‖L (z - e p)‖ < R₁}) ∈ 𝓝 t₁ :=
        hγs.continuous.continuousAt.preimage_mem_nhds (hv.mem_nhds ⟨hsrc, hlt⟩)
      exact mem_nhdsWithin_of_mem_nhds (Filter.mem_of_superset hnhds (preimage_mono hvu))
    have h1 := hest 1 ⟨zero_le_one, le_rfl⟩ hall
    rw [hγ1] at h1
    have ha : a ∈ e.source := by
      have := (hu_mem _ (hall ⟨zero_le_one, le_rfl⟩)).1
      rwa [hγ1] at this
    refine ⟨ha, h1.1.trans_le hR₁, ?_⟩
    have h3 : κ * ‖L (e a - e b)‖ < r.toReal := by
      have := h1.2
      rw [hρdef, lt_inv_mul_iff₀ hκ] at this
      exact this
    calc ENNReal.ofReal (κ * ‖L (e a - e b)‖) < ENNReal.ofReal r.toReal :=
          (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).2 h3
      _ = r := ENNReal.ofReal_toReal hrtop
  obtain ⟨r₀, hr₀, hr₀'⟩ := exists_between hd
  obtain ⟨ha, haR, -⟩ := key r₀ hr₀ hr₀'.le
  refine ⟨ha, haR, ?_⟩
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨r, hr, hr'⟩ := exists_between (lt_min hcon hd)
  obtain ⟨-, -, h⟩ := key r hr ((lt_min_iff.1 hr').2.le)
  exact absurd ((lt_min_iff.1 hr').1) (not_lt.2 h.le)

end Escape

end RicciFlow.Analysis.Heat.BlowUp

end

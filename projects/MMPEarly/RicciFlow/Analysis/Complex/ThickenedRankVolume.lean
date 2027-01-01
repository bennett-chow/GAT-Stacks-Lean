/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.CanonicalRealTangentJ
import RicciFlow.Analysis.Complex.PositiveReal11Metric
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
import Mathlib.LinearAlgebra.Matrix.Rank
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.MetricComparison
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Euclidean

/-!
# Volume of a thickened semipositive form

Real tangent Gram matrices retain the null directions in the original complex
manifold. The determinant expansion follows the pinned complex rank-mass
argument, adapted here to real matrices and physical square-root density.
-/

noncomputable section
open scoped BigOperators Matrix
namespace DifferentialGeometry.ThickenedRankVolume

private def mixedRows {m : ℕ} (A H : Matrix (Fin m) (Fin m) ℝ)
    (s : Finset (Fin m)) : Matrix (Fin m) (Fin m) ℝ :=
  fun i => if i ∈ s then A i else H i

private theorem mixedRows_det_eq_zero {m r : ℕ}
    (A H : Matrix (Fin m) (Fin m) ℝ) (hr : A.rank ≤ r)
    (s : Finset (Fin m)) (hs : r < s.card) : (mixedRows A H s).det = 0 := by
  classical
  by_contra hn
  have hi := Matrix.linearIndependent_rows_of_det_ne_zero hn
  have hi' : LinearIndependent ℝ (fun i : s => A.row i) := by
    simpa [mixedRows, Function.comp_def, Matrix.row] using
      hi.comp (Subtype.val : s → Fin m) Subtype.val_injective
  let N : Submodule ℝ (Fin m → ℝ) := Submodule.span ℝ (Set.range A.row)
  let : FiniteDimensional ℝ N := FiniteDimensional.finiteDimensional_submodule N
  have hh : ∀ i : s, A.row i ∈ N :=
    fun i => Submodule.subset_span (Set.mem_range_self (i : Fin m))
  have hc := (hi'.codRestrict N hh).fintype_card_le_finrank
  have hcard : s.card ≤ A.rank := by
    simpa [Matrix.rank_eq_finrank_span_row, N] using hc
  omega

private theorem det_add_smul_expansion {m : ℕ} (A H : Matrix (Fin m) (Fin m) ℝ)
    (δ : ℝ) :
    (A + δ • H).det = ∑ s : Finset (Fin m), δ ^ (m - s.card) * (mixedRows A H s).det := by
  classical
  change Matrix.detRowAlternating ((fun i => A i) + (fun i => δ • H i)) = _
  rw [AlternatingMap.map_add_univ]
  apply Finset.sum_congr rfl
  intro s _
  have he : s.piecewise (fun i => A i) (fun i => δ • H i) =
      fun i => (if i ∈ s then (1 : ℝ) else δ) • (fun j => mixedRows A H s i j) := by
    funext i j
    by_cases hi : i ∈ s <;> simp [Finset.piecewise, mixedRows, hi]
  rw [he, AlternatingMap.map_smul_univ]
  have hp : (∏ i : Fin m, if i ∈ s then (1 : ℝ) else δ) = δ ^ (m - s.card) := by
    have ht : (fun i : Fin m => if i ∈ s then (1 : ℝ) else δ) =
        fun i => if i ∈ sᶜ then δ else 1 := by
      funext i
      by_cases hi : i ∈ s <;> simp [hi]
    rw [ht, Finset.prod_ite_mem_eq]
    simp [Finset.card_compl]
  rw [hp]
  rfl

private def coefficientBound {m : ℕ} (A H : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  ∑ s : Finset (Fin m), ‖(mixedRows A H s).det‖

private theorem det_add_smul_norm_le {m r : ℕ}
    (A H : Matrix (Fin m) (Fin m) ℝ) (hr : A.rank ≤ r)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ‖(A + (δ : ℝ) • H).det‖ ≤ coefficientBound A H * δ ^ (m-r) := by
  classical
  rw [det_add_smul_expansion]
  calc
    ‖∑ s : Finset (Fin m), (δ : ℝ) ^ (m-s.card) * (mixedRows A H s).det‖ ≤
        ∑ s : Finset (Fin m), ‖(δ : ℝ) ^ (m-s.card) * (mixedRows A H s).det‖ :=
      norm_sum_le _ _
    _ ≤ ∑ s : Finset (Fin m), ‖(mixedRows A H s).det‖ * δ ^ (m-r) := by
      apply Finset.sum_le_sum
      intro s _
      by_cases hs : s.card ≤ r
      · rw [norm_mul, norm_pow, Real.norm_eq_abs, abs_of_pos hδ]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hδ.le hδ1 (Nat.sub_le_sub_left hs m)) (norm_nonneg _)
      · rw [mixedRows_det_eq_zero A H hr s (Nat.lt_of_not_ge hs)]
        simp
    _ = coefficientBound A H * δ ^ (m-r) := by rw [coefficientBound, Finset.sum_mul]

private theorem continuous_coefficientBound (m : ℕ) :
    Continuous (fun p : Matrix (Fin m) (Fin m) ℝ × Matrix (Fin m) (Fin m) ℝ =>
      coefficientBound p.1 p.2) := by
  unfold coefficientBound
  apply continuous_finsetSum
  intro s _
  apply Continuous.norm
  apply Continuous.matrix_det
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  by_cases hi : i ∈ s <;> simp only [mixedRows, hi, ↓reduceIte] <;> fun_prop


private theorem gram_rank_add_null_le {V : Type*} [AddCommGroup V] [Module ℝ V]
    {m : ℕ} (b : Module.Basis (Fin m) ℝ V)
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hB : B.IsSymm) (hpos : ∀ v, 0 ≤ B v v)
    (S : Submodule ℝ V) (hS : ∀ v ∈ S, B v v = 0) :
    (Matrix.of fun i j => B (b i) (b j)).rank + Module.finrank ℝ S ≤ m := by
  classical
  let A : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => B (b i) (b j)
  let f : S →ₗ[ℝ] (Fin m → ℝ) := b.equivFun.toLinearMap.comp S.subtype
  have hf : Function.Injective f := by
    intro x y hxy
    exact Subtype.ext (b.equivFun.injective hxy)
  have hker : LinearMap.range f ≤ LinearMap.ker A.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    apply LinearMap.mem_ker.mpr
    ext i
    have hv : B (v : V) = 0 :=
      (LinearMap.BilinForm.apply_apply_same_eq_zero_iff B hpos hB).mp (hS v v.property)
    change ∑ j, B (b i) (b j) * b.repr (v : V) j = 0
    have he : ∑ j, B (b i) (b j) * b.repr (v : V) j = B (b i) v := by
      calc
        _ = ∑ j, B (b i) (b.repr (v : V) j • b j) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [map_smul, smul_eq_mul, mul_comm]
        _ = B (b i) (∑ j, b.repr (v : V) j • b j) := (map_sum _ _ _).symm
        _ = B (b i) v := congrArg (B (b i)) (b.sum_repr (v : V))
    rw [he, show B (b i) v = B v (b i) from hB.eq _ _, hv]
    rfl
  have hd := Submodule.finrank_mono hker
  rw [LinearMap.finrank_range_of_inj hf] at hd
  have he := A.mulVecLin.finrank_range_add_finrank_ker
  simp only [Module.finrank_pi, Fintype.card_fin] at he
  change A.rank + Module.finrank ℝ S ≤ m
  dsimp only [Matrix.rank]
  omega

private theorem sqrt_det_add_smul_le {m k : ℕ}
    (A H : Matrix (Fin m) (Fin m) ℝ) (hk : 2 * k ≤ m)
    (hr : A.rank ≤ m - 2 * k) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    Real.sqrt (A + δ • H).det ≤ Real.sqrt (coefficientBound A H) * δ ^ k := by
  have hb := det_add_smul_norm_le A H hr hδ hδ1
  have hnonneg : 0 ≤ coefficientBound A H := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hexp : m - (m - 2 * k) = 2 * k := by omega
  rw [hexp] at hb
  calc
    Real.sqrt (A + δ • H).det ≤ Real.sqrt (coefficientBound A H * δ ^ (2 * k)) :=
      Real.sqrt_le_sqrt ((le_abs_self _).trans hb)
    _ = Real.sqrt (coefficientBound A H) * δ ^ k := by
      rw [Real.sqrt_mul hnonneg, mul_comm 2 k, pow_mul, Real.sqrt_sq (pow_nonneg hδ.le k)]

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Integral.Measure

attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

section Geometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

private theorem gramDifference_rank_le
    (q h : SmoothRiemannianMetric I M) (x₀ x : M)
    (hx : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet)
    (hpos : ∀ v, 0 ≤ q.inner x v v - h.inner x v v)
    (k : ℕ) (S : Submodule ℝ (TangentSpace I x))
    (hSdim : 2 * k ≤ Module.finrank ℝ S)
    (hS : ∀ v ∈ S, q.inner x v v - h.inner x v v = 0) :
    (chartGramMatrix q x₀ x - chartGramMatrix h x₀ x).rank ≤
      Module.finrank ℝ E - 2 * k := by
  let b := (trivializationAt E (TangentSpace I) x₀).basisAt
    (chartModelBasis E) hx
  have hb (i : Fin (Module.finrank ℝ E)) : b i = chartBasisVecFiber (I := I) x₀ i x := by
    dsimp only [b, Trivialization.basisAt]
    rw [Module.Basis.map_apply]
    rw [chartBasisVecFiber, Trivialization.symmL_apply _ hx]
    rfl
  let B := (q.inner x - h.inner x).toLinearMap₁₂
  have hsymm : B.IsSymm := ⟨fun v w => by
    change q.inner x v w - h.inner x v w = q.inner x w v - h.inner x w v
    rw [q.symm, h.symm]⟩
  have he := gram_rank_add_null_le b B hsymm hpos S hS
  have hgram : (Matrix.of fun i j => B (b i) (b j)) =
      chartGramMatrix q x₀ x - chartGramMatrix h x₀ x := by
    ext i j
    simp only [Matrix.of_apply, hb, Matrix.sub_apply, chartGramMatrix_apply]
    rfl
  rw [hgram] at he
  omega

private theorem continuousOn_gram (q : SmoothRiemannianMetric I M) (x₀ : M) :
    ContinuousOn (chartGramMatrix q x₀)
      (trivializationAt E (TangentSpace I) x₀).baseSet := by
  apply continuousOn_pi.mpr
  intro i
  apply continuousOn_pi.mpr
  intro j
  exact (chartGramMatrix_entry_contMDiffOn q x₀ i j).continuousOn

private def gramCoefficient (q h : SmoothRiemannianMetric I M) (x₀ x : M) : ℝ :=
  Real.sqrt (coefficientBound (chartGramMatrix q x₀ x - chartGramMatrix h x₀ x)
    (chartGramMatrix h x₀ x))

private theorem continuousOn_gramCoefficient (q h : SmoothRiemannianMetric I M) (x₀ : M) :
    ContinuousOn (gramCoefficient q h x₀)
      (trivializationAt E (TangentSpace I) x₀).baseSet := by
  have hpair := ((continuousOn_gram q x₀).sub (continuousOn_gram h x₀)).prodMk
    (continuousOn_gram h x₀)
  have hc := (continuous_coefficientBound _).comp_continuousOn hpair
  exact Real.continuous_sqrt.comp_continuousOn hc

private theorem compact_ratio_bound {Y : Type*} [TopologicalSpace Y]
    {K : Set Y} (hK : IsCompact K) (f d : Y → ℝ)
    (hf : ContinuousOn f K) (hd : ContinuousOn d K)
    (hpos : ∀ x ∈ K, 0 < d x) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, f x ≤ C * d x := by
  have hc : ContinuousOn (fun x => f x / d x) K :=
    hf.div hd (fun x hx => (hpos x hx).ne')
  obtain ⟨C, hC⟩ := hK.bddAbove_image hc
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro x hx
  apply (div_le_iff₀ (hpos x hx)).mp
  exact (hC ⟨x, hx, rfl⟩).trans (le_max_left _ _)

private theorem exists_chart_density_bound
    (q h : SmoothRiemannianMetric I M) (x₀ : M) {K : Set M}
    (hK : IsCompact K)
    (hKsub : K ⊆ (trivializationAt E (TangentSpace I) x₀).baseSet) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K,
      gramCoefficient q h x₀ x ≤ C * chartDensity h x₀ x :=
  compact_ratio_bound hK _ _ ((continuousOn_gramCoefficient q h x₀).mono hKsub)
    ((chartDensity_contMDiffOn h x₀).continuousOn.mono hKsub)
    (fun _ hx => chartDensity_pos h x₀ (hKsub hx))

variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem exists_uniform_chart_bound (q h : SmoothRiemannianMetric I M)
    {K : Set M} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ x₀ x,
      x ∈ tsupport (chartAtlasPOU I M x₀) → x ∈ K →
      gramCoefficient q h x₀ x ≤ C * chartDensity h x₀ x := by
  classical
  let ρ := chartAtlasPOU I M
  have hb (x₀ : M) : K ∩ tsupport (ρ x₀) ⊆
      (trivializationAt E (TangentSpace I) x₀).baseSet := by
    intro x hx
    exact (chartAtlasPOU_isSubordinate I M) x₀ hx.2
  have he (x₀ : M) := exists_chart_density_bound q h x₀
    (hK.inter_right (isClosed_tsupport _)) (hb x₀)
  choose C hCpos hC using he
  let S : Set M := {x₀ | (tsupport (ρ x₀) ∩ K).Nonempty}
  have hfin : S.Finite := ρ.locallyFinite.closure.finite_nonempty_inter_compact hK
  let D := 1 + ∑ x₀ ∈ hfin.toFinset, C x₀
  have hD : 0 < D := by
    dsimp [D]
    exact add_pos_of_pos_of_nonneg zero_lt_one
      (Finset.sum_nonneg (fun x₀ _ => (hCpos x₀).le))
  refine ⟨D, hD, ?_⟩
  intro x₀ x hx hxK
  have hmem : x₀ ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨x, hx, hxK⟩
  have hCD : C x₀ ≤ D := by
    have hh := Finset.single_le_sum (fun y _ => (hCpos y).le) hmem
    dsimp [D]
    linarith
  exact (hC x₀ x ⟨hxK, hx⟩).trans
    (mul_le_mul_of_nonneg_right hCD (Real.sqrt_nonneg _))

private theorem volume_le_of_density_le
    (h g : SmoothRiemannianMetric I M) {K : Set M} (hK : MeasurableSet K)
    {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ x₀ x, x ∈ tsupport (chartAtlasPOU I M x₀) → x ∈ K →
      chartDensity g x₀ x ≤ C * chartDensity h x₀ x) :
    riemannianVolumeMeasure I M g K ≤ ENNReal.ofReal C * riemannianVolumeMeasure I M h K := by
  classical
  have hm : Measurable (K.indicator (1 : M → ℝ≥0∞)) := measurable_const.indicator hK
  rw [← lintegral_indicator_one hK, ← lintegral_indicator_one hK]
  change (∫⁻ x, K.indicator (1 : M → ℝ≥0∞) x
      ∂riemannianMeasure g (chartAtlasPOU I M)) ≤ _
  rw [riemannianMeasure_lintegral_eq g (chartAtlasPOU I M) hm]
  change _ ≤ ENNReal.ofReal C *
    ∫⁻ x, K.indicator (1 : M → ℝ≥0∞) x ∂riemannianMeasure h (chartAtlasPOU I M)
  rw [riemannianMeasure_lintegral_eq h (chartAtlasPOU I M) hm, ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro x₀
  have hh := chart_setLIntegral_le h g x₀ C hC hK
    (fun x hx hxK => hd x₀ x hx hxK) (measurable_const (a := (1 : ℝ≥0∞)))
  simpa only [← lintegral_indicator hK, indicator_mul_right, Pi.one_def] using hh

private theorem exists_volume_bound_metric_difference
    (q h : SmoothRiemannianMetric I M) (k : ℕ)
    (hk : 2 * k ≤ Module.finrank ℝ E) {K : Set M} (hK : IsCompact K)
    (hpos : ∀ x ∈ K, ∀ v, 0 ≤ q.inner x v v - h.inner x v v)
    (hrank : ∀ x ∈ K, ∃ S : Submodule ℝ (TangentSpace I x),
      2 * k ≤ Module.finrank ℝ S ∧ ∀ v ∈ S, q.inner x v v - h.inner x v v = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ g : SmoothRiemannianMetric I M,
      (∀ x v w, g.inner x v w = q.inner x v w + (δ-1)*h.inner x v w) →
      riemannianVolumeMeasure I M g K ≤ ENNReal.ofReal (C * δ ^ k) := by
  classical
  obtain ⟨D, hD, hDb⟩ := exists_uniform_chart_bound q h hK
  let μ := riemannianVolumeMeasure I M h
  have hfinite : μ K ≠ (⊤ : ℝ≥0∞) := (riemannianMeasure_compact_lt_top h
    (chartAtlasPOU I M) (chartAtlasPOU_isSubordinate I M) hK).ne
  let C := D * (μ K).toReal + 1
  have hC : 0 < C := add_pos_of_nonneg_of_pos
    (mul_nonneg hD.le ENNReal.toReal_nonneg) zero_lt_one
  refine ⟨C, hC, ?_⟩
  intro δ hδ hδ1 g hg
  have hdensity : ∀ x₀ x, x ∈ tsupport (chartAtlasPOU I M x₀) → x ∈ K →
      chartDensity g x₀ x ≤ (D*δ^k) * chartDensity h x₀ x := by
    intro x₀ x hx hxK
    have hxbase : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet :=
      (chartAtlasPOU_isSubordinate I M) x₀ hx
    obtain ⟨S, hSdim, hS⟩ := hrank x hxK
    have hr := gramDifference_rank_le q h x₀ x hxbase (hpos x hxK) k S hSdim hS
    have hgram : chartGramMatrix g x₀ x =
        (chartGramMatrix q x₀ x - chartGramMatrix h x₀ x) +
          δ • chartGramMatrix h x₀ x := by
      ext i j
      simp only [chartGramMatrix_apply, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul, hg]
      ring
    calc
      chartDensity g x₀ x = Real.sqrt
          ((chartGramMatrix q x₀ x - chartGramMatrix h x₀ x) +
            δ • chartGramMatrix h x₀ x).det := by rw [chartDensity, hgram]
      _ ≤ gramCoefficient q h x₀ x * δ^k := sqrt_det_add_smul_le _ _ hk hr hδ hδ1
      _ ≤ (D*δ^k) * chartDensity h x₀ x := by
        have hh := mul_le_mul_of_nonneg_right (hDb x₀ x hx hxK) (pow_nonneg hδ.le k)
        nlinarith only [hh]
  have hv := volume_le_of_density_le h g hK.isClosed.measurableSet
    (mul_nonneg hD.le (pow_nonneg hδ.le k)) hdensity
  calc
    riemannianVolumeMeasure I M g K ≤ ENNReal.ofReal (D*δ^k) * μ K := hv
    _ = ENNReal.ofReal ((D*(μ K).toReal)*δ^k) := by
      have hμ : ENNReal.ofReal (μ K).toReal = μ K := ENNReal.ofReal_toReal hfinite
      calc
        _ = ENNReal.ofReal (D*δ^k) * ENNReal.ofReal (μ K).toReal :=
          congrArg (fun z => ENNReal.ofReal (D*δ^k) * z) hμ.symm
        _ = _ := by
          rw [← ENNReal.ofReal_mul (mul_nonneg hD.le (pow_nonneg hδ.le k))]
          congr 1
          ring
    _ ≤ ENNReal.ofReal (C*δ^k) := ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (pow_nonneg hδ.le k))

end Geometry

section ComplexManifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] {N : Type*} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℂ, E) ∞ N] [T2Space N] [SigmaCompactSpace N]
private local instance : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- A semipositive real `(1,1)` form with at least `2(d-r)` actual tangent null
    directions has thickened physical volume of order `δ^(d-r)` on compact sets.
    The constant is independent of the positive regularization parameter. -/
theorem exists_thickened_volume_bound
    (θ h : DifferentialForm 𝓘(ℝ, E) N 2) (r : ℕ) {K : Set N}
    (hθJ : ∀ x v w, θ x ![ComplexManifold.canonicalRealTangentJ x v,
      ComplexManifold.canonicalRealTangentJ x w] = θ x ![v, w])
    (hθpos : ∀ x v, 0 ≤ θ x ![v, ComplexManifold.canonicalRealTangentJ x v])
    (hhJ : ∀ x v w, h x ![ComplexManifold.canonicalRealTangentJ x v,
      ComplexManifold.canonicalRealTangentJ x w] = h x ![v, w])
    (hhpos : ∀ x v, v ≠ 0 → 0 < h x ![v, ComplexManifold.canonicalRealTangentJ x v])
    (hK : IsCompact K)
    (hrank : ∀ x ∈ K, ∃ S : Submodule ℝ (TangentSpace 𝓘(ℝ, E) x),
      2 * (Module.finrank ℂ E - r) ≤ Module.finrank ℝ S ∧
      ∀ v ∈ S, θ x ![v, ComplexManifold.canonicalRealTangentJ x v] = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ g : SmoothRiemannianMetric 𝓘(ℝ, E) N,
      (∀ x v w, g.inner x v w = θ x ![v, ComplexManifold.canonicalRealTangentJ x w] +
        δ * h x ![v, ComplexManifold.canonicalRealTangentJ x w]) →
      riemannianVolumeMeasure 𝓘(ℝ, E) N g K ≤
        ENNReal.ofReal (C * δ ^ (Module.finrank ℂ E - r)) := by
  let J := ComplexManifold.canonicalRealTangentJ (E := E) (M := N)
  have hJ : ∀ x v, J x (J x v) = -v := ComplexManifold.canonicalRealTangentJ_sq
  have hqJ : ∀ x v w, (θ+h) x ![J x v,J x w] = (θ+h) x ![v, w] := by
    intro x v w
    simp only [DifferentialForm.add_apply, ContinuousAlternatingMap.add_apply]
    rw [hθJ, hhJ]
  have hqpos : ∀ x v, v ≠ 0 → 0 < (θ+h) x ![v,J x v] := by
    intro x v hv
    exact add_pos_of_nonneg_of_pos (hθpos x v) (hhpos x v hv)
  let q := metricOfPositiveReal11Form J (θ+h) hJ hqJ hqpos
  let hmetric := metricOfPositiveReal11Form J h hJ hhJ hhpos
  have hq (x : N) (v w : TangentSpace 𝓘(ℝ,E) x) :
      q.inner x v w = θ x ![v,J x w] + h x ![v,J x w] := by
    simp only [q, metricOfPositiveReal11Form_inner, DifferentialForm.add_apply,
      ContinuousAlternatingMap.add_apply]
  have hh (x : N) (v w : TangentSpace 𝓘(ℝ,E) x) :
      hmetric.inner x v w = h x ![v,J x w] := by
    exact metricOfPositiveReal11Form_inner J h hJ hhJ hhpos x v w
  have hk : 2*(Module.finrank ℂ E - r) ≤ Module.finrank ℝ E := by
    rw [finrank_real_of_complex]
    omega
  have hnonneg : ∀ x ∈ K, ∀ v, 0 ≤ q.inner x v v - hmetric.inner x v v := by
    intro x _ v
    rw [hq, hh, add_sub_cancel_right]
    exact hθpos x v
  have hnull : ∀ x ∈ K, ∃ S : Submodule ℝ (TangentSpace 𝓘(ℝ,E) x),
      2*(Module.finrank ℂ E - r) ≤ Module.finrank ℝ S ∧
      ∀ v ∈ S, q.inner x v v - hmetric.inner x v v = 0 := by
    intro x hx
    obtain ⟨S, hdim, hzero⟩ := hrank x hx
    refine ⟨S, hdim, ?_⟩
    intro v hv
    rw [hq, hh, add_sub_cancel_right]
    exact hzero v hv
  obtain ⟨C, hC, hbound⟩ := exists_volume_bound_metric_difference q hmetric _ hk hK hnonneg hnull
  refine ⟨C, hC, ?_⟩
  intro δ hδ hδ1 g hg
  apply hbound δ hδ hδ1 g
  intro x v w
  rw [hq, hh, hg]
  change _ = θ x ![v,J x w] + h x ![v,J x w] + (δ-1)*h x ![v,J x w]
  ring

end ComplexManifold

end DifferentialGeometry.ThickenedRankVolume

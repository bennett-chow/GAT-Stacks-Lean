/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Analysis.Complex.SemipositiveDivisorCutoff
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
Actual complex Gram rank and regularized physical mass on the original open chart.
-/
noncomputable section
open Set MeasureTheory ContinuousAlternatingMap Manifold Filter Bundle
open scoped ContDiff Topology ENNReal ComplexOrder
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive

namespace DifferentialGeometry.ComplexDifferential.RankMass

/-- Real bilinear forms on the original complex model. -/
abbrev Bilinear (m : ℕ) := Model m →L[ℝ] Model m →L[ℝ] ℝ

/-- Complex Gram matrix in the original standard frame. -/
def complexGram {m : ℕ} (b : Bilinear m) : Matrix (Fin m) (Fin m) ℂ :=
  fun i j => ⟨b (basisVector m i) (basisVector m j),
    b (complexJ m (basisVector m i)) (basisVector m j)⟩

/-- Actual real pullback pairing of a complex-linear map. -/
def pullbackBilinear {m q : ℕ} (L : Model m →L[ℂ] Model q) : Bilinear m :=
  (show Model q →L[ℝ] Model q →L[ℝ] ℝ from innerSL ℝ).bilinearComp
    (L.restrictScalars ℝ) (L.restrictScalars ℝ)

/-- Matrix of the actual complex-linear map in the original standard frames. -/
def complexMatrix {m q : ℕ} (L : Model m →L[ℂ] Model q) : Matrix (Fin q) (Fin m) ℂ :=
  fun i j => L (basisVector m j) i

/-- Evaluation retains the literal physical pullback pairing. -/
@[simp] theorem pullbackBilinear_apply {m q : ℕ} (L : Model m →L[ℂ] Model q)
    (v w : Model m) : pullbackBilinear L v w = inner ℝ (L v) (L w) := rfl

private theorem real_inner_eq_re {q : ℕ} (v w : Model q) :
    inner ℝ v w = (inner ℂ v w).re := by
  simp only [PiLp.inner_apply, Complex.re_sum]
  rfl

private theorem pullback_complex_pair {m q : ℕ} (L : Model m →L[ℂ] Model q)
    (v w : Model m) :
    (⟨pullbackBilinear L v w, pullbackBilinear L (complexJ m v) w⟩ : ℂ) =
      inner ℂ (L v) (L w) := by
  apply Complex.ext
  · exact real_inner_eq_re _ _
  · simp only [pullbackBilinear_apply, complexJ_apply, map_smul, real_inner_eq_re,
      inner_smul_left]
    simp

/-- The native complex Gram matrix of a pullback is exactly the usual conjugate Gram product. -/
theorem complexGram_pullback {m q : ℕ} (L : Model m →L[ℂ] Model q) :
    complexGram (pullbackBilinear L) = (complexMatrix L).conjTranspose * complexMatrix L := by
  ext i j
  change (⟨pullbackBilinear L (basisVector m i) (basisVector m j),
    pullbackBilinear L (complexJ m (basisVector m i)) (basisVector m j)⟩ : ℂ) = _
  rw [pullback_complex_pair]
  simp only [PiLp.inner_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, complexMatrix]
  exact Finset.sum_congr rfl (fun k _ => RCLike.inner_apply' _ _)

/-- Actual pullbacks produce both matrix semipositivity and the target-dimension rank bound. -/
theorem pullback_rank {m q : ℕ} (L : Model m →L[ℂ] Model q) :
    (complexGram (pullbackBilinear L)).PosSemidef ∧
      (complexGram (pullbackBilinear L)).rank ≤ q := by
  rw [complexGram_pullback]
  refine ⟨Matrix.posSemidef_conjTranspose_mul_self _, ?_⟩
  rw [Matrix.rank_conjTranspose_mul_self]
  simpa using (complexMatrix L).rank_le_card_height

private def mixedRows {m : ℕ} (A H : Matrix (Fin m) (Fin m) ℂ)
    (s : Finset (Fin m)) : Matrix (Fin m) (Fin m) ℂ :=
  fun i => if i ∈ s then A i else H i

private theorem mixedRows_det_eq_zero {m r : ℕ}
    (A H : Matrix (Fin m) (Fin m) ℂ) (hr : A.rank ≤ r)
    (s : Finset (Fin m)) (hs : r < s.card) : (mixedRows A H s).det = 0 := by
  classical
  by_contra hn
  have hi := Matrix.linearIndependent_rows_of_det_ne_zero hn
  have hi' : LinearIndependent ℂ (fun i : s => A.row i) := by
    simpa [mixedRows, Function.comp_def, Matrix.row] using
      hi.comp (Subtype.val : s → Fin m) Subtype.val_injective
  let N : Submodule ℂ (Fin m → ℂ) := Submodule.span ℂ (Set.range A.row)
  let : FiniteDimensional ℂ N := FiniteDimensional.finiteDimensional_submodule N
  have hh : ∀ i : s, A.row i ∈ N :=
    fun i => Submodule.subset_span (Set.mem_range_self (i : Fin m))
  have hc := (hi'.codRestrict N hh).fintype_card_le_finrank
  have hcard : s.card ≤ A.rank := by
    simpa [Matrix.rank_eq_finrank_span_row, N] using hc
  omega

private theorem det_add_smul_expansion {m : ℕ} (A H : Matrix (Fin m) (Fin m) ℂ)
    (δ : ℂ) :
    (A + δ • H).det = ∑ s : Finset (Fin m), δ ^ (m - s.card) * (mixedRows A H s).det := by
  classical
  change Matrix.detRowAlternating ((fun i => A i) + (fun i => δ • H i)) = _
  rw [AlternatingMap.map_add_univ]
  apply Finset.sum_congr rfl
  intro s _
  have he : s.piecewise (fun i => A i) (fun i => δ • H i) =
      fun i => (if i ∈ s then (1 : ℂ) else δ) • (fun j => mixedRows A H s i j) := by
    funext i j
    by_cases hi : i ∈ s <;> simp [Finset.piecewise, mixedRows, hi]
  rw [he, AlternatingMap.map_smul_univ]
  have hp : (∏ i : Fin m, if i ∈ s then (1 : ℂ) else δ) = δ ^ (m - s.card) := by
    have ht : (fun i : Fin m => if i ∈ s then (1 : ℂ) else δ) =
        fun i => if i ∈ sᶜ then δ else 1 := by
      funext i
      by_cases hi : i ∈ s <;> simp [hi]
    rw [ht, Finset.prod_ite_mem_eq]
    simp [Finset.card_compl]
  rw [hp]
  rfl

private def coefficientBound {m : ℕ} (A H : Matrix (Fin m) (Fin m) ℂ) : ℝ :=
  ∑ s : Finset (Fin m), ‖(mixedRows A H s).det‖

private theorem det_add_smul_norm_le {m r : ℕ}
    (A H : Matrix (Fin m) (Fin m) ℂ) (hr : A.rank ≤ r)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ‖(A + (δ : ℂ) • H).det‖ ≤ coefficientBound A H * δ ^ (m-r) := by
  classical
  rw [det_add_smul_expansion]
  calc
    ‖∑ s : Finset (Fin m), (δ : ℂ) ^ (m-s.card) * (mixedRows A H s).det‖ ≤
        ∑ s : Finset (Fin m), ‖(δ : ℂ) ^ (m-s.card) * (mixedRows A H s).det‖ :=
      norm_sum_le _ _
    _ ≤ ∑ s : Finset (Fin m), ‖(mixedRows A H s).det‖ * δ ^ (m-r) := by
      apply Finset.sum_le_sum
      intro s _
      by_cases hs : s.card ≤ r
      · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hδ.le hδ1 (Nat.sub_le_sub_left hs m)) (norm_nonneg _)
      · rw [mixedRows_det_eq_zero A H hr s (Nat.lt_of_not_ge hs)]
        simp
    _ = coefficientBound A H * δ ^ (m-r) := by rw [coefficientBound, Finset.sum_mul]

private theorem complexMatrix_det {m : ℕ} (L : Model m →L[ℂ] Model m) :
    (complexMatrix L).det = LinearMap.det L.toLinearMap := by
  classical
  let b := (EuclideanSpace.basisFun (Fin m) ℂ).toBasis
  have he : complexMatrix L = LinearMap.toMatrix b b L.toLinearMap := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change L (basisVector m j) i = b.repr (L (b j)) i
    simp only [b, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
      OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, basisVector]
  rw [he, LinearMap.det_toMatrix]

/-- The actual physical density is the determinant of its complex Gram matrix. -/
theorem density_eq_complexGram_det {n : ℕ}
    {Ω : TopologicalSpace.Opens (Model (n + 1))} {g : LocalMetric n Ω}
    (hg : Hermitian g) {x : Model (n + 1)} (hx : x ∈ Ω) :
    density g x = (complexGram (show Bilinear (n + 1) from g.inner x)).det.re := by
  obtain ⟨e, he⟩ := exists_hermitian_normalizingEquiv hg hx
  let L : Model (n + 1) →L[ℂ] Model (n + 1) := e.toLinearMap.toContinuousLinearMap
  have hb : (show Bilinear (n + 1) from g.inner x) = pullbackBilinear L := by
    ext v w
    exact he v w
  rw [hb, complexGram_pullback, Matrix.det_mul, Matrix.det_conjTranspose,
    complexMatrix_det]
  rw [density_eq_det_normalizingEquiv g x e he, LinearMap.det_restrictScalars,
    Algebra.norm_complex_apply]
  change Complex.normSq (LinearMap.det e.toLinearMap) =
    (star (LinearMap.det e.toLinearMap) * LinearMap.det e.toLinearMap).re
  simp [Complex.normSq_apply, Complex.mul_re]

/-- The complex Gram construction preserves actual real linear combinations. -/
theorem complexGram_add_smul {m : ℕ} (A H : Bilinear m) (δ : ℝ) :
    complexGram (A + δ • H) = complexGram A + (δ : ℂ) • complexGram H := by
  ext i j
  apply Complex.ext <;> simp [complexGram]

private theorem continuous_complexGram (m : ℕ) : Continuous (@complexGram m) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  unfold complexGram
  have he (a : Bilinear m) :
      (⟨a (basisVector m i) (basisVector m j),
        a (complexJ m (basisVector m i)) (basisVector m j)⟩ : ℂ) =
      (a (basisVector m i) (basisVector m j) : ℂ) +
        (a (complexJ m (basisVector m i)) (basisVector m j) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  simp_rw [he]
  fun_prop

private theorem continuous_coefficientBound (m : ℕ) :
    Continuous (fun p : Matrix (Fin m) (Fin m) ℂ × Matrix (Fin m) (Fin m) ℂ =>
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

/-- Regularization uses the actual varying background metric. -/
def regularizedField {n : ℕ} {Ω : TopologicalSpace.Opens (Model (n + 1))}
    (B : Field n) (h : LocalMetric n Ω) (δ : ℝ) : Field n :=
  fun x => B x + δ • (show Bilinear (n + 1) from h.inner x)

/-- The normalized literal top wedge, before passing to a physical metric. -/
def topDensity {n : ℕ} (B : Field n) (x : Model (n + 1)) : ℝ :=
  (1 / ((n + 1).factorial : ℝ)) *
    topCoeff (n := n) rfl (Kahler.wedgePower (fieldForm B x) (n + 1))

private theorem contDiffOn_metricBilinear {n : ℕ} {Ω : TopologicalSpace.Opens (Model (n + 1))}
    (g : LocalMetric n Ω) : ContDiffOn ℝ ∞
      (fun x : Model (n + 1) =>
        (show Model (n + 1) →L[ℝ] Model (n + 1) →L[ℝ] ℝ from by exact g.inner x)) Ω := by
  intro x hx
  have hs := g.contMDiffOn x hx
  rw [contMDiffWithinAt_section] at hs
  have heq : (fun y : Model (n + 1) =>
      ((trivializationAt (Model (n + 1) →L[ℝ] Model (n + 1) →L[ℝ] ℝ)
        (fun y => TangentSpace 𝓘(ℝ, Model (n + 1)) y →L[ℝ]
          TangentSpace 𝓘(ℝ, Model (n + 1)) y →L[ℝ] ℝ) x) ⟨y, g.inner y⟩).2) =
      (fun y : Model (n + 1) =>
        (show Model (n + 1) →L[ℝ] Model (n + 1) →L[ℝ] ℝ from by exact g.inner y)) := by
    funext y
    ext v w
    rw [BilinearForm.trivializationAt_apply]
    · simp only [TangentBundle.symmL_model_space]
      rfl
    · exact Set.mem_univ y
  rw [heq] at hs
  exact hs.contDiffWithinAt

/-- The actual positive regularization is produced from semipositive B and the given metric h. -/
def regularizedMetric {n : ℕ} {Ω : TopologicalSpace.Opens (Model (n + 1))}
    {B : Field n} (hB : SemipositiveGeometry Ω B) (h : LocalMetric n Ω)
    (δ : ℝ) (hδ : 0 < δ) : LocalMetric n Ω :=
  metricOfField (regularizedField B h δ)
    (hB.1.add ((contDiffOn_metricBilinear h).const_smul δ))
    (by
      intro x hx v w
      change B x v w + δ * h.inner x v w = B x w v + δ * h.inner x w v
      rw [hB.2.1 x hx v w, h.symm x hx v w])
    (by
      intro x hx v hv
      change 0 < B x v v + δ * h.inner x v v
      exact add_pos_of_nonneg_of_pos (hB.2.2.1 x hx v) (mul_pos hδ (h.pos x hx v hv)))

/-- Regularization preserves the literal pointwise pairing, including its varying background. -/
@[simp] theorem regularizedMetric_inner {n : ℕ}
    {Ω : TopologicalSpace.Opens (Model (n + 1))} {B : Field n}
    (hB : SemipositiveGeometry Ω B) (h : LocalMetric n Ω) (δ : ℝ) (hδ : 0 < δ)
    (x v w : Model (n + 1)) :
    (regularizedMetric hB h δ hδ).inner x v w = B x v w + δ * h.inner x v w := rfl

/-- Hermitian symmetry of the original inputs is inherited by the produced metric. -/
theorem regularizedMetric_hermitian {n : ℕ}
    {Ω : TopologicalSpace.Opens (Model (n + 1))} {B : Field n}
    (hB : SemipositiveGeometry Ω B) (h : LocalMetric n Ω) (hh : Hermitian h)
    (δ : ℝ) (hδ : 0 < δ) : Hermitian (regularizedMetric hB h δ hδ) := by
  intro x hx v w
  simp only [regularizedMetric_inner, hB.2.2.2 x hx v w, hh x hx v w]

/-- The normalized top wedge is exactly the actual positive physical density. -/
theorem topDensity_regularized {n : ℕ}
    {Ω : TopologicalSpace.Opens (Model (n + 1))} {B : Field n}
    (hB : SemipositiveGeometry Ω B) (h : LocalMetric n Ω) (hh : Hermitian h)
    (δ : ℝ) (hδ : 0 < δ) {x : Model (n + 1)} (hx : x ∈ Ω) :
    topDensity (regularizedField B h δ) x = density (regularizedMetric hB h δ hδ) x := by
  have hf : ((n + 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (n + 1).factorial_ne_zero
  change (1 / ((n + 1).factorial : ℝ)) *
    topCoeff (n := n) rfl (Kahler.wedgePower
      (fundamentalForm (regularizedMetric hB h δ hδ) x) (n + 1)) = _
  rw [topCoeff_wedgePower (regularizedMetric_hermitian hB h hh δ hδ) hx]
  field_simp

private theorem density_regularized_le {n r : ℕ}
    {Ω : TopologicalSpace.Opens (Model (n + 1))} {B : Field n}
    (hB : SemipositiveGeometry Ω B) (h : LocalMetric n Ω) (hh : Hermitian h)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {x : Model (n + 1)} (hx : x ∈ Ω)
    (hr : (complexGram (B x)).rank ≤ r) :
    density (regularizedMetric hB h δ hδ) x ≤
      coefficientBound (complexGram (B x))
        (complexGram (show Bilinear (n + 1) from h.inner x)) * δ ^ (n + 1 - r) := by
  rw [density_eq_complexGram_det (regularizedMetric_hermitian hB h hh δ hδ) hx]
  change (complexGram (B x + δ • (show Bilinear (n + 1) from h.inner x))).det.re ≤ _
  rw [complexGram_add_smul]
  exact (Complex.re_le_norm _).trans (det_add_smul_norm_le _ _ hr hδ hδ1)

private theorem continuous_coefficientPair (m : ℕ) :
    Continuous (fun p : Bilinear m × Bilinear m =>
      coefficientBound (complexGram p.1) (complexGram p.2)) := by
  have hp : Continuous (fun p : Bilinear m × Bilinear m =>
      (complexGram p.1, complexGram p.2)) :=
    ((continuous_complexGram m).comp continuous_fst).prodMk
      ((continuous_complexGram m).comp continuous_snd)
  exact (continuous_coefficientBound m).comp
    (f := fun p : Bilinear m × Bilinear m => (complexGram p.1, complexGram p.2)) hp

private theorem continuousOn_coefficientBound {m : ℕ} {K : Set (Model m)}
    (A H : Model m → Bilinear m) (hA : ContinuousOn A K) (hH : ContinuousOn H K) :
    ContinuousOn (fun x => coefficientBound (complexGram (A x))
      (complexGram (H x))) K := by
  exact (continuous_coefficientPair m).comp_continuousOn
    (f := fun x => (A x, H x)) (hA.prodMk hH)

private theorem compact_positive_bound {m : ℕ} {K : Set (Model m)}
    (hK : IsCompact K) (f : Model m → ℝ) (hf : ContinuousOn f K) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, f x ≤ C := by
  obtain ⟨C, hC⟩ := hK.bddAbove_image hf
  refine ⟨|C| + 1, by positivity, ?_⟩
  intro x hx
  exact (hC (Set.mem_image_of_mem _ hx)).trans (by linarith [le_abs_self C])

private theorem compact_coefficient_bound_aux {m : ℕ} {K : Set (Model m)}
    (hK : IsCompact K) (A H : Model m → Bilinear m)
    (hA : ContinuousOn A K) (hH : ContinuousOn H K) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, coefficientBound (complexGram (A x))
      (complexGram (H x)) ≤ C := by
  exact compact_positive_bound hK _ (continuousOn_coefficientBound A H hA hH)

private theorem compact_coefficient_bound {n : ℕ}
    {Ω : TopologicalSpace.Opens (Model (n + 1))} {B : Field n}
    (hB : SemipositiveGeometry Ω B) (h : LocalMetric n Ω)
    {K : Set (Model (n + 1))} (hK : IsCompact K) (hs : K ⊆ Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K,
      coefficientBound (complexGram (B x))
        (complexGram (show Bilinear (n + 1) from h.inner x)) ≤ C := by
  apply compact_coefficient_bound_aux hK B
    (fun x => (show Bilinear (n + 1) from h.inner x))
  · exact hB.1.continuousOn.mono hs
  · exact (contDiffOn_metricBilinear h).continuousOn.mono hs

private theorem physicalMeasure_compact_lintegral {n : ℕ}
    {Ω : TopologicalSpace.Opens (Model (n + 1))} {g : LocalMetric n Ω}
    (hg : Hermitian g) {K : Set (Model (n + 1))} (hK : IsCompact K) (hs : K ⊆ Ω) :
    physicalMeasure g ((Subtype.val : Ω → Model (n + 1)) ⁻¹' K) =
      ∫⁻ x in K, ENNReal.ofReal (density g x) := by
  rw [← Measure.map_apply continuous_subtype_val.measurable hK.measurableSet,
    physicalMeasure_map hg,
    withDensity_apply _ hK.measurableSet,
    Measure.restrict_restrict hK.measurableSet]
  rw [Set.inter_eq_left.mpr hs]

/-- Compact physical masses are finite with the actual original-chart density integral. -/
theorem physicalMeasure_compact {n : ℕ}
    {Ω : TopologicalSpace.Opens (Model (n + 1))} {g : LocalMetric n Ω}
    (hg : Hermitian g) {K : Set (Model (n + 1))} (hK : IsCompact K) (hs : K ⊆ Ω) :
    IntegrableOn (density g) K volume ∧
    physicalMeasure g ((Subtype.val : Ω → Model (n + 1)) ⁻¹' K) <
      (∞ : ℝ≥0∞) ∧
    (physicalMeasure g ((Subtype.val : Ω → Model (n + 1)) ⁻¹' K)).toReal =
      ∫ x in K, density g x := by
  have hi : IntegrableOn (density g) K volume :=
    ((continuousOn_density hg).mono hs).integrableOn_compact hK
  have hn : ∀ x, 0 ≤ density g x := fun x => Real.sqrt_nonneg _
  have he : physicalMeasure g ((Subtype.val : Ω → Model (n + 1)) ⁻¹' K) =
      ENNReal.ofReal (∫ x in K, density g x) := by
    rw [physicalMeasure_compact_lintegral hg hK hs,
      ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn)]
  refine ⟨hi, ?_, ?_⟩
  · rw [he]
    exact ENNReal.ofReal_lt_top
  · rw [he, ENNReal.toReal_ofReal (integral_nonneg hn)]

private theorem physicalMeasure_compact_le {n : ℕ}
    {Ω : TopologicalSpace.Opens (Model (n + 1))} {g : LocalMetric n Ω}
    (hg : Hermitian g) {K : Set (Model (n + 1))} (hK : IsCompact K) (hs : K ⊆ Ω)
    {C : ℝ} (hC : ∀ x ∈ K, density g x ≤ C) :
    physicalMeasure g ((Subtype.val : Ω → Model (n + 1)) ⁻¹' K) ≤
      ENNReal.ofReal C * volume K := by
  rw [physicalMeasure_compact_lintegral hg hK hs]
  calc
    (∫⁻ x in K, ENNReal.ofReal (density g x)) ≤ ∫⁻ _x in K, ENNReal.ofReal C := by
      apply lintegral_mono_ae
      exact (ae_restrict_iff' hK.measurableSet).mpr
        (Eventually.of_forall (fun x hx => ENNReal.ofReal_le_ofReal (hC x hx)))
    _ = _ := by simp

/-- Pullback Hermitian symmetry follows from actual complex linearity. -/
theorem pullbackBilinear_hermitian {m q : ℕ} (L : Model m →L[ℂ] Model q)
    (v w : Model m) :
    pullbackBilinear L (complexJ m v) (complexJ m w) = pullbackBilinear L v w := by
  simp only [pullbackBilinear_apply, complexJ_apply, map_smul, real_inner_eq_re,
    inner_smul_left, inner_smul_right]
  simp

/-- Rank deficiency gives a uniform compact physical-mass estimate for the produced metrics. -/
theorem regularized_mass {n : ℕ} {Ω : TopologicalSpace.Opens (Model (n + 1))}
    {B : Field n} (hB : SemipositiveGeometry Ω B) (h : LocalMetric n Ω)
    (hh : Hermitian h) (r : ℕ) (K : Set (Model (n + 1)))
    (hK : IsCompact K) (hs : K ⊆ Ω) (hr : ∀ x ∈ K, (complexGram (B x)).rank ≤ r) :
    ∃ C : ℝ, 0 < C ∧
      (∀ (δ : ℝ) (hδ : 0 < δ), δ ≤ 1 →
        IntegrableOn (topDensity (regularizedField B h δ)) K volume ∧
        (∀ x ∈ K,
          topDensity (regularizedField B h δ) x = density (regularizedMetric hB h δ hδ) x ∧
          0 < topDensity (regularizedField B h δ) x ∧
          topDensity (regularizedField B h δ) x ≤ C * δ ^ (n + 1 - r)) ∧
        physicalMeasure (regularizedMetric hB h δ hδ)
          ((Subtype.val : Ω → Model (n + 1)) ⁻¹' K) < (∞ : ℝ≥0∞) ∧
        physicalMeasure (regularizedMetric hB h δ hδ)
          ((Subtype.val : Ω → Model (n + 1)) ⁻¹' K) ≤
          ENNReal.ofReal (C * δ ^ (n + 1 - r)) * volume K ∧
        (physicalMeasure (regularizedMetric hB h δ hδ)
          ((Subtype.val : Ω → Model (n + 1)) ⁻¹' K)).toReal =
          ∫ x in K, topDensity (regularizedField B h δ) x) ∧
      (r < n + 1 → ∀ (δ : ℕ → ℝ) (hδ : ∀ k, δ k ∈ Ioc (0 : ℝ) 1),
        Tendsto δ atTop (𝓝 0) →
        let μk := fun k => physicalMeasure (regularizedMetric hB h (δ k) ((hδ k).1))
        Tendsto (fun k => μk k ((Subtype.val : Ω → Model (n + 1)) ⁻¹' K))
          atTop (𝓝 0) ∧
        Tendsto (fun k => (μk k ((Subtype.val : Ω → Model (n + 1)) ⁻¹' K)).toReal)
          atTop (𝓝 0) ∧
        (∀ ε : ℝ, 0 < ε →
          Tendsto (fun k => |Real.log ε| *
            (μk k ((Subtype.val : Ω → Model (n + 1)) ⁻¹' K)).toReal)
            atTop (𝓝 0))) := by
  obtain ⟨C, hC, hbound⟩ := compact_coefficient_bound hB h hK hs
  have hb (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
      ∀ x ∈ K, density (regularizedMetric hB h δ hδ) x ≤ C * δ ^ (n + 1 - r) := by
    intro x hx
    exact (density_regularized_le hB h hh hδ hδ1 (hs hx) (hr x hx)).trans
      (mul_le_mul_of_nonneg_right (hbound x hx) (pow_nonneg hδ.le _))
  have hmass (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
      physicalMeasure (regularizedMetric hB h δ hδ)
        ((Subtype.val : Ω → Model (n + 1)) ⁻¹' K) ≤
        ENNReal.ofReal (C * δ ^ (n + 1 - r)) * volume K :=
    physicalMeasure_compact_le (regularizedMetric_hermitian hB h hh δ hδ) hK hs
      (hb δ hδ hδ1)
  refine ⟨C, hC, ?_, ?_⟩
  · intro δ hδ hδ1
    have he : EqOn (topDensity (regularizedField B h δ))
        (density (regularizedMetric hB h δ hδ)) K :=
      fun _ hx => topDensity_regularized hB h hh δ hδ (hs hx)
    obtain ⟨hi, hf, hreal⟩ :=
      physicalMeasure_compact (regularizedMetric_hermitian hB h hh δ hδ) hK hs
    refine ⟨hi.congr_fun (fun x hx => (he hx).symm) hK.measurableSet, ?_, hf,
      hmass δ hδ hδ1, ?_⟩
    · intro x hx
      refine ⟨he hx, ?_, ?_⟩
      · rw [he hx]
        exact density_pos _ (hs hx)
      · rw [he hx]
        exact hb δ hδ hδ1 x hx
    · rw [hreal]
      exact setIntegral_congr_fun hK.measurableSet (fun x hx => (he hx).symm)
  · intro hr' δ hδ hlim
    dsimp only
    have hexp : n + 1 - r ≠ 0 := by omega
    have hp : Tendsto (fun k => C * δ k ^ (n + 1 - r)) atTop (𝓝 0) := by
      simpa [zero_pow hexp] using (hlim.pow (n + 1 - r)).const_mul C
    have hupper : Tendsto
        (fun k => ENNReal.ofReal (C * δ k ^ (n + 1 - r)) * volume K) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal hp)
        (Or.inr hK.measure_lt_top.ne)
    have hm : Tendsto (fun k => physicalMeasure
        (regularizedMetric hB h (δ k) (hδ k).1)
        ((Subtype.val : Ω → Model (n + 1)) ⁻¹' K)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
        (fun _ => zero_le) (fun k => hmass (δ k) (hδ k).1 (hδ k).2)
    have hmreal : Tendsto (fun k => (physicalMeasure
        (regularizedMetric hB h (δ k) (hδ k).1)
        ((Subtype.val : Ω → Model (n + 1)) ⁻¹' K)).toReal) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hm
    refine ⟨hm, hmreal, ?_⟩
    intro ε _hε
    simpa using hmreal.const_mul |Real.log ε|

end DifferentialGeometry.ComplexDifferential.RankMass

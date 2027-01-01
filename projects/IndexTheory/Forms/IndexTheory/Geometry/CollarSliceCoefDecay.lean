import IndexTheory.Geometry.CollarNeckTransfer
import IndexTheory.Geometry.CollarPullDirac
import IndexTheory.Geometry.CollarHalfStokes
import IndexTheory.Geometry.CollarHalfBoundary
import IndexTheory.Geometry.CollarOmegaPlusWhitney
import IndexTheory.Geometry.CollarModeColumn
import IndexTheory.Geometry.CollarModeHeat
import IndexTheory.Hodge.CollarModeSeries
import IndexTheory.Geometry.CylinderEndTwoForms

/-!
# Rapid decay of collar slice coefficients

The even boundary operator commutes with slicing through a fixed operator on the product, so the
eigen-coefficients of the slices of a smooth form on the collar decay faster than any power of the
eigenvalue, uniformly for slices in a compact set.
-/
noncomputable section
open Set MeasureTheory Bundle Manifold DifferentialGeometry TopologicalSpace Filter
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

namespace IndexTheory

namespace Collar

section CollarCoefPairing

open SpectralEta

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y]

omit [T2Space Y] in
/-- Evaluation of a lifted form: `(lift α)_{(y,u)}(v) = α_y(v.1)`. -/
theorem lift_apply_apply {k : ℕ} (α : DifferentialForm (𝓡 3) Y k) (p : Y × ℝ)
    (v : Fin k → TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) p) :
    lift α p v = α p.1 (fun i => ((v i).1 : EuclideanSpace ℝ (Fin 3))) := by
  simp only [lift, DifferentialForm.pullback_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  rw [mfderiv_fst]
  rfl

/-- **Pairing a lifted form on the product**: `⟪lift α, w⟫_{(y,u)} = ⟪α, w|_u⟫_y`. -/
theorem metricExteriorInnerAt_lift_slice {k : ℕ} (h : SmoothRiemannianMetric (𝓡 3) Y)
    (oY : ManifoldOrientation (𝓡 3) Y 3) (α : DifferentialForm (𝓡 3) Y k)
    (w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k) (y : Y) (u : ℝ) :
    metricExteriorInnerAt (productMetric h) (y, u) (lift α (y, u)) (w (y, u)) =
      metricExteriorInnerAt h y (α y) (slice u w y) := by
  obtain ⟨b, hb, -⟩ := exists_pos_metricOrthonormalBasis h oY y (by norm_num)
  have h1 := factorial_mul_metricExteriorInnerAt h y b hb (α y) (slice u w y)
  have h2 := factorial_mul_metricExteriorInnerAt (productMetric h) (y, u)
    (productFrame b u) (productFrame_orthonormal h b hb u) (lift α (y, u)) (w (y, u))
  have hfac : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  apply mul_left_cancel₀ hfac
  rw [h1, h2]
  have hinj : Set.InjOn (fun (j : Fin k → Fin 3) (i : Fin k) => (j i).succ)
      (Finset.univ : Finset (Fin k → Fin 3)) := by
    intro j _ j' _ hjj
    funext i
    exact Fin.succ_injective _ (congrFun hjj i)
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image
    (fun (j : Fin k → Fin 3) (i : Fin k) => (j i).succ))) ?_, Finset.sum_image hinj]
  · refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only
    rw [lift_apply_apply, slice_apply_apply]
    congr 1
    · congr 1
      funext i
      rw [productFrame_succ]
    · congr 1
      funext i
      exact productFrame_succ b u (j i)
  · intro j _ hj
    have hz : ∃ i, j i = 0 := by
      by_contra hne
      push Not at hne
      apply hj
      refine Finset.mem_image.mpr ⟨fun i => (j i).pred (hne i), Finset.mem_univ _, ?_⟩
      funext i
      exact Fin.succ_pred _ _
    obtain ⟨i, hi⟩ := hz
    have h0 : lift α (y, u) (fun i => productFrame b u (j i)) = 0 := by
      rw [lift_apply_apply]
      refine (α y).map_coord_zero i ?_
      show ((productFrame b u (j i)).1 : EuclideanSpace ℝ (Fin 3)) = 0
      rw [hi, productFrame_zero]
    rw [h0, zero_mul]

end CollarCoefPairing

section TauIsometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]

/-- **`τ` is a pointwise isometry**: `⟪τX, τZ⟫_x = ⟪X, Z⟫_x`. -/
theorem tupleInnerAt_tau (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (x : M)
    (X Z : DifferentialForm I M 0 × DifferentialForm I M 1 × DifferentialForm I M 2 ×
      DifferentialForm I M 3 × DifferentialForm I M 4) :
    tupleInnerAt g x ((signatureComplex4 g o).tau X) ((signatureComplex4 g o).tau Z) =
      tupleInnerAt g x X Z := by
  obtain ⟨a, b, c, e, f⟩ := X
  obtain ⟨a', b', c', e', f'⟩ := Z
  rw [StarComplex4.Data.tau_apply, StarComplex4.Data.tau_apply]
  unfold tupleInnerAt
  dsimp only
  have nn : ∀ {k : ℕ} (u v : DifferentialForm I M k),
      metricExteriorInnerAt g x ((-u) x) ((-v) x) = metricExteriorInnerAt g x (u x) (v x) := by
    intro k u v
    rw [DifferentialForm.neg_apply, DifferentialForm.neg_apply, metricExteriorInnerAt_smul_left,
      metricExteriorInnerAt_symm, metricExteriorInnerAt_smul_left, metricExteriorInnerAt_symm]
    ring
  rw [nn, nn, nn]
  change metricExteriorInnerAt g x (metricHodgeStarFourForm g o f x)
      (metricHodgeStarFourForm g o f' x) +
    metricExteriorInnerAt g x (metricHodgeStarThreeForm g o e x) (metricHodgeStarThreeForm g o e' x) +
    metricExteriorInnerAt g x (metricHodgeStarTwoForm g o c x) (metricHodgeStarTwoForm g o c' x) +
    metricExteriorInnerAt g x (metricHodgeStarOneForm g o b x) (metricHodgeStarOneForm g o b' x) +
    metricExteriorInnerAt g x (metricHodgeStarZeroForm4 g o a x) (metricHodgeStarZeroForm4 g o a' x) = _
  rw [metricExteriorInnerAt_hodgeStarFourForm, metricExteriorInnerAt_hodgeStarThreeForm,
    metricExteriorInnerAt_hodgeStarTwoForm, metricExteriorInnerAt_hodgeStarOneForm,
    metricExteriorInnerAt_hodgeStarZeroForm4]
  ring

end TauIsometry

end Collar

namespace Collar

section SliceCoefDecay

open SpectralEta

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)

/-- **`B_ev` lifted to the product**: a pair `(F₀, F₂)` of a `0`-form and a `2`-form on `Y × ℝ` is
sent to a pair whose slices are `B_ev` of the slices of `(F₀, F₂)` (`slices_evenB`). -/
def evenB (F : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2) :
    DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 :=
  (normal (metricHodgeStarThreeForm (productMetric h) (timeFirstOrientation h oY)
      (DifferentialForm.exteriorDerivative F.2)),
    -normal (metricHodgeStarOneForm (productMetric h) (timeFirstOrientation h oY)
        (DifferentialForm.exteriorDerivative F.1)) +
      DifferentialForm.exteriorDerivative
        (normal (metricHodgeStarTwoForm (productMetric h) (timeFirstOrientation h oY) F.2)))

omit [CompactSpace Y] in
/-- **`B_ev` commutes with slicing** through `evenB`. -/
theorem slices_evenB (F : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2) (s : ℝ) :
    evenSignatureOperator3 h oY (slice s F.1, slice s F.2) =
      (slice s (evenB h oY F).1, slice s (evenB h oY F).2) := by
  rw [evenSignatureOperator3_apply]
  refine Prod.ext ?_ ?_
  · change -metricHodgeStar3Three h oY (DifferentialForm.exteriorDerivative (slice s F.2)) =
      slice s (normal (metricHodgeStarThreeForm (productMetric h) (timeFirstOrientation h oY)
        (DifferentialForm.exteriorDerivative F.2)))
    rw [slice_normal_hodgeStarThreeForm_product, slice_exteriorDerivative]
  · change metricHodgeStar3One h oY (DifferentialForm.exteriorDerivative (slice s F.1)) +
        DifferentialForm.exteriorDerivative (metricHodgeStar3Two h oY (slice s F.2)) =
      slice s (-normal (metricHodgeStarOneForm (productMetric h) (timeFirstOrientation h oY)
          (DifferentialForm.exteriorDerivative F.1)) +
        DifferentialForm.exteriorDerivative
          (normal (metricHodgeStarTwoForm (productMetric h) (timeFirstOrientation h oY) F.2)))
    rw [slice_add, slice_neg, slice_normal_hodgeStarOneForm_product, neg_neg,
      slice_exteriorDerivative, slice_exteriorDerivative, slice_normal_hodgeStarTwoForm_product]

omit [CompactSpace Y] in
/-- `B_ev^N` of the slices are the slices of `evenB^N`. -/
theorem iterate_slices_evenB (N : ℕ) (F : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2) (s : ℝ) :
    (evenSignatureOperator3 h oY)^[N] (slice s F.1, slice s F.2) =
      (slice s ((evenB h oY)^[N] F).1, slice s ((evenB h oY)^[N] F).2) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [Function.iterate_succ_apply', ih, slices_evenB, Function.iterate_succ_apply']

private local instance : MeasurableSpace Y := borel Y
private local instance : BorelSpace Y := ⟨rfl⟩

include oY in
/-- **Uniform `L²` bound of slices over a compact set of times.** -/
theorem exists_metricFormL2Inner_slice_le {k : ℕ}
    (w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k) {L : Set ℝ} (hL : IsCompact L) :
    ∃ C, ∀ s ∈ L, metricFormL2Inner h (slice s w) (slice s w) ≤ C := by
  have : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts h
  have : IsFiniteMeasure (riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h) := inferInstance
  have hc : Continuous fun p : Y × ℝ =>
      metricExteriorInnerAt (productMetric h) p (w p) (w p) :=
    (contMDiff_metricExteriorInnerAt (productMetric h) w w).continuous
  obtain ⟨C₀, hC₀⟩ := (isCompact_univ.prod hL).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨C₀ * (riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h).real univ, fun s hs => ?_⟩
  unfold metricFormL2Inner
  calc ∫ y, metricExteriorInnerAt h y (slice s w y) (slice s w y)
        ∂riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h
      ≤ ∫ _y, C₀ ∂riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h :=
        integral_mono
          ((contMDiff_metricExteriorInnerAt h (slice s w) (slice s w)).continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          (integrable_const _) fun y => by
            refine (metricExteriorInnerAt_slice_le h oY w y s).trans ?_
            have := hC₀ (y, s) ⟨mem_univ _, hs⟩
            exact (le_abs_self _).trans (Real.norm_eq_abs _ ▸ this)
    _ = C₀ * (riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h).real univ := by
        rw [integral_const, smul_eq_mul, mul_comm]

/-- **Uniform polynomial decay of slice coefficients**: for every `N` there is `K` with
`|λᵢ|ᴺ |⟨ξᵢ, (F₀, F₂)|_s⟩| ≤ K` for all modes `i` and `s ∈ L`. -/
theorem exists_abs_evenCoef_slice_le (F : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2) {L : Set ℝ} (hL : IsCompact L) (N : ℕ) :
    ∃ K, ∀ i, ∀ s ∈ L, |evenSigEigenvalue h oY i| ^ N *
      |inner ℝ (evenSigBasis h oY i) (evenFormToL2 h (slice s F.1, slice s F.2))| ≤ K := by
  obtain ⟨C₀, hC₀⟩ := exists_metricFormL2Inner_slice_le h oY ((evenB h oY)^[N] F).1 hL
  obtain ⟨C₂, hC₂⟩ := exists_metricFormL2Inner_slice_le h oY ((evenB h oY)^[N] F).2 hL
  refine ⟨Real.sqrt (C₀ + C₂), fun i s hs => ?_⟩
  refine (abs_evenCoef_le h oY i _ N).trans ?_
  rw [iterate_slices_evenB]
  set v := evenFormToL2 h (slice s ((evenB h oY)^[N] F).1, slice s ((evenB h oY)^[N] F).2)
  have hv : ‖v‖ ^ 2 ≤ C₀ + C₂ := by
    rw [← real_inner_self_eq_norm_sq, inner_evenFormToL2]
    exact add_le_add (hC₀ s hs) (hC₂ s hs)
  rw [← Real.sqrt_sq (norm_nonneg v)]
  exact Real.sqrt_le_sqrt hv

end SliceCoefDecay

end Collar

namespace Collar

section SliceCoefSummable

open SpectralEta

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)

private theorem dd_scalar_bound {l c₀ σ' K a : ℝ} {M N : ℕ} (hc₀ : 0 < c₀) (hl : c₀ ≤ l)
    (hN : (M : ℝ) + σ' ≤ N) (hci : l ^ N * a ≤ K) (ha : 0 ≤ a) :
    a * (1 + l) ^ M ≤ K * (1 / c₀ + 1) ^ M * c₀ ^ ((M : ℝ) - N + σ') * l ^ (-σ') := by
  have hlpos : 0 < l := lt_of_lt_of_le hc₀ hl
  have he0 : (M : ℝ) - N + σ' ≤ 0 := by linarith
  have h1 : 1 + l ≤ (1 / c₀ + 1) * l := by
    rw [add_mul, one_div, inv_mul_eq_div, one_mul]
    have : 1 ≤ l / c₀ := (one_le_div hc₀).mpr hl
    linarith
  have h2 : (1 + l) ^ M ≤ (1 / c₀ + 1) ^ M * l ^ M := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h1 M
  have h3 : (l : ℝ) ^ M = l ^ (-σ') * l ^ ((M : ℝ) - N + σ') * l ^ N := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add hlpos, ← Real.rpow_add hlpos]
    congr 1
    ring
  have h4 : l ^ ((M : ℝ) - N + σ') ≤ c₀ ^ ((M : ℝ) - N + σ') :=
    Real.rpow_le_rpow_of_nonpos hc₀ hl he0
  have hlσ : 0 ≤ l ^ (-σ') := Real.rpow_nonneg hlpos.le _
  have hle : 0 ≤ l ^ ((M : ℝ) - N + σ') := Real.rpow_nonneg hlpos.le _
  have hD : 0 ≤ (1 / c₀ + 1) ^ M := by positivity
  have hK : 0 ≤ K := le_trans (by positivity) hci
  calc a * (1 + l) ^ M ≤ a * ((1 / c₀ + 1) ^ M * l ^ M) := mul_le_mul_of_nonneg_left h2 ha
    _ = (1 / c₀ + 1) ^ M * l ^ (-σ') * l ^ ((M : ℝ) - N + σ') * (l ^ N * a) := by rw [h3]; ring
    _ ≤ (1 / c₀ + 1) ^ M * l ^ (-σ') * c₀ ^ ((M : ℝ) - N + σ') * K := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left h4 (by positivity)) hci
          (by positivity) (by positivity)
    _ = K * (1 / c₀ + 1) ^ M * c₀ ^ ((M : ℝ) - N + σ') * l ^ (-σ') := by ring

/-- **Uniform summable domination of slice coefficients**: for a pair `F` of forms on `Y × ℝ`,
a compact set `L` of times and `M`, there are summable `bᵢ ≥ 0` with
`|⟨ξᵢ, F|_s⟩| (1 + |λᵢ|)ᴹ ≤ bᵢ` for all `s ∈ L`. -/
theorem exists_summable_evenCoef_slice (F : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2) {L : Set ℝ} (hL : IsCompact L) (M : ℕ) :
    ∃ b : evenSigIdx h oY → ℝ, Summable b ∧ (∀ i, 0 ≤ b i) ∧ ∀ i, ∀ s ∈ L,
      |inner ℝ (evenSigBasis h oY i) (evenFormToL2 h (slice s F.1, slice s F.2))| *
        (1 + |evenSigEigenvalue h oY i|) ^ M ≤ b i := by
  classical
  obtain ⟨c₀, hc₀, hgap⟩ := (evenSigEigenvalue_spec h oY).2.2.2.1
  obtain ⟨σ', hσ', hsum⟩ := (evenSigEigenvalue_spec h oY).2.2.2.2
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = M + ⌈σ'⌉₊ := ⟨_, rfl⟩
  have hN : (M : ℝ) + σ' ≤ (N : ℝ) := by
    have := Nat.le_ceil σ'
    rw [hNdef]
    push_cast
    linarith
  obtain ⟨K, hK⟩ := exists_abs_evenCoef_slice_le h oY F hL N
  obtain ⟨K₀, hK₀⟩ := exists_abs_evenCoef_slice_le h oY F hL 0
  obtain ⟨K', hKK', hK'0⟩ : ∃ K', K ≤ K' ∧ 0 ≤ K' := ⟨max K 0, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨K₀', hKK₀', hK₀'0⟩ : ∃ K₀', K₀ ≤ K₀' ∧ 0 ≤ K₀' :=
    ⟨max K₀ 0, le_max_left _ _, le_max_right _ _⟩
  have hZfin : {i | evenSigEigenvalue h oY i = 0}.Finite :=
    ((evenSigEigenvalue_spec h oY).2.2.1 0).subset fun i hi => by
      simp only [Set.mem_ofPred_eq] at hi ⊢
      rw [hi, abs_zero]
  obtain ⟨D, hDdef⟩ : ∃ D, D = K' * (1 / c₀ + 1) ^ M * c₀ ^ ((M : ℝ) - N + σ') := ⟨_, rfl⟩
  have hD : 0 ≤ D := by rw [hDdef]; positivity
  refine ⟨fun i => D * |evenSigEigenvalue h oY i| ^ (-σ') +
      (if evenSigEigenvalue h oY i = 0 then K₀' else 0), ?_, fun i => ?_, fun i s hs => ?_⟩
  · refine (hsum.mul_left D).add ?_
    refine summable_of_ne_finset_zero (s := hZfin.toFinset) fun i hi => ?_
    have : evenSigEigenvalue h oY i ≠ 0 := by
      intro h0
      exact hi (hZfin.mem_toFinset.mpr h0)
    exact ite_eq_right_of_eq_false _ _ (eq_false this)
  · have : 0 ≤ (if evenSigEigenvalue h oY i = 0 then K₀' else 0) := by
      split_ifs
      · exact hK₀'0
      · exact le_rfl
    have : 0 ≤ D * |evenSigEigenvalue h oY i| ^ (-σ') :=
      mul_nonneg hD (Real.rpow_nonneg (abs_nonneg _) _)
    linarith
  · beta_reduce
    have hD' : 0 ≤ D * |evenSigEigenvalue h oY i| ^ (-σ') :=
      mul_nonneg hD (Real.rpow_nonneg (abs_nonneg _) _)
    split_ifs with h0
    · have e1 : |inner ℝ (evenSigBasis h oY i) (evenFormToL2 h (slice s F.1, slice s F.2))| ≤
          K₀' := by
        have := hK₀ i s hs
        rw [pow_zero, one_mul] at this
        exact this.trans hKK₀'
      have hle : (1 + |evenSigEigenvalue h oY i|) ^ M = 1 := by
        rw [h0, abs_zero, add_zero, one_pow]
      rw [hle, mul_one]
      exact e1.trans (le_add_of_nonneg_left hD')
    · rw [add_zero, hDdef]
      exact dd_scalar_bound hc₀ ((hgap i).resolve_left h0) hN ((hK i s hs).trans hKK')
        (abs_nonneg _)

end SliceCoefSummable

end Collar

end IndexTheory

import IndexTheory.Geometry.APSCylinderWhitneyKernel
import IndexTheory.Geometry.APSHalfCylinderSolutions

/-!
# Column integrals of the APS cylinder kernels

Assuming a heat-diagonal bound `Σ e^{-λ²t}|φ(y)|² ≤ D t^{-γ}` on the boundary, the column integrals
of the even and odd APS cylinder kernels are `O(t^{-γ/2})`, by orthogonality of the eigenforms.
-/
noncomputable section
open Set Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology BigOperators

namespace IndexTheory

/-! ### `L¹` bounds for finite eigenform combinations (collar column bound, (P2w)) -/

namespace Collar

section EigenL1

open SpectralEta

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)

private local instance : MeasurableSpace Y := borel Y
private local instance : BorelSpace Y := ⟨rfl⟩

/-- `∫_Y |u|² = ‖u‖²_{L²}` for even pairs, through the `L²` realization. -/
theorem integral_pairDensity_eq (u : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 2) :
    ∫ y, pairDensity h u y ∂riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h =
      inner ℝ (evenFormToL2 h u) (evenFormToL2 h u) := by
  rw [inner_evenFormToL2]
  unfold pairDensity metricFormL2Inner
  exact integral_add (integrable_metricExteriorInnerAt h _ _) (integrable_metricExteriorInnerAt h _ _)

/-- **Orthonormal `L¹` bound**: for finitely many coefficients,
`∫_Y |Σᵢ cᵢ φᵢ| ≤ √vol(Y) · (Σᵢ cᵢ²)^{1/2}` for the chosen orthonormal eigenforms `φᵢ` of `B_ev`. -/
theorem integral_sqrt_pairDensity_sum_le (s : Finset (evenSigIdx h oY)) (c : evenSigIdx h oY → ℝ) :
    ∫ y, √(pairDensity h (∑ i ∈ s, c i • evenSigForm h oY i) y)
        ∂riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h ≤
      √((riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h) univ).toReal * √(∑ i ∈ s, c i ^ 2) := by
  have : IsFiniteMeasure (riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := 𝓡 3) (M := Y) h
  set u := ∑ i ∈ s, c i • evenSigForm h oY i with hu
  set ρ : Y → ℝ := fun y => pairDensity h u y with hρ
  have hρ0 : ∀ y, 0 ≤ ρ y := fun y => pairDensity_nonneg h u y
  have hρc : Continuous ρ :=
    ((contMDiff_metricExteriorInnerAt h u.1 u.1).continuous.add
      (contMDiff_metricExteriorInnerAt h u.2 u.2).continuous)
  have hsc : Continuous fun y => √(ρ y) := hρc.sqrt
  obtain ⟨B, hB⟩ : ∃ B, ∀ y, ‖√(ρ y)‖ ≤ B := by
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hsc.continuousOn
    exact ⟨B, fun y => hB y (mem_univ y)⟩
  have hL2 : inner ℝ (evenFormToL2 h u) (evenFormToL2 h u) = ∑ i ∈ s, c i ^ 2 := by
    have hmap : evenFormToL2 h u = ∑ i ∈ s, c i • evenSigBasis h oY i := by
      rw [hu, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, (evenSigEigenvalue_spec h oY).1 i]
    rw [hmap, (evenSigBasis h oY).orthonormal.inner_sum c c s]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [conj_trivial, sq]
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h)
    (p := 2) (q := 2) Real.HolderConjugate.two_two (f := fun _ => (1 : ℝ))
    (g := fun y => √(ρ y)) (Filter.Eventually.of_forall fun _ => zero_le_one)
    (Filter.Eventually.of_forall fun y => Real.sqrt_nonneg _)
    (memLp_const 1) (MemLp.of_bound hsc.aestronglyMeasurable B (Filter.Eventually.of_forall hB))
  simp only [one_mul, Real.one_rpow, integral_const, smul_eq_mul, mul_one] at hH
  have hsq : ∀ y, √(ρ y) ^ (2 : ℝ) = ρ y := fun y => by
    rw [Real.rpow_two, Real.sq_sqrt (hρ0 y)]
  simp only [hsq] at hH
  rw [integral_pairDensity_eq, hL2] at hH
  refine hH.trans (le_of_eq ?_)
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, measureReal_def]

variable (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y)

omit [T2Space Y] [CompactSpace Y] in
theorem pairCovec_add (φ ψ : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 2) (y : Y) :
    WY.pairCovec h (φ + ψ) y = WY.pairCovec h φ y + WY.pairCovec h ψ y := by
  refine ContinuousLinearMap.ext fun β => ?_
  simp only [Whitney.Data.pairCovec, FunLike.coe_add, Pi.add_apply,
    ContinuousLinearMap.comp_apply, Whitney.Data.formCovec_apply, Prod.fst_add, Prod.snd_add,
    DifferentialForm.add_apply]
  erw [metricExteriorInnerAt_add_left h y (φ.1 y) (ψ.1 y),
    metricExteriorInnerAt_add_left h y (φ.2 y) (ψ.2 y)]
  ring

omit [T2Space Y] [CompactSpace Y] in
theorem pairCovec_smul (c : ℝ) (φ : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 2)
    (y : Y) : WY.pairCovec h (c • φ) y = c • WY.pairCovec h φ y := by
  refine ContinuousLinearMap.ext fun β => ?_
  simp only [Whitney.Data.pairCovec, FunLike.coe_add, Pi.add_apply,
    ContinuousLinearMap.comp_apply, Whitney.Data.formCovec_apply, Prod.smul_fst, Prod.smul_snd,
    DifferentialForm.smul_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  erw [metricExteriorInnerAt_smul_left h y c (φ.1 y),
    metricExteriorInnerAt_smul_left h y c (φ.2 y)]
  ring

omit [T2Space Y] [CompactSpace Y] in
theorem pairCovec_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (φ : ι → DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 2) (y : Y) :
    WY.pairCovec h (∑ i ∈ s, c i • φ i) y = ∑ i ∈ s, c i • WY.pairCovec h (φ i) y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty,
      show (0 : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 2) =
        (0 : ℝ) • (0 : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 2) from
        (zero_smul ℝ _).symm, pairCovec_smul, zero_smul]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, pairCovec_add, pairCovec_smul, ih]

/-- **`L¹` bound for an eigenform series of covectors**: if `‖aᵢ • P_{φᵢ}(y)‖ ≤ mᵢ` with `m`
summable and `Σ aᵢ² < ∞`, then `∫_Y ‖Σᵢ aᵢ P_{φᵢ}(y)‖ ≤ C √vol(Y) (Σ aᵢ²)^{1/2}`, where
`P_φ = pairCovec φ` and `C` is a uniform covector bound. -/
theorem integral_norm_tsum_pairCovec_le {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ (φ : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 2) (y : Y),
      ‖WY.pairCovec h φ y‖ ≤ C * √(metricExteriorInnerAt h y (φ.1 y) (φ.1 y) +
        metricExteriorInnerAt h y (φ.2 y) (φ.2 y)))
    (a m : evenSigIdx h oY → ℝ) (hm : Summable m)
    (hdom : ∀ i y, ‖a i • WY.pairCovec h (evenSigForm h oY i) y‖ ≤ m i)
    (ha2 : Summable fun i => a i ^ 2) :
    ∫ y, ‖∑' i, a i • WY.pairCovec h (evenSigForm h oY i) y‖
        ∂riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h ≤
      C * (√((riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h) univ).toReal *
        √(∑' i, a i ^ 2)) := by
  have : IsFiniteMeasure (riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := 𝓡 3) (M := Y) h
  have : Countable (evenSigIdx h oY) := countable_evenSigIdx h oY
  set μ := riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h
  set F : Finset (evenSigIdx h oY) → Y → ℝ := fun s y =>
    ‖∑ i ∈ s, a i • WY.pairCovec h (evenSigForm h oY i) y‖ with hF
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := μ)
    (l := Filter.atTop) (F := F)
    (f := fun y => ‖∑' i, a i • WY.pairCovec h (evenSigForm h oY i) y‖)
    (fun _ => ∑' i, m i)
    (Filter.Eventually.of_forall fun s =>
      ((continuous_finsetSum s fun i _ =>
        (WY.continuous_pairCovec h (evenSigForm h oY i)).const_smul (a i)).norm).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun s => Filter.Eventually.of_forall fun y => by
      simp only [hF, norm_norm]
      exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hdom i y).trans
        (hm.sum_le_tsum s fun i _ => (norm_nonneg _).trans (hdom i y))))
    (integrable_const _)
    (Filter.Eventually.of_forall fun y =>
      Filter.Tendsto.norm (Summable.of_norm_bounded hm fun i => hdom i y).hasSum)
  refine le_of_tendsto' hlim fun s => ?_
  have hpt : ∀ y, F s y ≤ C * √(pairDensity h (∑ i ∈ s, a i • evenSigForm h oY i) y) :=
    fun y => by
      simp only [hF]
      rw [← pairCovec_sum]
      exact hC _ y
  have hsq : √(∑ i ∈ s, a i ^ 2) ≤ √(∑' i, a i ^ 2) :=
    Real.sqrt_le_sqrt (ha2.sum_le_tsum s fun i _ => sq_nonneg _)
  calc ∫ y, F s y ∂μ ≤ ∫ y, C * √(pairDensity h (∑ i ∈ s, a i • evenSigForm h oY i) y) ∂μ := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => norm_nonneg _) ?_
          (Filter.Eventually.of_forall hpt)
        refine Integrable.const_mul ?_ C
        exact (((contMDiff_metricExteriorInnerAt h _ _).continuous.add
          (contMDiff_metricExteriorInnerAt h _ _).continuous).sqrt).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    _ = C * ∫ y, √(pairDensity h (∑ i ∈ s, a i • evenSigForm h oY i) y) ∂μ := integral_const_mul _ _
    _ ≤ C * (√(μ univ).toReal * √(∑ i ∈ s, a i ^ 2)) :=
        mul_le_mul_of_nonneg_left (integral_sqrt_pairDensity_sum_le h oY s a) hC0
    _ ≤ C * (√(μ univ).toReal * √(∑' i, a i ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)) hC0

end EigenL1

end Collar

/-! #### Operator norms through coordinates, and the `L¹` column bound of an even mode series -/

section CoordNorm

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The coordinate functionals of the chosen basis of a finite-dimensional space. -/
def finCoord (m : Fin (Module.finrank ℝ F)) : F →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ((Module.finBasis ℝ F).coord m)

/-- **Operator norms through coordinates**: `‖T‖ ≤ C Σₘ ‖cₘ ∘ T‖`. -/
theorem exists_opNorm_le_sum_finCoord :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : E →L[ℝ] F, ‖T‖ ≤ C * ∑ m, ‖(finCoord (F := F) m).comp T‖ := by
  set b := Module.finBasis ℝ F
  refine ⟨∑ m, ‖b m‖, Finset.sum_nonneg fun m _ => norm_nonneg _, fun T => ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Finset.sum_nonneg fun m _ =>
    norm_nonneg _) (Finset.sum_nonneg fun m _ => norm_nonneg _)) fun v => ?_
  have hrep : T v = ∑ m, (finCoord (F := F) m (T v)) • b m := (b.sum_repr (T v)).symm
  rw [hrep]
  refine (norm_sum_le _ _).trans ?_
  have hm : ∀ m, ‖(finCoord (F := F) m (T v)) • b m‖ ≤
      ‖b m‖ * ((∑ m', ‖(finCoord (F := F) m').comp T‖) * ‖v‖) := fun m => by
    rw [norm_smul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have h1 : ‖finCoord (F := F) m (T v)‖ ≤ ‖(finCoord (F := F) m).comp T‖ * ‖v‖ :=
      ((finCoord (F := F) m).comp T).le_opNorm v
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact Finset.single_le_sum (f := fun m' => ‖(finCoord (F := F) m').comp T‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ m)
  refine (Finset.sum_le_sum fun m _ => hm m).trans (le_of_eq ?_)
  rw [← Finset.sum_mul, mul_assoc]

end CoordNorm

namespace Collar

section EvenSeriesL1

open SpectralEta

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y)

private local instance : MeasurableSpace Y := borel Y
private local instance : BorelSpace Y := ⟨rfl⟩

private local instance p2FinDim (n k : ℕ) :
    FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
    (Module.finBasis ℝ (EuclideanSpace ℝ (Fin n)))).finiteDimensional_of_finite

private local instance p2EvenFin (n : ℕ) : FiniteDimensional ℝ (Whitney.Data.EvenFibre n) :=
  inferInstanceAs (FiniteDimensional ℝ
    ((EuclideanSpace ℝ (Fin n) [⋀^Fin 0]→L[ℝ] ℝ) × (EuclideanSpace ℝ (Fin n) [⋀^Fin 2]→L[ℝ] ℝ)))

/-- **`L¹` column bound of an even mode series** (at fixed `u, u'`, coefficients `aᵢ`):
`∫_Y ‖Σᵢ aᵢ P_{φᵢ}(y') ⊗ V_{φᵢ}(y)‖ dy' ≤ A (Σᵢ aᵢ² |φᵢ(y)|²)^{1/2}`. -/
theorem exists_integral_norm_modeKernelSeries_le :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (a m : evenSigIdx h oY → ℝ), Summable m →
      ∀ y : Y, (∀ i y', |a i| * (‖WY.pairCovec h (evenSigForm h oY i) y'‖ *
          ‖WY.pairVec (evenSigForm h oY i) y‖) ≤ m i) →
      Summable (fun i => a i ^ 2 * pairDensity h (evenSigForm h oY i) y) →
      ∫ y', ‖∑' i, WY.modeKernelTerm h (a i) (evenSigForm h oY i) y y'‖
          ∂riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h ≤
        A * √(∑' i, a i ^ 2 * pairDensity h (evenSigForm h oY i) y) := by
  have : IsFiniteMeasure (riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := 𝓡 3) (M := Y) h
  obtain ⟨C₁, hC₁, hT⟩ := exists_opNorm_le_sum_finCoord (E := Whitney.Data.EvenFibre WY.n)
    (F := Whitney.Data.EvenFibre WY.n)
  obtain ⟨Cc, hCc, hcov⟩ := WY.exists_norm_pairCovec_le h
  obtain ⟨Cv, hCv, hvec⟩ := WY.exists_norm_pairVec_le h
  set V := √((riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h) univ).toReal
  set Kc := ∑ m, ‖finCoord (F := Whitney.Data.EvenFibre WY.n) m‖
  refine ⟨C₁ * (Kc * (Cc * (V * Cv))), by positivity, fun a mm hmm y hdom ha2 => ?_⟩
  set φ := evenSigForm h oY
  have hterm : ∀ i y', ‖WY.modeKernelTerm h (a i) (φ i) y y'‖ ≤ mm i := fun i y' => by
    rw [WY.norm_modeKernelTerm, WY.norm_pairKernel]
    exact hdom i y'
  have hsumT : ∀ y', Summable fun i => WY.modeKernelTerm h (a i) (φ i) y y' := fun y' =>
    Summable.of_norm_bounded hmm fun i => hterm i y'
  -- coordinates of the series
  have hcoord : ∀ m y', (finCoord (F := Whitney.Data.EvenFibre WY.n) m).comp
      (∑' i, WY.modeKernelTerm h (a i) (φ i) y y') =
      ∑' i, (a i * finCoord (F := Whitney.Data.EvenFibre WY.n) m (WY.pairVec (φ i) y)) •
        WY.pairCovec h (φ i) y' := fun m y' => by
    rw [← ContinuousLinearMap.compL_apply, ContinuousLinearMap.map_tsum _ (hsumT y')]
    refine tsum_congr fun i => ?_
    refine ContinuousLinearMap.ext fun β => ?_
    simp only [ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply,
      Whitney.Data.modeKernelTerm, ContinuousLinearMap.smulRight_apply, map_smul, smul_eq_mul,
      FunLike.coe_smul, Pi.smul_apply]
    ring
  have hcm : ∀ m, ∫ y', ‖(finCoord (F := Whitney.Data.EvenFibre WY.n) m).comp
      (∑' i, WY.modeKernelTerm h (a i) (φ i) y y')‖
        ∂riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h ≤
      Cc * (V * (‖finCoord (F := Whitney.Data.EvenFibre WY.n) m‖ * Cv *
        √(∑' i, a i ^ 2 * pairDensity h (φ i) y))) := fun m => by
    set c := finCoord (F := Whitney.Data.EvenFibre WY.n) m
    have heq : ∀ y', ‖c.comp (∑' i, WY.modeKernelTerm h (a i) (φ i) y y')‖ =
        ‖∑' i, (a i * c (WY.pairVec (φ i) y)) • WY.pairCovec h (φ i) y'‖ := fun y' => by
      rw [hcoord m y']
    rw [integral_congr_ae (Filter.Eventually.of_forall heq)]
    have hdom' : ∀ i y', ‖(a i * c (WY.pairVec (φ i) y)) • WY.pairCovec h (φ i) y'‖ ≤
        ‖c‖ * mm i := fun i y' => by
      rw [norm_smul, norm_mul, Real.norm_eq_abs]
      calc |a i| * ‖c (WY.pairVec (φ i) y)‖ * ‖WY.pairCovec h (φ i) y'‖
          ≤ |a i| * (‖c‖ * ‖WY.pairVec (φ i) y‖) * ‖WY.pairCovec h (φ i) y'‖ := by
            gcongr
            exact c.le_opNorm _
        _ = ‖c‖ * (|a i| * (‖WY.pairCovec h (φ i) y'‖ * ‖WY.pairVec (φ i) y‖)) := by ring
        _ ≤ ‖c‖ * mm i := mul_le_mul_of_nonneg_left (hdom i y') (norm_nonneg _)
    have hsq : ∀ i, (a i * c (WY.pairVec (φ i) y)) ^ 2 ≤
        (‖c‖ * Cv) ^ 2 * (a i ^ 2 * pairDensity h (φ i) y) := fun i => by
      have h1 : |c (WY.pairVec (φ i) y)| ≤ ‖c‖ * (Cv * √(pairDensity h (φ i) y)) :=
        (c.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hvec _ y) (norm_nonneg _))
      have h2 : c (WY.pairVec (φ i) y) ^ 2 ≤ (‖c‖ * (Cv * √(pairDensity h (φ i) y))) ^ 2 :=
        sq_le_sq' (by linarith [abs_le.mp h1]) (abs_le.mp h1).2
      rw [mul_pow, mul_pow, Real.sq_sqrt (pairDensity_nonneg h _ y)] at h2
      rw [mul_pow]
      nlinarith [sq_nonneg (a i), pairDensity_nonneg h (φ i) y, sq_nonneg (‖c‖ * Cv)]
    have hsum2 : Summable fun i => (a i * c (WY.pairVec (φ i) y)) ^ 2 :=
      Summable.of_nonneg_of_le (fun i => sq_nonneg _) hsq (ha2.mul_left _)
    have hL := integral_norm_tsum_pairCovec_le h oY WY hCc hcov
      (fun i => a i * c (WY.pairVec (φ i) y)) (fun i => ‖c‖ * mm i) (hmm.mul_left _) hdom' hsum2
    refine hL.trans ?_
    have hts : ∑' i, (a i * c (WY.pairVec (φ i) y)) ^ 2 ≤
        (‖c‖ * Cv) ^ 2 * ∑' i, a i ^ 2 * pairDensity h (φ i) y := by
      rw [← tsum_mul_left]
      exact hsum2.tsum_le_tsum hsq (ha2.mul_left _)
    have hsqrt : √(∑' i, (a i * c (WY.pairVec (φ i) y)) ^ 2) ≤
        ‖c‖ * Cv * √(∑' i, a i ^ 2 * pairDensity h (φ i) y) := by
      calc √(∑' i, (a i * c (WY.pairVec (φ i) y)) ^ 2)
          ≤ √((‖c‖ * Cv) ^ 2 * ∑' i, a i ^ 2 * pairDensity h (φ i) y) := Real.sqrt_le_sqrt hts
        _ = ‖c‖ * Cv * √(∑' i, a i ^ 2 * pairDensity h (φ i) y) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg _)) hCc
  -- continuity for integrability
  have hcontS : Continuous fun y' => ∑' i, WY.modeKernelTerm h (a i) (φ i) y y' := by
    refine continuous_tsum (fun i => ?_) hmm fun i y' => hterm i y'
    exact (ContinuousLinearMap.smulRightL ℝ (Whitney.Data.EvenFibre WY.n)
      (Whitney.Data.EvenFibre WY.n)).continuous₂.comp
        ((WY.continuous_pairCovec h (φ i)).prodMk continuous_const)
  have hint : ∀ m, Integrable (fun y' => ‖(finCoord (F := Whitney.Data.EvenFibre WY.n) m).comp
      (∑' i, WY.modeKernelTerm h (a i) (φ i) y y')‖)
        (riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h) := fun m =>
    ((continuous_const.clm_comp hcontS).norm).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc ∫ y', ‖∑' i, WY.modeKernelTerm h (a i) (φ i) y y'‖
          ∂riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h
      ≤ ∫ y', C₁ * ∑ m, ‖(finCoord (F := Whitney.Data.EvenFibre WY.n) m).comp
          (∑' i, WY.modeKernelTerm h (a i) (φ i) y y')‖
          ∂riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          ((integrable_finsetSum _ fun m _ => hint m).const_mul _)
          (Filter.Eventually.of_forall fun y' => hT _)
    _ = C₁ * ∑ m, ∫ y', ‖(finCoord (F := Whitney.Data.EvenFibre WY.n) m).comp
          (∑' i, WY.modeKernelTerm h (a i) (φ i) y y')‖
          ∂riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h := by
        rw [integral_const_mul, integral_finsetSum _ fun m _ => hint m]
    _ ≤ C₁ * ∑ m, Cc * (V * (‖finCoord (F := Whitney.Data.EvenFibre WY.n) m‖ * Cv *
          √(∑' i, a i ^ 2 * pairDensity h (φ i) y))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => hcm m) hC₁
    _ = C₁ * (Kc * (Cc * (V * Cv))) * √(∑' i, a i ^ 2 * pairDensity h (φ i) y) := by
        simp only [Kc, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => ?_
        ring

end EvenSeriesL1

end Collar

namespace Collar

section CylinderColumn

open SpectralEta

theorem setIntegral_gauss_shift_le {t : ℝ} (ht : 0 < t) (u : ℝ) :
    ∫ v in Ici (0 : ℝ), Real.exp (-(u - v) ^ 2 / (4 * t)) ≤ Real.sqrt (4 * Real.pi * t) := by
  have hb : 0 < 1 / (4 * t) := by positivity
  have hint : Integrable fun v : ℝ => Real.exp (-(u - v) ^ 2 / (4 * t)) := by
    have := (integrable_exp_neg_mul_sq hb).comp_sub_left u
    refine this.congr (Filter.Eventually.of_forall fun v => ?_)
    simp only
    congr 1
    ring
  refine (setIntegral_le_integral hint (Filter.Eventually.of_forall fun v =>
    (Real.exp_pos _).le)).trans (le_of_eq ?_)
  have h1 : ∫ v : ℝ, Real.exp (-(u - v) ^ 2 / (4 * t)) =
      ∫ w : ℝ, Real.exp (-(1 / (4 * t)) * w ^ 2) := by
    rw [← integral_sub_left_eq_self (fun w : ℝ => Real.exp (-(1 / (4 * t)) * w ^ 2)) (μ := volume) u]
    congr 1
    funext v
    congr 1
    ring
  rw [h1, integral_gaussian]
  congr 1
  field_simp

theorem mul_exp_neg_mul_le {x t : ℝ} (ht : 0 < t) :
    x * Real.exp (-(x * t)) ≤ 1 / t := by
  have h1 : x * t ≤ Real.exp (x * t) := by
    have := Real.add_one_le_exp (x * t)
    linarith
  rw [Real.exp_neg, le_div_iff₀ ht]
  have he := Real.exp_pos (x * t)
  calc x * (Real.exp (x * t))⁻¹ * t = (x * t) * (Real.exp (x * t))⁻¹ := by ring
    _ ≤ Real.exp (x * t) * (Real.exp (x * t))⁻¹ :=
        mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr he.le)
    _ = 1 := mul_inv_cancel₀ he.ne'

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y)

private local instance : MeasurableSpace Y := borel Y
private local instance : BorelSpace Y := ⟨rfl⟩

/-- The (weighted) heat diagonal of `B²` on `Y`: `Σᵢ e^{-λᵢ² t} |φᵢ(y)|² ≤ D t^{-γ}` for
`0 < t ≤ 1` (expected `γ = 3/2`; any `γ < 2` gives an integrable collar column bound). -/
def HeatDiagonalBound (D γ : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ y : Y,
    Summable (fun i => Real.exp (-(evenSigEigenvalue h oY i ^ 2) * t) *
      pairDensity h (evenSigForm h oY i) y) ∧
    ∑' i, Real.exp (-(evenSigEigenvalue h oY i ^ 2) * t) * pairDensity h (evenSigForm h oY i) y ≤
      D * t ^ (-γ)

private theorem cc_coef_sq_le (lam : ℝ) {t : ℝ} (ht : 0 < t) :
    ((2 / Real.sqrt (4 * Real.pi * t) + 2 * |lam|) * Real.exp (-(lam ^ 2) * t)) ^ 2 ≤
      11 / t * Real.exp (-(lam ^ 2) * t) := by
  have hs : Real.sqrt (4 * Real.pi * t) ^ 2 = 4 * Real.pi * t := Real.sq_sqrt (by positivity)
  have hsp : 0 < Real.sqrt (4 * Real.pi * t) := Real.sqrt_pos.mpr (by positivity)
  have he : Real.exp (-(lam ^ 2) * t) ^ 2 = Real.exp (-(lam ^ 2) * t) * Real.exp (-(lam ^ 2) * t) :=
    sq _
  have hE := Real.exp_pos (-(lam ^ 2) * t)
  have hE1 : Real.exp (-(lam ^ 2) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg lam])
  have hlamE : lam ^ 2 * Real.exp (-(lam ^ 2) * t) ≤ 1 / t := by
    have := mul_exp_neg_mul_le (x := lam ^ 2) ht
    rwa [show -(lam ^ 2 * t) = -(lam ^ 2) * t by ring] at this
  have hpi : 3 < Real.pi := Real.pi_gt_three
  -- (a + b)² ≤ 2a² + 2b²
  have hab : (2 / Real.sqrt (4 * Real.pi * t) + 2 * |lam|) ^ 2 ≤
      2 * (4 / (4 * Real.pi * t)) + 8 * lam ^ 2 := by
    have h1 : (2 / Real.sqrt (4 * Real.pi * t)) ^ 2 = 4 / (4 * Real.pi * t) := by
      rw [div_pow, hs]; norm_num
    have h2 : (2 * |lam|) ^ 2 = 4 * lam ^ 2 := by rw [mul_pow, sq_abs]; norm_num
    nlinarith [sq_nonneg (2 / Real.sqrt (4 * Real.pi * t) - 2 * |lam|)]
  have h4 : 2 * (4 / (4 * Real.pi * t)) ≤ 3 / t := by
    have : 2 * (4 / (4 * Real.pi * t)) = (2 / Real.pi) / t := by field_simp
    rw [this]
    refine div_le_div_of_nonneg_right ?_ ht.le
    rw [div_le_iff₀ Real.pi_pos]
    linarith
  calc ((2 / Real.sqrt (4 * Real.pi * t) + 2 * |lam|) * Real.exp (-(lam ^ 2) * t)) ^ 2
      = (2 / Real.sqrt (4 * Real.pi * t) + 2 * |lam|) ^ 2 * Real.exp (-(lam ^ 2) * t) ^ 2 := by
        ring
    _ ≤ (2 * (4 / (4 * Real.pi * t)) + 8 * lam ^ 2) * Real.exp (-(lam ^ 2) * t) ^ 2 :=
        mul_le_mul_of_nonneg_right hab (sq_nonneg _)
    _ ≤ (3 / t + 8 * lam ^ 2) * Real.exp (-(lam ^ 2) * t) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ = 3 / t * Real.exp (-(lam ^ 2) * t) * Real.exp (-(lam ^ 2) * t) +
          8 * (lam ^ 2 * Real.exp (-(lam ^ 2) * t)) * Real.exp (-(lam ^ 2) * t) := by ring
    _ ≤ 3 / t * Real.exp (-(lam ^ 2) * t) * 1 + 8 * (1 / t) * Real.exp (-(lam ^ 2) * t) := by
        gcongr
    _ = 11 / t * Real.exp (-(lam ^ 2) * t) := by ring

/-- **`L¹` column bound of the even APS cylinder kernel**, from a heat-diagonal bound
`Σᵢ e^{-λᵢ²t}|φᵢ(y)|² ≤ D t^{-γ}`:
`∫_{u' ≥ 0} ∫_Y ‖K^ev_t((u, y), (u', y'))‖ dy' du' ≤ A √(t^{-γ})`, `0 < t ≤ 1`, `u ≥ 0`. -/
theorem exists_integral_apsCylinderKernel_le {D γ : ℝ} (hD : 0 ≤ D)
    (hdiag : HeatDiagonalBound h oY D γ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ u : ℝ, 0 ≤ u → ∀ y : Y,
      ∫ u' in Ici (0 : ℝ), ∫ y', ‖apsCylinderKernel WY h oY t (u, y) (u', y')‖
          ∂riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h ≤ A * Real.sqrt (t ^ (-γ)) := by
  obtain ⟨A₀, hA₀, hser⟩ := exists_integral_norm_modeKernelSeries_le h oY WY
  obtain ⟨Cc, hCc, hcov⟩ := WY.exists_norm_pairCovec_le h
  obtain ⟨Cv, hCv, hvec⟩ := WY.exists_norm_pairVec_le h
  obtain ⟨K, N, -, hunif⟩ := exists_apsCylinder_offDiag_uniform_bound h oY
  refine ⟨A₀ * Real.sqrt (44 * Real.pi * D), by positivity, fun t ht ht1 u hu y => ?_⟩
  obtain ⟨Mb, hMb, -, hMb0, hMbb⟩ := hunif t ht ht1
  obtain ⟨hsum, hbound⟩ := hdiag t ht ht1 y
  set lam := evenSigEigenvalue h oY
  set φ := evenSigForm h oY
  set g : ℝ → ℝ := fun u' => Real.exp (-(u - u') ^ 2 / (4 * t)) with hg
  set Q : ℝ := 11 / t * (D * t ^ (-γ)) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  -- pointwise inner bound
  have hinner : ∀ u' : ℝ, 0 ≤ u' →
      ∫ y', ‖apsCylinderKernel WY h oY t (u, y) (u', y')‖
          ∂riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h ≤ A₀ * (g u' * Real.sqrt Q) := by
    intro u' hu'
    have hk : ∀ i, |apsHeatKernel (lam i) t u u'| ≤
        (2 / Real.sqrt (4 * Real.pi * t) + 2 * |lam i|) * Real.exp (-(lam i ^ 2) * t) * g u' :=
      fun i => abs_apsHeatKernel_le (lam i) ht hu hu'
    have hg1 : g u' ≤ 1 := Real.exp_le_one_iff.mpr (by
      have : 0 ≤ (u - u') ^ 2 / (4 * t) := by positivity
      linarith [neg_div (4 * t) ((u - u') ^ 2)])
    have hg0 : 0 ≤ g u' := (Real.exp_pos _).le
    have hk2 : ∀ i, apsHeatKernel (lam i) t u u' ^ 2 * pairDensity h (φ i) y ≤
        g u' ^ 2 * (11 / t * (Real.exp (-(lam i ^ 2) * t) * pairDensity h (φ i) y)) := fun i => by
      have h1 : apsHeatKernel (lam i) t u u' ^ 2 ≤
          ((2 / Real.sqrt (4 * Real.pi * t) + 2 * |lam i|) * Real.exp (-(lam i ^ 2) * t)) ^ 2 *
            g u' ^ 2 := by
        rw [← sq_abs, ← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hk i) 2
      have h2 := cc_coef_sq_le (lam i) ht
      have hρ := pairDensity_nonneg h (φ i) y
      calc apsHeatKernel (lam i) t u u' ^ 2 * pairDensity h (φ i) y
          ≤ ((2 / Real.sqrt (4 * Real.pi * t) + 2 * |lam i|) * Real.exp (-(lam i ^ 2) * t)) ^ 2 *
              g u' ^ 2 * pairDensity h (φ i) y := mul_le_mul_of_nonneg_right h1 hρ
        _ ≤ 11 / t * Real.exp (-(lam i ^ 2) * t) * g u' ^ 2 * pairDensity h (φ i) y := by
            gcongr
        _ = _ := by ring
    have hsum2 : Summable fun i => apsHeatKernel (lam i) t u u' ^ 2 * pairDensity h (φ i) y :=
      Summable.of_nonneg_of_le (fun i => mul_nonneg (sq_nonneg _) (pairDensity_nonneg h _ y)) hk2
        ((hsum.mul_left _).mul_left _)
    have hdom : ∀ i y', |apsHeatKernel (lam i) t u u'| *
        (‖WY.pairCovec h (φ i) y'‖ * ‖WY.pairVec (φ i) y‖) ≤ Cc * Cv * Mb i := fun i y' => by
      have hb := (hMbb i u u' y y' hu hu').1
      have he1 : Real.exp (-(u - u') ^ 2 / (4 * t)) ≤ 1 := hg1
      have hpc := hcov (φ i) y'
      have hpv := hvec (φ i) y
      have hs : Real.sqrt (pairDensity h (φ i) y') * Real.sqrt (pairDensity h (φ i) y) =
          Real.sqrt (evenModeDensity h oY i y * evenModeDensity h oY i y') := by
        rw [mul_comm, ← Real.sqrt_mul (pairDensity_nonneg h _ y)]
        rfl
      calc |apsHeatKernel (lam i) t u u'| * (‖WY.pairCovec h (φ i) y'‖ * ‖WY.pairVec (φ i) y‖)
          ≤ |apsHeatKernel (lam i) t u u'| * ((Cc * Real.sqrt (pairDensity h (φ i) y')) *
              (Cv * Real.sqrt (pairDensity h (φ i) y))) := by
            gcongr
            · exact hpc
            · exact hpv
        _ = Cc * Cv * (|apsHeatKernel (lam i) t u u'| *
              Real.sqrt (evenModeDensity h oY i y * evenModeDensity h oY i y')) := by
            rw [← hs]; ring
        _ ≤ Cc * Cv * (Mb i * 1) :=
            mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left he1 (hMb0 i)))
              (by positivity)
        _ = Cc * Cv * Mb i := by ring
    have hS := hser (fun i => apsHeatKernel (lam i) t u u') (fun i => Cc * Cv * Mb i)
      (hMb.mul_left _) y hdom hsum2
    have htsum : ∑' i, apsHeatKernel (lam i) t u u' ^ 2 * pairDensity h (φ i) y ≤ g u' ^ 2 * Q := by
      calc ∑' i, apsHeatKernel (lam i) t u u' ^ 2 * pairDensity h (φ i) y
          ≤ ∑' i, g u' ^ 2 * (11 / t * (Real.exp (-(lam i ^ 2) * t) * pairDensity h (φ i) y)) :=
            hsum2.tsum_le_tsum hk2 ((hsum.mul_left _).mul_left _)
        _ = g u' ^ 2 * (11 / t * ∑' i, Real.exp (-(lam i ^ 2) * t) * pairDensity h (φ i) y) := by
            rw [tsum_mul_left, tsum_mul_left]
        _ ≤ g u' ^ 2 * Q := by
            rw [hQ]
            gcongr
    refine hS.trans (mul_le_mul_of_nonneg_left ?_ hA₀)
    calc Real.sqrt (∑' i, apsHeatKernel (lam i) t u u' ^ 2 * pairDensity h (φ i) y)
        ≤ Real.sqrt (g u' ^ 2 * Q) := Real.sqrt_le_sqrt htsum
      _ = g u' * Real.sqrt Q := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hg0]
  -- outer integral
  have hgint : Integrable g := by
    have := (integrable_exp_neg_mul_sq (b := 1 / (4 * t)) (by positivity)).comp_sub_left u
    refine this.congr (Filter.Eventually.of_forall fun v => ?_)
    simp only [hg]
    congr 1
    ring
  calc ∫ u' in Ici (0 : ℝ), ∫ y', ‖apsCylinderKernel WY h oY t (u, y) (u', y')‖
          ∂riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h
      ≤ ∫ u' in Ici (0 : ℝ), A₀ * (g u' * Real.sqrt Q) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun u' =>
          integral_nonneg fun y' => norm_nonneg _) ?_ ?_
        · exact ((hgint.mul_const _).const_mul _).integrableOn
        · filter_upwards [ae_restrict_mem measurableSet_Ici] with u' hu'
          exact hinner u' hu'
    _ = A₀ * Real.sqrt Q * ∫ u' in Ici (0 : ℝ), g u' := by
        rw [← integral_const_mul]
        congr 1
        funext u'
        ring
    _ ≤ A₀ * Real.sqrt Q * Real.sqrt (4 * Real.pi * t) :=
        mul_le_mul_of_nonneg_left (setIntegral_gauss_shift_le ht u) (by positivity)
    _ = A₀ * Real.sqrt (44 * Real.pi * D) * Real.sqrt (t ^ (-γ)) := by
        have hrw : Real.sqrt Q * Real.sqrt (4 * Real.pi * t) =
            Real.sqrt (44 * Real.pi * D) * Real.sqrt (t ^ (-γ)) := by
          rw [← Real.sqrt_mul hQ0, ← Real.sqrt_mul (by positivity)]
          congr 1
          rw [hQ]
          field_simp
          ring
        rw [mul_assoc, hrw]
        ring

end CylinderColumn

end Collar

namespace Collar

section OddColumn

open SpectralEta

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)

private local instance : MeasurableSpace Y := borel Y
private local instance : BorelSpace Y := ⟨rfl⟩

private local instance p4FinDim (n k : ℕ) :
    FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
    (Module.finBasis ℝ (EuclideanSpace ℝ (Fin n)))).finiteDimensional_of_finite

private local instance p4OddFin (n : ℕ) : FiniteDimensional ℝ (Whitney.Data.OddFibre n) :=
  inferInstanceAs (FiniteDimensional ℝ
    ((EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ) × (EuclideanSpace ℝ (Fin n) [⋀^Fin 3]→L[ℝ] ℝ)))

/-- The orthonormal `L¹` bound for the odd eigenforms `S φᵢ` (`S` is pointwise isometric). -/
theorem integral_sqrt_oddPairDensity_sum_le (s : Finset (evenSigIdx h oY)) (c : evenSigIdx h oY → ℝ) :
    ∫ y, √(oddPairDensity h (∑ i ∈ s, c i • Collar.evenOddStar h oY (evenSigForm h oY i)) y)
        ∂riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h ≤
      √((riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h) univ).toReal * √(∑ i ∈ s, c i ^ 2) := by
  have hS : (∑ i ∈ s, c i • Collar.evenOddStar h oY (evenSigForm h oY i)) =
      Collar.evenOddStar h oY (∑ i ∈ s, c i • evenSigForm h oY i) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => (map_smul _ _ _).symm
  rw [hS]
  simp only [oddPairDensity_evenOddStar]
  exact integral_sqrt_pairDensity_sum_le h oY s c

variable (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y)

omit [T2Space Y] [CompactSpace Y] in
theorem oddPairCovec_add (φ ψ : DifferentialForm (𝓡 3) Y 1 × DifferentialForm (𝓡 3) Y 3) (y : Y) :
    WY.oddPairCovec h (φ + ψ) y = WY.oddPairCovec h φ y + WY.oddPairCovec h ψ y := by
  refine ContinuousLinearMap.ext fun β => ?_
  simp only [Whitney.Data.oddPairCovec, FunLike.coe_add, Pi.add_apply,
    ContinuousLinearMap.comp_apply, Whitney.Data.formCovec_apply, Prod.fst_add, Prod.snd_add,
    DifferentialForm.add_apply]
  erw [metricExteriorInnerAt_add_left h y (φ.1 y) (ψ.1 y),
    metricExteriorInnerAt_add_left h y (φ.2 y) (ψ.2 y)]
  ring

omit [T2Space Y] [CompactSpace Y] in
theorem oddPairCovec_smul (c : ℝ) (φ : DifferentialForm (𝓡 3) Y 1 × DifferentialForm (𝓡 3) Y 3)
    (y : Y) : WY.oddPairCovec h (c • φ) y = c • WY.oddPairCovec h φ y := by
  refine ContinuousLinearMap.ext fun β => ?_
  simp only [Whitney.Data.oddPairCovec, FunLike.coe_add, Pi.add_apply,
    ContinuousLinearMap.comp_apply, Whitney.Data.formCovec_apply, Prod.smul_fst, Prod.smul_snd,
    DifferentialForm.smul_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  erw [metricExteriorInnerAt_smul_left h y c (φ.1 y),
    metricExteriorInnerAt_smul_left h y c (φ.2 y)]
  ring

omit [T2Space Y] [CompactSpace Y] in
theorem oddPairCovec_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (φ : ι → DifferentialForm (𝓡 3) Y 1 × DifferentialForm (𝓡 3) Y 3) (y : Y) :
    WY.oddPairCovec h (∑ i ∈ s, c i • φ i) y = ∑ i ∈ s, c i • WY.oddPairCovec h (φ i) y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty,
      show (0 : DifferentialForm (𝓡 3) Y 1 × DifferentialForm (𝓡 3) Y 3) =
        (0 : ℝ) • (0 : DifferentialForm (𝓡 3) Y 1 × DifferentialForm (𝓡 3) Y 3) from
        (zero_smul ℝ _).symm, oddPairCovec_smul, zero_smul]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, oddPairCovec_add, oddPairCovec_smul, ih]

/-- **`L¹` bound for an eigenform series of covectors**: if `‖aᵢ • P_{φᵢ}(y)‖ ≤ mᵢ` with `m`
summable and `Σ aᵢ² < ∞`, then `∫_Y ‖Σᵢ aᵢ P_{φᵢ}(y)‖ ≤ C √vol(Y) (Σ aᵢ²)^{1/2}`, where
`P_φ = pairCovec φ` and `C` is a uniform covector bound. -/
theorem integral_norm_tsum_oddPairCovec_le {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ (φ : DifferentialForm (𝓡 3) Y 1 × DifferentialForm (𝓡 3) Y 3) (y : Y),
      ‖WY.oddPairCovec h φ y‖ ≤ C * √(metricExteriorInnerAt h y (φ.1 y) (φ.1 y) +
        metricExteriorInnerAt h y (φ.2 y) (φ.2 y)))
    (a m : evenSigIdx h oY → ℝ) (hm : Summable m)
    (hdom : ∀ i y, ‖a i • WY.oddPairCovec h (Collar.evenOddStar h oY (evenSigForm h oY i)) y‖ ≤ m i)
    (ha2 : Summable fun i => a i ^ 2) :
    ∫ y, ‖∑' i, a i • WY.oddPairCovec h (Collar.evenOddStar h oY (evenSigForm h oY i)) y‖
        ∂riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h ≤
      C * (√((riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h) univ).toReal *
        √(∑' i, a i ^ 2)) := by
  have : IsFiniteMeasure (riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := 𝓡 3) (M := Y) h
  have : Countable (evenSigIdx h oY) := countable_evenSigIdx h oY
  set μ := riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h
  set F : Finset (evenSigIdx h oY) → Y → ℝ := fun s y =>
    ‖∑ i ∈ s, a i • WY.oddPairCovec h (Collar.evenOddStar h oY (evenSigForm h oY i)) y‖ with hF
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := μ)
    (l := Filter.atTop) (F := F)
    (f := fun y => ‖∑' i, a i • WY.oddPairCovec h (Collar.evenOddStar h oY (evenSigForm h oY i)) y‖)
    (fun _ => ∑' i, m i)
    (Filter.Eventually.of_forall fun s =>
      ((continuous_finsetSum s fun i _ =>
        (WY.continuous_oddPairCovec h (Collar.evenOddStar h oY (evenSigForm h oY i))).const_smul (a i)).norm).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun s => Filter.Eventually.of_forall fun y => by
      simp only [hF, norm_norm]
      exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hdom i y).trans
        (hm.sum_le_tsum s fun i _ => (norm_nonneg _).trans (hdom i y))))
    (integrable_const _)
    (Filter.Eventually.of_forall fun y =>
      Filter.Tendsto.norm (Summable.of_norm_bounded hm fun i => hdom i y).hasSum)
  refine le_of_tendsto' hlim fun s => ?_
  have hpt : ∀ y, F s y ≤ C * √(oddPairDensity h (∑ i ∈ s, a i • Collar.evenOddStar h oY (evenSigForm h oY i)) y) :=
    fun y => by
      simp only [hF]
      rw [← oddPairCovec_sum]
      exact hC _ y
  have hsq : √(∑ i ∈ s, a i ^ 2) ≤ √(∑' i, a i ^ 2) :=
    Real.sqrt_le_sqrt (ha2.sum_le_tsum s fun i _ => sq_nonneg _)
  calc ∫ y, F s y ∂μ ≤ ∫ y, C * √(oddPairDensity h (∑ i ∈ s, a i • Collar.evenOddStar h oY (evenSigForm h oY i)) y) ∂μ := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => norm_nonneg _) ?_
          (Filter.Eventually.of_forall hpt)
        refine Integrable.const_mul ?_ C
        exact (((contMDiff_metricExteriorInnerAt h _ _).continuous.add
          (contMDiff_metricExteriorInnerAt h _ _).continuous).sqrt).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    _ = C * ∫ y, √(oddPairDensity h (∑ i ∈ s, a i • Collar.evenOddStar h oY (evenSigForm h oY i)) y) ∂μ := integral_const_mul _ _
    _ ≤ C * (√(μ univ).toReal * √(∑ i ∈ s, a i ^ 2)) :=
        mul_le_mul_of_nonneg_left (integral_sqrt_oddPairDensity_sum_le h oY s a) hC0
    _ ≤ C * (√(μ univ).toReal * √(∑' i, a i ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)) hC0


/-- **`L¹` column bound of an even mode series** (at fixed `u, u'`, coefficients `aᵢ`):
`∫_Y ‖Σᵢ aᵢ P_{φᵢ}(y') ⊗ V_{φᵢ}(y)‖ dy' ≤ A (Σᵢ aᵢ² |φᵢ(y)|²)^{1/2}`. -/
theorem exists_integral_norm_oddModeKernelSeries_le :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (a m : evenSigIdx h oY → ℝ), Summable m →
      ∀ y : Y, (∀ i y', |a i| * (‖WY.oddPairCovec h (Collar.evenOddStar h oY (evenSigForm h oY i)) y'‖ *
          ‖WY.oddPairVec (Collar.evenOddStar h oY (evenSigForm h oY i)) y‖) ≤ m i) →
      Summable (fun i => a i ^ 2 * oddPairDensity h (Collar.evenOddStar h oY (evenSigForm h oY i)) y) →
      ∫ y', ‖∑' i, WY.oddModeKernelTerm h (a i) (Collar.evenOddStar h oY (evenSigForm h oY i)) y y'‖
          ∂riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h ≤
        A * √(∑' i, a i ^ 2 * oddPairDensity h (Collar.evenOddStar h oY (evenSigForm h oY i)) y) := by
  have : IsFiniteMeasure (riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := 𝓡 3) (M := Y) h
  obtain ⟨C₁, hC₁, hT⟩ := exists_opNorm_le_sum_finCoord (E := Whitney.Data.OddFibre WY.n)
    (F := Whitney.Data.OddFibre WY.n)
  obtain ⟨Cc, hCc, hcov⟩ := WY.exists_norm_oddPairCovec_le h
  obtain ⟨Cv, hCv, hvec⟩ := WY.exists_norm_oddPairVec_le h
  set V := √((riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h) univ).toReal
  set Kc := ∑ m, ‖finCoord (F := Whitney.Data.OddFibre WY.n) m‖
  refine ⟨C₁ * (Kc * (Cc * (V * Cv))), by positivity, fun a mm hmm y hdom ha2 => ?_⟩
  set φ := fun i => Collar.evenOddStar h oY (evenSigForm h oY i)
  have hterm : ∀ i y', ‖WY.oddModeKernelTerm h (a i) (φ i) y y'‖ ≤ mm i := fun i y' => by
    rw [WY.norm_oddModeKernelTerm, WY.norm_oddPairKernel]
    exact hdom i y'
  have hsumT : ∀ y', Summable fun i => WY.oddModeKernelTerm h (a i) (φ i) y y' := fun y' =>
    Summable.of_norm_bounded hmm fun i => hterm i y'
  -- coordinates of the series
  have hcoord : ∀ m y', (finCoord (F := Whitney.Data.OddFibre WY.n) m).comp
      (∑' i, WY.oddModeKernelTerm h (a i) (φ i) y y') =
      ∑' i, (a i * finCoord (F := Whitney.Data.OddFibre WY.n) m (WY.oddPairVec (φ i) y)) •
        WY.oddPairCovec h (φ i) y' := fun m y' => by
    rw [← ContinuousLinearMap.compL_apply, ContinuousLinearMap.map_tsum _ (hsumT y')]
    refine tsum_congr fun i => ?_
    refine ContinuousLinearMap.ext fun β => ?_
    simp only [ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply,
      Whitney.Data.oddModeKernelTerm, ContinuousLinearMap.smulRight_apply, map_smul, smul_eq_mul,
      FunLike.coe_smul, Pi.smul_apply]
    ring
  have hcm : ∀ m, ∫ y', ‖(finCoord (F := Whitney.Data.OddFibre WY.n) m).comp
      (∑' i, WY.oddModeKernelTerm h (a i) (φ i) y y')‖
        ∂riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h ≤
      Cc * (V * (‖finCoord (F := Whitney.Data.OddFibre WY.n) m‖ * Cv *
        √(∑' i, a i ^ 2 * oddPairDensity h (φ i) y))) := fun m => by
    set c := finCoord (F := Whitney.Data.OddFibre WY.n) m
    have heq : ∀ y', ‖c.comp (∑' i, WY.oddModeKernelTerm h (a i) (φ i) y y')‖ =
        ‖∑' i, (a i * c (WY.oddPairVec (φ i) y)) • WY.oddPairCovec h (φ i) y'‖ := fun y' => by
      rw [hcoord m y']
    rw [integral_congr_ae (Filter.Eventually.of_forall heq)]
    have hdom' : ∀ i y', ‖(a i * c (WY.oddPairVec (φ i) y)) • WY.oddPairCovec h (φ i) y'‖ ≤
        ‖c‖ * mm i := fun i y' => by
      rw [norm_smul, norm_mul, Real.norm_eq_abs]
      calc |a i| * ‖c (WY.oddPairVec (φ i) y)‖ * ‖WY.oddPairCovec h (φ i) y'‖
          ≤ |a i| * (‖c‖ * ‖WY.oddPairVec (φ i) y‖) * ‖WY.oddPairCovec h (φ i) y'‖ := by
            gcongr
            exact c.le_opNorm _
        _ = ‖c‖ * (|a i| * (‖WY.oddPairCovec h (φ i) y'‖ * ‖WY.oddPairVec (φ i) y‖)) := by ring
        _ ≤ ‖c‖ * mm i := mul_le_mul_of_nonneg_left (hdom i y') (norm_nonneg _)
    have hsq : ∀ i, (a i * c (WY.oddPairVec (φ i) y)) ^ 2 ≤
        (‖c‖ * Cv) ^ 2 * (a i ^ 2 * oddPairDensity h (φ i) y) := fun i => by
      have h1 : |c (WY.oddPairVec (φ i) y)| ≤ ‖c‖ * (Cv * √(oddPairDensity h (φ i) y)) :=
        (c.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hvec _ y) (norm_nonneg _))
      have h2 : c (WY.oddPairVec (φ i) y) ^ 2 ≤ (‖c‖ * (Cv * √(oddPairDensity h (φ i) y))) ^ 2 :=
        sq_le_sq' (by linarith [abs_le.mp h1]) (abs_le.mp h1).2
      rw [mul_pow, mul_pow, Real.sq_sqrt (oddPairDensity_nonneg h _ y)] at h2
      rw [mul_pow]
      nlinarith [sq_nonneg (a i), oddPairDensity_nonneg h (φ i) y, sq_nonneg (‖c‖ * Cv)]
    have hsum2 : Summable fun i => (a i * c (WY.oddPairVec (φ i) y)) ^ 2 :=
      Summable.of_nonneg_of_le (fun i => sq_nonneg _) hsq (ha2.mul_left _)
    have hL := integral_norm_tsum_oddPairCovec_le h oY WY hCc hcov
      (fun i => a i * c (WY.oddPairVec (φ i) y)) (fun i => ‖c‖ * mm i) (hmm.mul_left _) hdom' hsum2
    refine hL.trans ?_
    have hts : ∑' i, (a i * c (WY.oddPairVec (φ i) y)) ^ 2 ≤
        (‖c‖ * Cv) ^ 2 * ∑' i, a i ^ 2 * oddPairDensity h (φ i) y := by
      rw [← tsum_mul_left]
      exact hsum2.tsum_le_tsum hsq (ha2.mul_left _)
    have hsqrt : √(∑' i, (a i * c (WY.oddPairVec (φ i) y)) ^ 2) ≤
        ‖c‖ * Cv * √(∑' i, a i ^ 2 * oddPairDensity h (φ i) y) := by
      calc √(∑' i, (a i * c (WY.oddPairVec (φ i) y)) ^ 2)
          ≤ √((‖c‖ * Cv) ^ 2 * ∑' i, a i ^ 2 * oddPairDensity h (φ i) y) := Real.sqrt_le_sqrt hts
        _ = ‖c‖ * Cv * √(∑' i, a i ^ 2 * oddPairDensity h (φ i) y) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg _)) hCc
  -- continuity for integrability
  have hcontS : Continuous fun y' => ∑' i, WY.oddModeKernelTerm h (a i) (φ i) y y' := by
    refine continuous_tsum (fun i => ?_) hmm fun i y' => hterm i y'
    exact (ContinuousLinearMap.smulRightL ℝ (Whitney.Data.OddFibre WY.n)
      (Whitney.Data.OddFibre WY.n)).continuous₂.comp
        ((WY.continuous_oddPairCovec h (φ i)).prodMk continuous_const)
  have hint : ∀ m, Integrable (fun y' => ‖(finCoord (F := Whitney.Data.OddFibre WY.n) m).comp
      (∑' i, WY.oddModeKernelTerm h (a i) (φ i) y y')‖)
        (riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h) := fun m =>
    ((continuous_const.clm_comp hcontS).norm).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc ∫ y', ‖∑' i, WY.oddModeKernelTerm h (a i) (φ i) y y'‖
          ∂riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h
      ≤ ∫ y', C₁ * ∑ m, ‖(finCoord (F := Whitney.Data.OddFibre WY.n) m).comp
          (∑' i, WY.oddModeKernelTerm h (a i) (φ i) y y')‖
          ∂riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          ((integrable_finsetSum _ fun m _ => hint m).const_mul _)
          (Filter.Eventually.of_forall fun y' => hT _)
    _ = C₁ * ∑ m, ∫ y', ‖(finCoord (F := Whitney.Data.OddFibre WY.n) m).comp
          (∑' i, WY.oddModeKernelTerm h (a i) (φ i) y y')‖
          ∂riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h := by
        rw [integral_const_mul, integral_finsetSum _ fun m _ => hint m]
    _ ≤ C₁ * ∑ m, Cc * (V * (‖finCoord (F := Whitney.Data.OddFibre WY.n) m‖ * Cv *
          √(∑' i, a i ^ 2 * oddPairDensity h (φ i) y))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => hcm m) hC₁
    _ = C₁ * (Kc * (Cc * (V * Cv))) * √(∑' i, a i ^ 2 * oddPairDensity h (φ i) y) := by
        simp only [Kc, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => ?_
        ring


/-- **`L¹` column bound of the even APS cylinder kernel**, from a heat-diagonal bound
`Σᵢ e^{-λᵢ²t}|φᵢ(y)|² ≤ D t^{-γ}`:
`∫_{u' ≥ 0} ∫_Y ‖K^ev_t((u, y), (u', y'))‖ dy' du' ≤ A √(t^{-γ})`, `0 < t ≤ 1`, `u ≥ 0`. -/
theorem exists_integral_apsCylinderKernelOdd_le {D γ : ℝ} (hD : 0 ≤ D)
    (hdiag : HeatDiagonalBound h oY D γ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ u : ℝ, 0 ≤ u → ∀ y : Y,
      ∫ u' in Ici (0 : ℝ), ∫ y', ‖apsCylinderKernelOdd WY h oY t (u, y) (u', y')‖
          ∂riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h ≤ A * Real.sqrt (t ^ (-γ)) := by
  obtain ⟨A₀, hA₀, hser⟩ := exists_integral_norm_oddModeKernelSeries_le h oY WY
  obtain ⟨Cc, hCc, hcov⟩ := WY.exists_norm_oddPairCovec_le h
  obtain ⟨Cv, hCv, hvec⟩ := WY.exists_norm_oddPairVec_le h
  obtain ⟨K, N, -, hunif⟩ := exists_apsCylinder_offDiag_uniform_bound h oY
  refine ⟨A₀ * Real.sqrt (44 * Real.pi * D), by positivity, fun t ht ht1 u hu y => ?_⟩
  obtain ⟨Mb, hMb, -, hMb0, hMbb⟩ := hunif t ht ht1
  obtain ⟨hsum, hbound⟩ := hdiag t ht ht1 y
  set lam := evenSigEigenvalue h oY
  set φ := fun i => Collar.evenOddStar h oY (evenSigForm h oY i) with hφdef
  have hSd : ∀ i y, oddPairDensity h (φ i) y = pairDensity h (evenSigForm h oY i) y :=
    fun i y => oddPairDensity_evenOddStar _ _ _ _
  have hsum' : Summable fun i => Real.exp (-(lam i ^ 2) * t) * oddPairDensity h (φ i) y := by
    simp only [hSd]
    exact hsum
  have hbound' : ∑' i, Real.exp (-(lam i ^ 2) * t) * oddPairDensity h (φ i) y ≤ D * t ^ (-γ) := by
    simp only [hSd]
    exact hbound
  set g : ℝ → ℝ := fun u' => Real.exp (-(u - u') ^ 2 / (4 * t)) with hg
  set Q : ℝ := 11 / t * (D * t ^ (-γ)) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  -- pointwise inner bound
  have hinner : ∀ u' : ℝ, 0 ≤ u' →
      ∫ y', ‖apsCylinderKernelOdd WY h oY t (u, y) (u', y')‖
          ∂riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h ≤ A₀ * (g u' * Real.sqrt Q) := by
    intro u' hu'
    have hk : ∀ i, |apsHeatKernel (lam i) t u u'| ≤
        (2 / Real.sqrt (4 * Real.pi * t) + 2 * |lam i|) * Real.exp (-(lam i ^ 2) * t) * g u' :=
      fun i => abs_apsHeatKernel_le (lam i) ht hu hu'
    have hg1 : g u' ≤ 1 := Real.exp_le_one_iff.mpr (by
      have : 0 ≤ (u - u') ^ 2 / (4 * t) := by positivity
      linarith [neg_div (4 * t) ((u - u') ^ 2)])
    have hg0 : 0 ≤ g u' := (Real.exp_pos _).le
    have hk2 : ∀ i, apsHeatKernel (lam i) t u u' ^ 2 * oddPairDensity h (φ i) y ≤
        g u' ^ 2 * (11 / t * (Real.exp (-(lam i ^ 2) * t) * oddPairDensity h (φ i) y)) := fun i => by
      have h1 : apsHeatKernel (lam i) t u u' ^ 2 ≤
          ((2 / Real.sqrt (4 * Real.pi * t) + 2 * |lam i|) * Real.exp (-(lam i ^ 2) * t)) ^ 2 *
            g u' ^ 2 := by
        rw [← sq_abs, ← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hk i) 2
      have h2 := cc_coef_sq_le (lam i) ht
      have hρ := oddPairDensity_nonneg h (φ i) y
      calc apsHeatKernel (lam i) t u u' ^ 2 * oddPairDensity h (φ i) y
          ≤ ((2 / Real.sqrt (4 * Real.pi * t) + 2 * |lam i|) * Real.exp (-(lam i ^ 2) * t)) ^ 2 *
              g u' ^ 2 * oddPairDensity h (φ i) y := mul_le_mul_of_nonneg_right h1 hρ
        _ ≤ 11 / t * Real.exp (-(lam i ^ 2) * t) * g u' ^ 2 * oddPairDensity h (φ i) y := by
            gcongr
        _ = _ := by ring
    have hsum2 : Summable fun i => apsHeatKernel (lam i) t u u' ^ 2 * oddPairDensity h (φ i) y :=
      Summable.of_nonneg_of_le (fun i => mul_nonneg (sq_nonneg _) (oddPairDensity_nonneg h _ y)) hk2
        ((hsum'.mul_left _).mul_left _)
    have hdom : ∀ i y', |apsHeatKernel (lam i) t u u'| *
        (‖WY.oddPairCovec h (φ i) y'‖ * ‖WY.oddPairVec (φ i) y‖) ≤ Cc * Cv * Mb i := fun i y' => by
      have hb := (hMbb i u u' y y' hu hu').1
      have he1 : Real.exp (-(u - u') ^ 2 / (4 * t)) ≤ 1 := hg1
      have hpc := hcov (φ i) y'
      have hpv := hvec (φ i) y
      have hs : Real.sqrt (oddPairDensity h (φ i) y') * Real.sqrt (oddPairDensity h (φ i) y) =
          Real.sqrt (evenModeDensity h oY i y * evenModeDensity h oY i y') := by
        rw [hSd, hSd, mul_comm, ← Real.sqrt_mul (pairDensity_nonneg h _ y)]
        rfl
      calc |apsHeatKernel (lam i) t u u'| * (‖WY.oddPairCovec h (φ i) y'‖ * ‖WY.oddPairVec (φ i) y‖)
          ≤ |apsHeatKernel (lam i) t u u'| * ((Cc * Real.sqrt (oddPairDensity h (φ i) y')) *
              (Cv * Real.sqrt (oddPairDensity h (φ i) y))) := by
            gcongr
            · exact hpc
            · exact hpv
        _ = Cc * Cv * (|apsHeatKernel (lam i) t u u'| *
              Real.sqrt (evenModeDensity h oY i y * evenModeDensity h oY i y')) := by
            rw [← hs]; ring
        _ ≤ Cc * Cv * (Mb i * 1) :=
            mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left he1 (hMb0 i)))
              (by positivity)
        _ = Cc * Cv * Mb i := by ring
    have hS := hser (fun i => apsHeatKernel (lam i) t u u') (fun i => Cc * Cv * Mb i)
      (hMb.mul_left _) y hdom hsum2
    have htsum : ∑' i, apsHeatKernel (lam i) t u u' ^ 2 * oddPairDensity h (φ i) y ≤ g u' ^ 2 * Q := by
      calc ∑' i, apsHeatKernel (lam i) t u u' ^ 2 * oddPairDensity h (φ i) y
          ≤ ∑' i, g u' ^ 2 * (11 / t * (Real.exp (-(lam i ^ 2) * t) * oddPairDensity h (φ i) y)) :=
            hsum2.tsum_le_tsum hk2 ((hsum'.mul_left _).mul_left _)
        _ = g u' ^ 2 * (11 / t * ∑' i, Real.exp (-(lam i ^ 2) * t) * oddPairDensity h (φ i) y) := by
            rw [tsum_mul_left, tsum_mul_left]
        _ ≤ g u' ^ 2 * Q := by
            rw [hQ]
            gcongr
    refine hS.trans (mul_le_mul_of_nonneg_left ?_ hA₀)
    calc Real.sqrt (∑' i, apsHeatKernel (lam i) t u u' ^ 2 * oddPairDensity h (φ i) y)
        ≤ Real.sqrt (g u' ^ 2 * Q) := Real.sqrt_le_sqrt htsum
      _ = g u' * Real.sqrt Q := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hg0]
  -- outer integral
  have hgint : Integrable g := by
    have := (integrable_exp_neg_mul_sq (b := 1 / (4 * t)) (by positivity)).comp_sub_left u
    refine this.congr (Filter.Eventually.of_forall fun v => ?_)
    simp only [hg]
    congr 1
    ring
  calc ∫ u' in Ici (0 : ℝ), ∫ y', ‖apsCylinderKernelOdd WY h oY t (u, y) (u', y')‖
          ∂riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h
      ≤ ∫ u' in Ici (0 : ℝ), A₀ * (g u' * Real.sqrt Q) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun u' =>
          integral_nonneg fun y' => norm_nonneg _) ?_ ?_
        · exact ((hgint.mul_const _).const_mul _).integrableOn
        · filter_upwards [ae_restrict_mem measurableSet_Ici] with u' hu'
          exact hinner u' hu'
    _ = A₀ * Real.sqrt Q * ∫ u' in Ici (0 : ℝ), g u' := by
        rw [← integral_const_mul]
        congr 1
        funext u'
        ring
    _ ≤ A₀ * Real.sqrt Q * Real.sqrt (4 * Real.pi * t) :=
        mul_le_mul_of_nonneg_left (setIntegral_gauss_shift_le ht u) (by positivity)
    _ = A₀ * Real.sqrt (44 * Real.pi * D) * Real.sqrt (t ^ (-γ)) := by
        have hrw : Real.sqrt Q * Real.sqrt (4 * Real.pi * t) =
            Real.sqrt (44 * Real.pi * D) * Real.sqrt (t ^ (-γ)) := by
          rw [← Real.sqrt_mul hQ0, ← Real.sqrt_mul (by positivity)]
          congr 1
          rw [hQ]
          field_simp
          ring
        rw [mul_assoc, hrw]
        ring


end OddColumn

end Collar

end IndexTheory

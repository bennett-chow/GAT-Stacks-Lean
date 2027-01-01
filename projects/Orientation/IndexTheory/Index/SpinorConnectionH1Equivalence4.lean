import IndexTheory.Index.SpinorConnectionH1Bound4

/-! The converse comparison: actual connection energy bounded by original H1.
All constants are produced from the fixed geometry and finite partition.
-/
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
noncomputable section
namespace IndexTheory.Index.Spin4.ConnectionH1ReverseComparison4
open Bundle Filter Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open HermitianSectionChartL2 HermitianSectionH1 ConnectionH1Comparison4 DiracChartEstimate4
open DifferentialGeometry.Analysis.Sobolev.Chart
open scoped Manifold ContDiff Topology

section ScalarReverse
open MeasureTheory Set Function
open HermitianSectionChartL2
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Chart
open scoped Manifold ContDiff ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The constant is chosen before the continuous scalar function. The
Euclidean measure is unrestricted because `pushed` vanishes off the chart. -/
theorem exists_eLpNorm_le_pushed_of_continuous
    (g : SmoothRiemannianMetric I M) (a : M) {K : Set M}
    (hK : IsCompact K) (hKa : K ⊆ (chartAt H a).source) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : M → ℝ,
      Continuous u → tsupport u ⊆ K →
      eLpNorm u 2 (riemannianVolumeMeasure I M g) ≤
        ENNReal.ofReal C * eLpNorm (pushed I a u) 2 volume := by
  obtain ⟨C, hC, hb⟩ :=
    eLpNorm_riemannianMeasure_le_const_mul_eLpNorm_chartPushedRaw_uniform_of_subset
      (I := I) g a hK hKa (p := 2) (by norm_num) (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro u hu huK
  have hpm : AEStronglyMeasurable (pushed I a u) volume :=
    (chartPushedRaw_measurable (I := I) a hu.measurable).aestronglyMeasurable
  have hs : support (pushed I a u) ⊆ chartTargetEuclid (I := I) a := by
    intro y hy
    by_contra hn
    exact hy (pushed_apply_of_notMem I a u hn)
  have hbound := hb hu.measurable huK
  change eLpNorm u 2 (riemannianVolumeMeasure I M g) ≤
    ENNReal.ofReal C * eLpNorm (pushed I a u) 2
      (volume.restrict (chartTargetEuclid (I := I) a)) at hbound
  rw [eLpNorm_restrict_eq_of_support_subset hpm hs] at hbound
  exact hbound


end ScalarReverse

section Locality
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [∀ x, NormedSpace ℝ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℝ F V]
  (D : CovariantDerivative I F V) (g : SmoothRiemannianMetric I M)

theorem connectionGradientNorm_eq_zero_of_eventually_zero
    (s : ContMDiffSection I F ∞ V) {x : M} (hs : ∀ᶠ y in 𝓝 x, s y = 0) :
    connectionGradientNorm D g s x = 0 := by
  have hc := D.isCovariantDerivativeOnUniv.congr_of_eventuallyEq s.mdifferentiableAt
    (0 : ContMDiffSection I F ∞ V).mdifferentiableAt Filter.univ_mem hs
  have hz : D s x = 0 := by
    change D s x = D 0 x at hc
    rw [D.zero] at hc
    exact hc
  rw [connectionGradientNorm_coframe D g s x (defaultMetricTangentCoframe g x), hz]
  simp only [zero_apply, norm_zero, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero,
    Real.sqrt_zero]

theorem connectionGradientNorm_cutoff_tsupport
    (ρ : C^∞⟮I, M; ℝ⟯) (s : ContMDiffSection I F ∞ V) :
    tsupport (connectionGradientNorm D g (ρ • s : ContMDiffSection I F ∞ V)) ⊆
      tsupport (ρ : M → ℝ) := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hn
  apply hx
  apply connectionGradientNorm_eq_zero_of_eventually_zero D g
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hn] with y hy
  change ρ y • s y = 0
  simp only [hy, Pi.zero_apply, zero_smul]



end Locality

section EnergyTriangle
open Bundle MeasureTheory Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure
open ConnectionEnergy4 ConnectionH1Comparison4
open scoped Manifold ContDiff BigOperators ENNReal

section ScalarIntegration
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Integrate an actual a.e. square-root energy triangle bound through L2.
Finiteness of every extended norm is proved before taking `toReal`. -/
private theorem sqrt_integral_le_sum_sqrt_integral_of_ae_le_sum
    {κ : Type*} [Fintype κ] {energy0 : X → ℝ} {energy : κ → X → ℝ}
    (h0 : ∀ᵐ x ∂μ, 0 ≤ energy0 x) (he0 : Integrable energy0 μ)
    (henergy : ∀ k, ∀ᵐ x ∂μ, 0 ≤ energy k x)
    (he : ∀ k, Integrable (energy k) μ)
    (hbound : ∀ᵐ x ∂μ, Real.sqrt (energy0 x) ≤ ∑ k, Real.sqrt (energy k x)) :
    Real.sqrt (∫ x, energy0 x ∂μ) ≤ ∑ k, Real.sqrt (∫ x, energy k x ∂μ) := by
  have hm0 := (memLp_sqrt_iff_integrable h0).mpr he0
  have hm (k : κ) := (memLp_sqrt_iff_integrable (henergy k)).mpr (he k)
  have hnorm : eLpNorm (fun x => Real.sqrt (energy0 x)) 2 μ ≤
      ∑ k, eLpNorm (fun x => Real.sqrt (energy k x)) 2 μ := by
    calc
      _ ≤ eLpNorm (∑ k, fun x => Real.sqrt (energy k x)) 2 μ := by
        apply eLpNorm_mono_ae_real hm0.aestronglyMeasurable
        filter_upwards [hbound] with x hx
        simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
          Finset.sum_apply] using hx
      _ ≤ _ := eLpNorm_sum_le (by norm_num)
  have hfinite : (∑ k, eLpNorm (fun x => Real.sqrt (energy k x)) 2 μ) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun k _ => (hm k).ne
  have ht := ENNReal.toReal_mono hfinite hnorm
  rw [ENNReal.toReal_sum (fun k _ => (hm k).ne)] at ht
  simpa only [toReal_eLpNorm_sqrt_eq_sqrt_integral h0 he0,
    toReal_eLpNorm_sqrt_eq_sqrt_integral (henergy _) (he _)] using ht


end ScalarIntegration

local notation "E4" => EuclideanSpace ℝ (Fin 4)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [∀ x, NormedSpace ℝ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]

/-- The square root of the actual self-energy of a finite sum of smooth
sections is bounded by the sum of their square-root self-energies. -/
private theorem sqrt_re_covariantEnergy_sum_le
    (D : CovariantDerivative I F V) (g : SmoothRiemannianMetric I M)
    {J : Type*} [Fintype J] (s : J → ContMDiffSection I F ∞ V) (x : M) :
    Real.sqrt ((covariantEnergy D g (∑ j, s j) (∑ j, s j) x).re) ≤
      ∑ j, Real.sqrt ((covariantEnergy D g (s j) (s j) x).re) := by
  classical
  let p := defaultMetricTangentCoframe g x
  let e (r : Fin 4) := (p.toContinuousLinearEquiv g).symm (EuclideanSpace.single r 1)
  let L : ContMDiffSection I F ∞ V →+ (Fin 4 → V x) :=
    { toFun := fun t r => D t x (e r)
      map_zero' := by
        funext r
        change D (0 : ∀ y, V y) x (e r) = 0
        rw [D.zero]
        rfl
      map_add' := by
        intro t u
        funext r
        change D ((t : ∀ y, V y) + (u : ∀ y, V y)) x (e r) = _
        rw [D.isCovariantDerivativeOnUniv.add t.mdifferentiableAt u.mdifferentiableAt]
        rfl }
  have hnorm (t : ContMDiffSection I F ∞ V) :
      Real.sqrt ((covariantEnergy D g t t x).re) = ‖WithLp.toLp 2 (L t)‖ := by
    rw [covariantEnergy_self D g t x p, Complex.ofReal_re]
    exact (PiLp.norm_eq_of_L2 (WithLp.toLp 2 (L t))).symm
  have hcoe : (∑ j, (s j : ∀ y, V y)) =
      ((∑ j, s j : ContMDiffSection I F ∞ V) : ∀ y, V y) := by
    funext y
    rw [ContMDiffSection.finset_sum_apply]
    simp only [Finset.sum_apply]
  rw [hcoe]
  calc
    _ = ‖WithLp.toLp 2 (L (∑ j, s j))‖ := hnorm _
    _ = ‖∑ j, WithLp.toLp 2 (L (s j))‖ := by rw [map_sum, WithLp.toLp_sum]
    _ ≤ ∑ j, ‖WithLp.toLp 2 (L (s j))‖ := norm_sum_le _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      exact (hnorm (s j)).symm


variable [InnerProductSpace ℂ F] [ContMDiffVectorBundle ∞ F V I]
  [HermitianSectionL2.UnitaryAtlas F V] [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g

/-- The finite triangle inequality for the genuine integral connection energy
on actual smooth sections. Energy integrability is derived from smoothness. -/
theorem connectionEnergyNorm_sum_le
    (D : CovariantDerivative I F V) (g : SmoothRiemannianMetric I M)
    (hD : D.ContMDiffCovariantDerivative ∞)
    {ι : Type*} (C : SpinCCocycle4 I M ι)
    (q : ι → ∀ y, MetricTangentCoframe g y)
    (hframe : ∀ i, ∀ r : Fin 4, ContMDiffOn I I.tangent ∞ (fun y =>
      (⟨y, ((q i y).toContinuousLinearEquiv g).symm (EuclideanSpace.single r 1)⟩ :
        TangentBundle I M)) (C.baseSet i))
    {J : Type*} [Fintype J] (s : J → ContMDiffSection I F ∞ V) :
    connectionEnergyNorm D g (∑ j, s j : ContMDiffSection I F ∞ V) ≤
      ∑ j, connectionEnergyNorm D g (s j) := by
  have hi (t : ContMDiffSection I F ∞ V) :
      Integrable (fun x => (covariantEnergy D g t t x).re)
        (riemannianVolumeMeasure I M g) :=
    (Complex.continuous_re.comp (contMDiff_covariantEnergy D g hD C q hframe t t).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hcoe : (∑ j, (s j : ∀ y, V y)) =
      ((∑ j, s j : ContMDiffSection I F ∞ V) : ∀ y, V y) := by
    funext y
    rw [ContMDiffSection.finset_sum_apply]
    simp only [Finset.sum_apply]
  unfold connectionEnergyNorm
  apply sqrt_integral_le_sum_sqrt_integral_of_ae_le_sum
    (Filter.Eventually.of_forall (covariantEnergy_self_re_nonneg D g _)) (hi _)
    (fun j => Filter.Eventually.of_forall (covariantEnergy_self_re_nonneg D g (s j)))
    (fun j => hi (s j))
  apply Filter.Eventually.of_forall
  intro x
  simpa only [hcoe] using sqrt_re_covariantEnergy_sum_le D g s x


end EnergyTriangle

section ChiralLocalUpper
local notation "E4" => EuclideanSpace ℝ (Fin 4)
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ y, MetricTangentCoframe g y)
private local instance : ∀ x, IsScalarTower ℝ ℂ (C.positiveCore.Fiber x) :=
  fun _ => inferInstanceAs (IsScalarTower ℝ ℂ positiveSpinors)
private local instance : ∀ x, IsScalarTower ℝ ℂ (C.negativeCore.Fiber x) :=
  fun _ => inferInstanceAs (IsScalarTower ℝ ℂ negativeSpinors)

def positiveConnectionChartCoefficientBound (a b : M) (x : M) : ℝ :=
  ∑ r : Fin 4,
    (‖toEuclidean (chartESectionRepr (I := I) a
      (fun y => ((q (C.indexAt b) y).toContinuousLinearEquiv g).symm
        (EuclideanSpace.single r 1)) x)‖ +
      ‖A.positiveForm (C.indexAt b) x
        (((q (C.indexAt b) x).toContinuousLinearEquiv g).symm (EuclideanSpace.single r 1))‖)

omit [I.Boundaryless] in
theorem exists_positiveConnectionChartCoefficientBound (R : SpinCFrameRegularity4 A g q)
    (a b : M) {K : Set M} (hK : IsCompact K) (ha : K ⊆ (chartAt H a).source)
    (hb : K ⊆ C.baseSet (C.indexAt b)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K, positiveConnectionChartCoefficientBound A g q a b x ≤ B := by
  have hc : ContinuousOn (positiveConnectionChartCoefficientBound A g q a b) K := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    apply tendsto_finsetSum
    intro r _
    apply ContinuousAt.add
    · apply ContinuousAt.norm
      have hbase : x ∈ (trivializationAt E4 (TangentSpace I) a).baseSet := by
        simpa only [TangentBundle.trivializationAt_baseSet] using ha hx
      have hX := ((R.frame_smooth (C.indexAt b) r).contMDiffAt
        ((C.isOpen_baseSet (C.indexAt b)).mem_nhds (hb hx)))
      have hc := (contMDiffAt_section_iff_chartE I a _ hbase).mp hX
      exact toEuclidean.continuous.continuousAt.comp hc.continuousAt
    · exact (((R.positiveForm_smooth (C.indexAt b) r).contMDiffAt
        ((C.isOpen_baseSet (C.indexAt b)).mem_nhds (hb hx))).continuousAt).norm
  obtain ⟨B,hB⟩ := hK.bddAbove_image hc
  exact ⟨max B 0, le_max_right _ _, fun x hx =>
    (hB (Set.mem_image_of_mem _ hx)).trans (le_max_left _ _)⟩

set_option backward.isDefEq.respectTransparency false in
theorem connectionGradientNorm_positive_cutoff_le (a b : M) (ρ : C^∞⟮I, M; ℝ⟯)
    (hb : tsupport (ρ : M → ℝ) ⊆ C.baseSet (C.indexAt b))
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber) {x : M}
    (hxa : x ∈ (chartAt H a).source) (hxb : x ∈ C.baseSet (C.indexAt b)) :
    connectionGradientNorm A.positiveCovariantDerivative g
      (ρ • s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber) x ≤
      positiveConnectionChartCoefficientBound A g q a b x *
        (‖cutoffCoordinates I b ρ s x‖ +
          ∑ k : Fin (Module.finrank ℝ E4),
            ‖fderiv ℝ (chartCoordinatesLinear I a b ρ s) (toEuclidean (extChartAt I a x))
              (EuclideanSpace.single k 1)‖) := by
  let t : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber := ρ • s
  let e (r : Fin 4) := ((q (C.indexAt b) x).toContinuousLinearEquiv g).symm
    (EuclideanSpace.single r 1)
  let v (r : Fin 4) := toEuclidean (chartESectionRepr (I := I) a
    (fun y => ((q (C.indexAt b) y).toContinuousLinearEquiv g).symm
      (EuclideanSpace.single r 1)) x)
  let L := fderiv ℝ (chartCoordinatesLinear I a b ρ s) (toEuclidean (extChartAt I a x))
  let w := cutoffCoordinates I b ρ s x
  have he := positiveCoordinates_cutoff_eventuallyEq C b ρ s hxb
  have hd : mvfderiv I (coreChartCoordinates C.positiveRealCore (C.indexAt b) t) x =
      mvfderiv I (cutoffCoordinates I b ρ s) x := by
    unfold mvfderiv
    rw [he.mfderiv_eq, he.self_of_nhds]
    rfl
  have hn (r : Fin 4) : ‖A.positiveCovariantDerivative t x (e r)‖ =
      ‖L (v r) + A.positiveForm (C.indexAt b) x (e r) w‖ := by
    rw [← HermitianSectionLocalL2.norm_trivializationAt (F := positiveSpinors) b x hxb
      (A.positiveCovariantDerivative t x (e r))]
    change ‖(C.positiveCore.localTriv (C.indexAt b)
      ⟨x,A.positiveCovariantDerivative t x (e r)⟩).2‖ = _
    rw [A.positiveCovariantDerivative_localFormula t.mdifferentiableAt (C.indexAt b) hxb,
      hd, he.self_of_nhds, mvfderiv_eq_fderiv_pushed a hxa
        ((contMDiff_cutoffCoordinates I b ρ.contMDiff hb s).mdifferentiable (by simp) x)
        (fun y => ((q (C.indexAt b) y).toContinuousLinearEquiv g).symm
          (EuclideanSpace.single r 1))]
    rfl
  have hsum : 0 ≤ ∑ k : Fin (Module.finrank ℝ E4), ‖L (EuclideanSpace.single k 1)‖ :=
    Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  calc
    _ ≤ ∑ r : Fin 4, ‖A.positiveCovariantDerivative t x (e r)‖ := by
      rw [connectionGradientNorm_coframe A.positiveCovariantDerivative g t x (q (C.indexAt b) x)]
      apply (Real.sqrt_le_left (Finset.sum_nonneg (fun _ _ => norm_nonneg _))).mpr
      exact Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)
    _ ≤ ∑ r : Fin 4, (‖v r‖ + ‖A.positiveForm (C.indexAt b) x (e r)‖) *
        (‖w‖ + ∑ k : Fin (Module.finrank ℝ E4), ‖L (EuclideanSpace.single k 1)‖) := by
      apply Finset.sum_le_sum
      intro r _
      rw [hn]
      have ht := (norm_add_le (L (v r)) (A.positiveForm (C.indexAt b) x (e r) w)).trans
        (add_le_add (norm_apply_le_norm_mul_sum_coordinate L (v r))
          ((A.positiveForm (C.indexAt b) x (e r)).le_opNorm w))
      have hc1 := mul_nonneg (norm_nonneg (v r)) (norm_nonneg w)
      have hc2 := mul_nonneg (norm_nonneg (A.positiveForm (C.indexAt b) x (e r))) hsum
      nlinarith only [ht,hc1,hc2]
    _ = _ := by rw [← Finset.sum_mul]; rfl


def negativeConnectionChartCoefficientBound (a b : M) (x : M) : ℝ :=
  ∑ r : Fin 4,
    (‖toEuclidean (chartESectionRepr (I := I) a
      (fun y => ((q (C.indexAt b) y).toContinuousLinearEquiv g).symm
        (EuclideanSpace.single r 1)) x)‖ +
      ‖A.negativeForm (C.indexAt b) x
        (((q (C.indexAt b) x).toContinuousLinearEquiv g).symm (EuclideanSpace.single r 1))‖)

omit [I.Boundaryless] in
theorem exists_negativeConnectionChartCoefficientBound (R : SpinCFrameRegularity4 A g q)
    (a b : M) {K : Set M} (hK : IsCompact K) (ha : K ⊆ (chartAt H a).source)
    (hb : K ⊆ C.baseSet (C.indexAt b)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K, negativeConnectionChartCoefficientBound A g q a b x ≤ B := by
  have hc : ContinuousOn (negativeConnectionChartCoefficientBound A g q a b) K := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    apply tendsto_finsetSum
    intro r _
    apply ContinuousAt.add
    · apply ContinuousAt.norm
      have hbase : x ∈ (trivializationAt E4 (TangentSpace I) a).baseSet := by
        simpa only [TangentBundle.trivializationAt_baseSet] using ha hx
      have hX := ((R.frame_smooth (C.indexAt b) r).contMDiffAt
        ((C.isOpen_baseSet (C.indexAt b)).mem_nhds (hb hx)))
      have hc := (contMDiffAt_section_iff_chartE I a _ hbase).mp hX
      exact toEuclidean.continuous.continuousAt.comp hc.continuousAt
    · exact (((R.negativeForm_smooth (C.indexAt b) r).contMDiffAt
        ((C.isOpen_baseSet (C.indexAt b)).mem_nhds (hb hx))).continuousAt).norm
  obtain ⟨B,hB⟩ := hK.bddAbove_image hc
  exact ⟨max B 0, le_max_right _ _, fun x hx =>
    (hB (Set.mem_image_of_mem _ hx)).trans (le_max_left _ _)⟩

set_option backward.isDefEq.respectTransparency false in
theorem connectionGradientNorm_negative_cutoff_le (a b : M) (ρ : C^∞⟮I, M; ℝ⟯)
    (hb : tsupport (ρ : M → ℝ) ⊆ C.baseSet (C.indexAt b))
    (s : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber) {x : M}
    (hxa : x ∈ (chartAt H a).source) (hxb : x ∈ C.baseSet (C.indexAt b)) :
    connectionGradientNorm A.negativeCovariantDerivative g
      (ρ • s : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber) x ≤
      negativeConnectionChartCoefficientBound A g q a b x *
        (‖cutoffCoordinates I b ρ s x‖ +
          ∑ k : Fin (Module.finrank ℝ E4),
            ‖fderiv ℝ (chartCoordinatesLinear I a b ρ s) (toEuclidean (extChartAt I a x))
              (EuclideanSpace.single k 1)‖) := by
  let t : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber := ρ • s
  let e (r : Fin 4) := ((q (C.indexAt b) x).toContinuousLinearEquiv g).symm
    (EuclideanSpace.single r 1)
  let v (r : Fin 4) := toEuclidean (chartESectionRepr (I := I) a
    (fun y => ((q (C.indexAt b) y).toContinuousLinearEquiv g).symm
      (EuclideanSpace.single r 1)) x)
  let L := fderiv ℝ (chartCoordinatesLinear I a b ρ s) (toEuclidean (extChartAt I a x))
  let w := cutoffCoordinates I b ρ s x
  have he := negativeCoordinates_cutoff_eventuallyEq C b ρ s hxb
  have hd : mvfderiv I (coreChartCoordinates C.negativeRealCore (C.indexAt b) t) x =
      mvfderiv I (cutoffCoordinates I b ρ s) x := by
    unfold mvfderiv
    rw [he.mfderiv_eq, he.self_of_nhds]
    rfl
  have hn (r : Fin 4) : ‖A.negativeCovariantDerivative t x (e r)‖ =
      ‖L (v r) + A.negativeForm (C.indexAt b) x (e r) w‖ := by
    rw [← HermitianSectionLocalL2.norm_trivializationAt (F := negativeSpinors) b x hxb
      (A.negativeCovariantDerivative t x (e r))]
    change ‖(C.negativeCore.localTriv (C.indexAt b)
      ⟨x,A.negativeCovariantDerivative t x (e r)⟩).2‖ = _
    rw [A.negativeCovariantDerivative_localFormula t.mdifferentiableAt (C.indexAt b) hxb,
      hd, he.self_of_nhds, mvfderiv_eq_fderiv_pushed a hxa
        ((contMDiff_cutoffCoordinates I b ρ.contMDiff hb s).mdifferentiable (by simp) x)
        (fun y => ((q (C.indexAt b) y).toContinuousLinearEquiv g).symm
          (EuclideanSpace.single r 1))]
    rfl
  have hsum : 0 ≤ ∑ k : Fin (Module.finrank ℝ E4), ‖L (EuclideanSpace.single k 1)‖ :=
    Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  calc
    _ ≤ ∑ r : Fin 4, ‖A.negativeCovariantDerivative t x (e r)‖ := by
      rw [connectionGradientNorm_coframe A.negativeCovariantDerivative g t x (q (C.indexAt b) x)]
      apply (Real.sqrt_le_left (Finset.sum_nonneg (fun _ _ => norm_nonneg _))).mpr
      exact Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)
    _ ≤ ∑ r : Fin 4, (‖v r‖ + ‖A.negativeForm (C.indexAt b) x (e r)‖) *
        (‖w‖ + ∑ k : Fin (Module.finrank ℝ E4), ‖L (EuclideanSpace.single k 1)‖) := by
      apply Finset.sum_le_sum
      intro r _
      rw [hn]
      have ht := (norm_add_le (L (v r)) (A.negativeForm (C.indexAt b) x (e r) w)).trans
        (add_le_add (norm_apply_le_norm_mul_sum_coordinate L (v r))
          ((A.negativeForm (C.indexAt b) x (e r)).le_opNorm w))
      have hc1 := mul_nonneg (norm_nonneg (v r)) (norm_nonneg w)
      have hc2 := mul_nonneg (norm_nonneg (A.negativeForm (C.indexAt b) x (e r))) hsum
      nlinarith only [ht,hc1,hc2]
    _ = _ := by rw [← Finset.sum_mul]; rfl


section IntegratedUpper
open MeasureTheory HermitianSectionL2 DifferentialGeometry.Integral.Measure
variable [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
private local instance : (riemannianVolumeMeasure I M g).IsOpenPosMeasure :=
  riemannianVolumeMeasure_isOpenPosMeasure g

set_option backward.isDefEq.respectTransparency false in
theorem exists_positive_cutoff_energy_le_chart
    (R : SpinCFrameRegularity4 A g q) (a b : M) (ρ : C^∞⟮I, M; ℝ⟯)
    (ha : tsupport (ρ : M → ℝ) ⊆ (chartAt H a).source)
    (hb : tsupport (ρ : M → ℝ) ⊆ C.baseSet (C.indexAt b)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : PositiveSmoothL2 C g,
      connectionEnergyNorm A.positiveCovariantDerivative g
        (ρ • toSection I (riemannianVolumeMeasure I M g) s :
          ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber) ≤
      B * (‖smoothChartL2 I g a b ρ.contMDiff ha hb s‖ +
        ∑ k : Fin (Module.finrank ℝ E4),
          ‖derivativeL2Linear I a b ρ.contMDiff ha hb (EuclideanSpace.single k 1)
            (toSection I (riemannianVolumeMeasure I M g) s)‖) := by
  have hK : IsCompact (tsupport (ρ : M → ℝ)) := (isClosed_tsupport _).isCompact
  obtain ⟨B,hB,hbound⟩ := exists_positiveConnectionChartCoefficientBound A g q R a b hK ha hb
  obtain ⟨D,hD,hreverse⟩ := exists_eLpNorm_le_pushed_of_continuous I g a hK ha
  refine ⟨D * B, mul_nonneg hD.le hB, ?_⟩
  intro s
  let μ := riemannianVolumeMeasure I M g
  let s₀ := toSection I μ s
  let t : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber := ρ • s₀
  let u := connectionGradientNorm A.positiveCovariantDerivative g t
  let v := cutoffCoordinates I b ρ s₀
  let w (k : Fin (Module.finrank ℝ E4)) := fun y =>
    fderiv ℝ (chartCoordinatesLinear I a b ρ s₀) y (EuclideanSpace.single k 1)
  have hDsm := BundleConnectionSmooth4.positiveCovariantDerivative_contMDiff A g q R
  have hu : Continuous u := continuous_connectionGradientNorm
    A.positiveCovariantDerivative g hDsm C q R.frame_smooth t
  have huK : tsupport u ⊆ tsupport (ρ : M → ℝ) :=
    connectionGradientNorm_cutoff_tsupport A.positiveCovariantDerivative g ρ s₀
  have hpm : AEStronglyMeasurable (pushed I a u) volume :=
    (chartPushedRaw_measurable (I := I) a hu.measurable).aestronglyMeasurable
  have hpoint : ∀ y, ‖pushed I a u y‖ ≤ B * (‖pushed I a v y‖ + ∑ k, ‖w k y‖) := by
    apply norm_pushed_le_of_bound a hB huK
    intro x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (connectionGradientNorm_nonneg _ _ _ _)]
    exact (connectionGradientNorm_positive_cutoff_le A g q a b ρ hb s₀ (ha hx) (hb hx)).trans
      (mul_le_mul_of_nonneg_right (hbound x hx)
        (add_nonneg (norm_nonneg _) (Finset.sum_nonneg (fun _ _ => norm_nonneg _))))
  have hv := chartCoordinates_memLp I a b ρ.contMDiff ha hb s₀
  have hw (k : Fin (Module.finrank ℝ E4)) :=
    chartCoordinates_fderiv_memLp I a b ρ.contMDiff ha hb s₀ (EuclideanSpace.single k 1)
  have hlocal := eLpNorm_le_of_norm_le_add_sum hB hpm hv hw hpoint
  have hglobal := (hreverse u hu huK).trans (mul_le_mul' le_rfl hlocal)
  have hsum : (∑ k, eLpNorm (w k) 2 volume) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr (fun k _ => (hw k).ne)
  have ht := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top (by simp)
      (ENNReal.add_ne_top.mpr ⟨hv.ne,hsum⟩))) hglobal
  rw [connectionEnergyNorm_eq_L2 A.positiveCovariantDerivative g hDsm C q R.frame_smooth t]
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hD.le,
    ENNReal.toReal_ofReal hB, ENNReal.toReal_add hv.ne hsum,
    ENNReal.toReal_sum (fun k _ => (hw k).ne), smoothChartL2, derivativeL2Linear,
    LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, mul_assoc, u,v,w,t,s₀,μ] using ht

set_option backward.isDefEq.respectTransparency false in
theorem exists_negative_cutoff_energy_le_chart
    (R : SpinCFrameRegularity4 A g q) (a b : M) (ρ : C^∞⟮I, M; ℝ⟯)
    (ha : tsupport (ρ : M → ℝ) ⊆ (chartAt H a).source)
    (hb : tsupport (ρ : M → ℝ) ⊆ C.baseSet (C.indexAt b)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : NegativeSmoothL2 C g,
      connectionEnergyNorm A.negativeCovariantDerivative g
        (ρ • toSection I (riemannianVolumeMeasure I M g) s :
          ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber) ≤
      B * (‖smoothChartL2 I g a b ρ.contMDiff ha hb s‖ +
        ∑ k : Fin (Module.finrank ℝ E4),
          ‖derivativeL2Linear I a b ρ.contMDiff ha hb (EuclideanSpace.single k 1)
            (toSection I (riemannianVolumeMeasure I M g) s)‖) := by
  have hK : IsCompact (tsupport (ρ : M → ℝ)) := (isClosed_tsupport _).isCompact
  obtain ⟨B,hB,hbound⟩ := exists_negativeConnectionChartCoefficientBound A g q R a b hK ha hb
  obtain ⟨D,hD,hreverse⟩ := exists_eLpNorm_le_pushed_of_continuous I g a hK ha
  refine ⟨D * B, mul_nonneg hD.le hB, ?_⟩
  intro s
  let μ := riemannianVolumeMeasure I M g
  let s₀ := toSection I μ s
  let t : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber := ρ • s₀
  let u := connectionGradientNorm A.negativeCovariantDerivative g t
  let v := cutoffCoordinates I b ρ s₀
  let w (k : Fin (Module.finrank ℝ E4)) := fun y =>
    fderiv ℝ (chartCoordinatesLinear I a b ρ s₀) y (EuclideanSpace.single k 1)
  have hDsm := BundleConnectionSmooth4.negativeCovariantDerivative_contMDiff A g q R
  have hu : Continuous u := continuous_connectionGradientNorm
    A.negativeCovariantDerivative g hDsm C q R.frame_smooth t
  have huK : tsupport u ⊆ tsupport (ρ : M → ℝ) :=
    connectionGradientNorm_cutoff_tsupport A.negativeCovariantDerivative g ρ s₀
  have hpm : AEStronglyMeasurable (pushed I a u) volume :=
    (chartPushedRaw_measurable (I := I) a hu.measurable).aestronglyMeasurable
  have hpoint : ∀ y, ‖pushed I a u y‖ ≤ B * (‖pushed I a v y‖ + ∑ k, ‖w k y‖) := by
    apply norm_pushed_le_of_bound a hB huK
    intro x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (connectionGradientNorm_nonneg _ _ _ _)]
    exact (connectionGradientNorm_negative_cutoff_le A g q a b ρ hb s₀ (ha hx) (hb hx)).trans
      (mul_le_mul_of_nonneg_right (hbound x hx)
        (add_nonneg (norm_nonneg _) (Finset.sum_nonneg (fun _ _ => norm_nonneg _))))
  have hv := chartCoordinates_memLp I a b ρ.contMDiff ha hb s₀
  have hw (k : Fin (Module.finrank ℝ E4)) :=
    chartCoordinates_fderiv_memLp I a b ρ.contMDiff ha hb s₀ (EuclideanSpace.single k 1)
  have hlocal := eLpNorm_le_of_norm_le_add_sum hB hpm hv hw hpoint
  have hglobal := (hreverse u hu huK).trans (mul_le_mul' le_rfl hlocal)
  have hsum : (∑ k, eLpNorm (w k) 2 volume) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr (fun k _ => (hw k).ne)
  have ht := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top (by simp)
      (ENNReal.add_ne_top.mpr ⟨hv.ne,hsum⟩))) hglobal
  rw [connectionEnergyNorm_eq_L2 A.negativeCovariantDerivative g hDsm C q R.frame_smooth t]
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hD.le,
    ENNReal.toReal_ofReal hB, ENNReal.toReal_add hv.ne hsum,
    ENNReal.toReal_sum (fun k _ => (hw k).ne), smoothChartL2, derivativeL2Linear,
    LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, mul_assoc, u,v,w,t,s₀,μ] using ht

set_option backward.isDefEq.respectTransparency false in
theorem exists_positive_energy_le_H1
    (R : SpinCFrameRegularity4 A g q) {J : Type*} [Fintype J]
    (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
    (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j))) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : PositiveSmoothL2 C g,
      connectionEnergyNorm A.positiveCovariantDerivative g
        (toSection I (riemannianVolumeMeasure I M g) s) ≤
      B * ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ := by
  classical
  choose B hB hbound using fun j =>
    exists_positive_cutoff_energy_le_chart A g q R (a j) (b j) (ρ j) (ha j) (hb j)
  let N : ℝ := 1 + (Module.finrank ℝ E4 : ℝ)
  have hN : 0 ≤ N := by dsimp [N]; positivity
  refine ⟨∑ j, B j * N, Finset.sum_nonneg (fun j _ => mul_nonneg (hB j) hN), ?_⟩
  intro s
  have hchart (j : J) :
      ‖smoothChartL2 I g (a j) (b j) (ρ j).contMDiff (ha j) (hb j) s‖ +
        ∑ k : Fin (Module.finrank ℝ E4),
          ‖derivativeL2Linear I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
            (EuclideanSpace.single k 1) (toSection I (riemannianVolumeMeasure I M g) s)‖ ≤
        N * ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ := by
    have hv : ‖smoothChartL2 I g (a j) (b j) (ρ j).contMDiff (ha j) (hb j) s‖ ≤
        ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ :=
      HermitianSectionRellich.graph_coordinate_norm_le I g ρ a b ha hb s (j, none)
    have hd (k : Fin (Module.finrank ℝ E4)) :
        ‖derivativeL2Linear I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
          (EuclideanSpace.single k 1) (toSection I (riemannianVolumeMeasure I M g) s)‖ ≤
        ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ :=
      HermitianSectionRellich.graph_coordinate_norm_le I g ρ a b ha hb s (j, some k)
    calc
      _ ≤ ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ +
          ∑ _k : Fin (Module.finrank ℝ E4), ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ :=
        add_le_add hv (Finset.sum_le_sum (fun k _ => hd k))
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, N]; ring
  let s₀ := toSection I (riemannianVolumeMeasure I M g) s
  have hsum : (∑ j, ρ j • s₀) = s₀ := sum_partition_smul ρ s₀
  have hDsm := BundleConnectionSmooth4.positiveCovariantDerivative_contMDiff A g q R
  calc
    _ = connectionEnergyNorm A.positiveCovariantDerivative g
        (∑ j, ρ j • s₀ : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber) := by rw [hsum]
    _ ≤ ∑ j, connectionEnergyNorm A.positiveCovariantDerivative g
        (ρ j • s₀ : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber) :=
      connectionEnergyNorm_sum_le A.positiveCovariantDerivative g hDsm C q R.frame_smooth _
    _ ≤ ∑ j, (B j * N) * ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ := by
      apply Finset.sum_le_sum
      intro j _
      exact (hbound j s).trans ((mul_le_mul_of_nonneg_left (hchart j) (hB j)).trans_eq
        (mul_assoc (B j) N _).symm)
    _ = _ := (Finset.sum_mul _ _ _).symm

set_option backward.isDefEq.respectTransparency false in
theorem exists_negative_energy_le_H1
    (R : SpinCFrameRegularity4 A g q) {J : Type*} [Fintype J]
    (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
    (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j))) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : NegativeSmoothL2 C g,
      connectionEnergyNorm A.negativeCovariantDerivative g
        (toSection I (riemannianVolumeMeasure I M g) s) ≤
      B * ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ := by
  classical
  choose B hB hbound using fun j =>
    exists_negative_cutoff_energy_le_chart A g q R (a j) (b j) (ρ j) (ha j) (hb j)
  let N : ℝ := 1 + (Module.finrank ℝ E4 : ℝ)
  have hN : 0 ≤ N := by dsimp [N]; positivity
  refine ⟨∑ j, B j * N, Finset.sum_nonneg (fun j _ => mul_nonneg (hB j) hN), ?_⟩
  intro s
  have hchart (j : J) :
      ‖smoothChartL2 I g (a j) (b j) (ρ j).contMDiff (ha j) (hb j) s‖ +
        ∑ k : Fin (Module.finrank ℝ E4),
          ‖derivativeL2Linear I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
            (EuclideanSpace.single k 1) (toSection I (riemannianVolumeMeasure I M g) s)‖ ≤
        N * ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ := by
    have hv : ‖smoothChartL2 I g (a j) (b j) (ρ j).contMDiff (ha j) (hb j) s‖ ≤
        ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ :=
      HermitianSectionRellich.graph_coordinate_norm_le I g ρ a b ha hb s (j, none)
    have hd (k : Fin (Module.finrank ℝ E4)) :
        ‖derivativeL2Linear I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
          (EuclideanSpace.single k 1) (toSection I (riemannianVolumeMeasure I M g) s)‖ ≤
        ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ :=
      HermitianSectionRellich.graph_coordinate_norm_le I g ρ a b ha hb s (j, some k)
    calc
      _ ≤ ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ +
          ∑ _k : Fin (Module.finrank ℝ E4), ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ :=
        add_le_add hv (Finset.sum_le_sum (fun k _ => hd k))
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, N]; ring
  let s₀ := toSection I (riemannianVolumeMeasure I M g) s
  have hsum : (∑ j, ρ j • s₀) = s₀ := sum_partition_smul ρ s₀
  have hDsm := BundleConnectionSmooth4.negativeCovariantDerivative_contMDiff A g q R
  calc
    _ = connectionEnergyNorm A.negativeCovariantDerivative g
        (∑ j, ρ j • s₀ : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber) := by rw [hsum]
    _ ≤ ∑ j, connectionEnergyNorm A.negativeCovariantDerivative g
        (ρ j • s₀ : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber) :=
      connectionEnergyNorm_sum_le A.negativeCovariantDerivative g hDsm C q R.frame_smooth _
    _ ≤ ∑ j, (B j * N) * ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ := by
      apply Finset.sum_le_sum
      intro j _
      exact (hbound j s).trans ((mul_le_mul_of_nonneg_left (hchart j) (hB j)).trans_eq
        (mul_assoc (B j) N _).symm)
    _ = _ := (Finset.sum_mul _ _ _).symm

set_option backward.isDefEq.respectTransparency false in
theorem positive_norm_le_H1 {J : Type*} [Fintype J]
    (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
    (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
    (s : PositiveSmoothL2 C g) : ‖s‖ ≤ ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ := by
  have hsquare := smoothEmbeddingH1_norm_sq I g ρ a b ha hb s
  have hsum : 0 ≤ ∑ j, ‖(graphMap I g ρ a b ha hb s).snd j‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  nlinarith only [hsquare,hsum,norm_nonneg (smoothEmbeddingH1 I g ρ a b ha hb s), norm_nonneg s]

set_option backward.isDefEq.respectTransparency false in
theorem negative_norm_le_H1 {J : Type*} [Fintype J]
    (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
    (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
    (s : NegativeSmoothL2 C g) : ‖s‖ ≤ ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ := by
  have hsquare := smoothEmbeddingH1_norm_sq I g ρ a b ha hb s
  have hsum : 0 ≤ ∑ j, ‖(graphMap I g ρ a b ha hb s).snd j‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  nlinarith only [hsquare,hsum,norm_nonneg (smoothEmbeddingH1 I g ρ a b ha hb s), norm_nonneg s]

set_option backward.isDefEq.respectTransparency false in
/-- One constant compares both original H1 norms with their actual connection
energies and original L2 norms, uniformly over both smooth section families. -/
theorem exists_two_sided_connection_H1_bound
    (R : SpinCFrameRegularity4 A g q) {J : Type*} [Fintype J]
    (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
    (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j))) :
    ∃ B : ℝ, 0 ≤ B ∧
      (∀ s : PositiveSmoothL2 C g,
        ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ ≤ B *
          (‖s‖ + connectionEnergyNorm A.positiveCovariantDerivative g
            (toSection I (riemannianVolumeMeasure I M g) s)) ∧
        ‖s‖ + connectionEnergyNorm A.positiveCovariantDerivative g
          (toSection I (riemannianVolumeMeasure I M g) s) ≤
            B * ‖smoothEmbeddingH1 I g ρ a b ha hb s‖) ∧
      (∀ s : NegativeSmoothL2 C g,
        ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ ≤ B *
          (‖s‖ + connectionEnergyNorm A.negativeCovariantDerivative g
            (toSection I (riemannianVolumeMeasure I M g) s)) ∧
        ‖s‖ + connectionEnergyNorm A.negativeCovariantDerivative g
          (toSection I (riemannianVolumeMeasure I M g) s) ≤
            B * ‖smoothEmbeddingH1 I g ρ a b ha hb s‖) := by
  obtain ⟨P,hP,hp⟩ := exists_positive_H1_le_energy A g q R ρ a b ha hb
  obtain ⟨N,hN,hn⟩ := exists_negative_H1_le_energy A g q R ρ a b ha hb
  obtain ⟨U,hU,hu⟩ := exists_positive_energy_le_H1 A g q R ρ a b ha hb
  obtain ⟨V,hV,hv⟩ := exists_negative_energy_le_H1 A g q R ρ a b ha hb
  let B := 1 + P + N + U + V
  have hB : 0 ≤ B := by dsimp only [B]; linarith
  have hPB : P ≤ B := by dsimp only [B]; linarith
  have hNB : N ≤ B := by dsimp only [B]; linarith
  have hUB : 1 + U ≤ B := by dsimp only [B]; linarith
  have hVB : 1 + V ≤ B := by dsimp only [B]; linarith
  refine ⟨B,hB,?_,?_⟩
  · intro s
    constructor
    · exact (hp s).trans (mul_le_mul_of_nonneg_right hPB
        (add_nonneg (norm_nonneg _) (connectionEnergyNorm_nonneg _ _ _)))
    · have hs := positive_norm_le_H1 g ρ a b ha hb s
      calc
        _ ≤ ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ +
            U * ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ := add_le_add hs (hu s)
        _ = (1 + U) * ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hUB (norm_nonneg _)
  · intro s
    constructor
    · exact (hn s).trans (mul_le_mul_of_nonneg_right hNB
        (add_nonneg (norm_nonneg _) (connectionEnergyNorm_nonneg _ _ _)))
    · have hs := negative_norm_le_H1 g ρ a b ha hb s
      calc
        _ ≤ ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ +
            V * ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ := add_le_add hs (hv s)
        _ = (1 + V) * ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hVB (norm_nonneg _)

end IntegratedUpper

end ChiralLocalUpper
end IndexTheory.Index.Spin4.ConnectionH1ReverseComparison4

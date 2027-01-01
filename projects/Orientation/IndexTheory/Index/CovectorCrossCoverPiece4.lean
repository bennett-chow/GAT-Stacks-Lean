import IndexTheory.Index.ActualCoulombZeroChart4
import IndexTheory.Index.CovectorCrossCoverCoordinates4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.CovectorCrossCoverPiece4
open Bundle Set Filter Function DifferentialGeometry MetricComplexCotangent CoulombPrincipalSymbol4
  CovectorChartZeroExtension4 CovectorCoordinateNorm4 MetricCoframeJoin4
  CovectorCrossCoverCoordinates4 MetricCoefficientTransition
  Spin4.VariationWeitzenbock4 HermitianSectionChartL2
open DifferentialGeometry.Analysis.Sobolev.Chart DifferentialGeometry.Analysis.Sobolev.Euclidean
open scoped Manifold ContDiff Topology ENNReal
local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : SmoothRiemannianMetric I M} {ι κ : Type*}
  (S : MetricCoframeCover g ι) (T : MetricCoframeCover g κ)
local notation "E" => EuclideanSpace ℝ (Fin (Module.finrank ℝ R4))

/-- The original target cutoff multiplied by the genuine extended mixed-cover matrix. -/
def targetEntry (a b d : M) (χ : M → ℝ) {Ω K : Set E}
    (hK : IsCompact K) (hΩ : IsOpen Ω)
    (hKΩ : K ⊆ Ω ∩ frameDomain (joined S T) toEuclidean a
      (Sum.inl (S.indexAt b)) (Sum.inr (T.indexAt d)))
    (rc : Fin 4 × Fin 4) (y : E) : ℝ :=
  pushed I a χ y * extendedEntry (joined S T) toEuclidean a
    (Sum.inl (S.indexAt b)) (Sum.inr (T.indexAt d)) hK hΩ hKΩ rc y

omit [I.Boundaryless] [IsManifold I ∞ M] in
private theorem pushed_at_image (a x : M) (χ : M → ℝ)
    (hxa : x ∈ (chartAt H a).source) :
    pushed I a χ (toEuclidean (extChartAt I a x)) = χ x := by
  have hx : x ∈ (extChartAt I a).source := by simpa only [extChartAt_source] using hxa
  have hy : toEuclidean (extChartAt I a x) ∈ chartTargetEuclid (I := I) a :=
    ⟨extChartAt I a x, (extChartAt I a).map_source hx, rfl⟩
  rw [pushed_apply_of_mem I a _ hy, ContinuousLinearEquiv.symm_apply_apply,
    (extChartAt I a).left_inv hx]

/-- Global exact equality of the actual cross-cover cutoff piece, including
outside the chart image. The two original cutoffs are never divided. -/
theorem targetEntry_piece_eq (a b c d : M) (χ ρ : C^∞⟮I,M;ℝ⟯)
    (hχd : tsupport (χ : M → ℝ) ⊆ (trivializationAt C4 T.complexCore.Fiber d).baseSet)
    (hρb : tsupport (ρ : M → ℝ) ⊆ (trivializationAt C4 S.complexCore.Fiber b).baseSet)
    {Ω Ω' : Set E} (hΩ : IsOpen Ω)
    (hΩoverlap : Ω ⊆ chartOverlapEuclid (I := I) c a)
    (Φ : SmoothDiffeoBoundedAtOrder (Module.finrank ℝ R4) Ω Ω' 1)
    (hΦ : ∀ y ∈ Ω, Φ.toFun y = chartTransitionEuclid (I := I) c a y)
    (hK : IsCompact ((fun x => toEuclidean (extChartAt I c x)) ''
      (tsupport (χ : M → ℝ) ∩ tsupport (ρ : M → ℝ))))
    (hKΩ : ((fun x => toEuclidean (extChartAt I c x)) ''
      (tsupport (χ : M → ℝ) ∩ tsupport (ρ : M → ℝ))) ⊆
      Ω ∩ frameDomain (joined S T) toEuclidean c (Sum.inl (S.indexAt b)) (Sum.inr (T.indexAt d)))
    (α : SmoothRealOneForm (I := I) (M := M)) (r : Fin 4) :
    (fun y => chartZeroVector T c d (χ*ρ) (tsupport_mul_subset_left.trans hχd) α y r) =
      fun y => ∑ q : Fin 4, targetEntry S T c b d χ hK hΩ hKΩ (r,q) y *
        chartZeroVector S a b ρ hρb α (Φ.toFun y) q := by
  funext y
  by_cases hy : y ∈ Ω
  · obtain ⟨z, ⟨x, hx, rfl⟩, rfl⟩ := hΩoverlap hy
    have htrans := hΦ _ hy
    rw [chartTransitionEuclid_eq_chartα_image c a hx.1] at htrans
    simp only [htrans,targetEntry,pushed_at_image c x χ hx.1]
    by_cases hχ : χ x=0
    · rw [chartZeroVector_at_image T c d x _ _ α hx.1,
        coefficientVector_eq_zero T d _ _ α x (by change χ x*ρ x=0;rw[hχ,zero_mul])]
      simp only [hχ,zero_mul,Finset.sum_const_zero,PiLp.zero_apply]
    by_cases hρ : ρ x=0
    · rw [chartZeroVector_at_image T c d x _ _ α hx.1,
        chartZeroVector_at_image S a b x _ _ α hx.2,
        coefficientVector_eq_zero T d _ _ α x (by change χ x*ρ x=0;rw[hρ,mul_zero]),
        coefficientVector_eq_zero S b _ _ α x hρ]
      simp only [PiLp.zero_apply,mul_zero,Finset.sum_const_zero]
    have hxK : x ∈ tsupport (χ : M → ℝ) ∩ tsupport (ρ : M → ℝ) :=
      ⟨subset_tsupport _ hχ,subset_tsupport _ hρ⟩
    have he := chart_product_transition S T a b c d x χ ρ hρb hχd α hx.2 hx.1
    have her := congrArg (fun v : R4 => v r) he
    rw [her]
    change χ x * ((joined S T).realTransition (Sum.inl (S.indexAt b)) (Sum.inr (T.indexAt d)) x
      (chartZeroVector S a b ρ hρb α (toEuclidean (extChartAt I a x)))) r = _
    rw [realTransition_apply_row,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    rw [(extendedEntry_eventuallyEq (joined S T) toEuclidean c
      (Sum.inl (S.indexAt b)) (Sum.inr (T.indexAt d)) hK hΩ hKΩ (r,q)).self_of_nhdsSet ⟨x,hxK,rfl⟩]
    have hxc : x ∈ (extChartAt I c).source := by simpa only [extChartAt_source] using hx.1
    simp only [entry,ContinuousLinearEquiv.symm_apply_apply,(extChartAt I c).left_inv hxc]
    exact (mul_assoc _ _ _).symm
  · have hzero : chartZeroVector T c d (χ*ρ) (tsupport_mul_subset_left.trans hχd) α y=0 := by
      apply notMem_support.mp
      intro hs
      have hsupport := coefficientVector_tsupport T d (χ*ρ) (tsupport_mul_subset_left.trans hχd) α
      have hboth : tsupport (coefficientVector T d (χ*ρ) (tsupport_mul_subset_left.trans hχd) α) ⊆
          tsupport (χ : M → ℝ) ∩ tsupport (ρ : M → ℝ) :=
        fun x hx => ⟨tsupport_mul_subset_left (hsupport hx),tsupport_mul_subset_right (hsupport hx)⟩
      exact hy (hKΩ (pushed_support_subset I c hboth hs)).1
    rw [hzero]
    change (0 : ℝ)=_
    symm
    apply Finset.sum_eq_zero
    intro q _
    have hnot : y ∉ tsupport (extendedEntry (joined S T) toEuclidean c
        (Sum.inl (S.indexAt b)) (Sum.inr (T.indexAt d)) hK hΩ hKΩ (r,q)) := by
      intro hs
      exact hy ((CoefficientExtension.tsupport_compactExtension_subset hK
        (hΩ.inter (isOpen_frameDomain (joined S T) toEuclidean c
          (Sum.inl (S.indexAt b)) (Sum.inr (T.indexAt d)))) hKΩ _ hs).1)
    simp only [targetEntry,image_eq_zero_of_notMem_tsupport hnot,mul_zero,zero_mul]

end IndexTheory.Index.CovectorCrossCoverPiece4
#print axioms IndexTheory.Index.CovectorCrossCoverPiece4.targetEntry_piece_eq
#lint- only unusedArguments simpNF synTaut

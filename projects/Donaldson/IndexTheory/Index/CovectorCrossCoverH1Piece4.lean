import IndexTheory.Index.CovectorCrossCoverPiece4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.CovectorCrossCoverH1Piece4
open Bundle Set Filter DifferentialGeometry MetricComplexCotangent CoulombPrincipalSymbol4
  CovectorChartZeroExtension4 CovectorCoordinateNorm4 MetricCoframeJoin4
  CovectorCrossCoverCoordinates4 MetricCoefficientTransition CovectorCrossCoverPiece4
  Spin4.VariationWeitzenbock4 HermitianSectionChartL2
open DifferentialGeometry.Analysis.Sobolev.Chart DifferentialGeometry.Analysis.Sobolev.Euclidean
open scoped Manifold ContDiff Topology ENNReal
local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] {g : SmoothRiemannianMetric I M} {ι κ : Type*}
  (S : MetricCoframeCover g ι) (T : MetricCoframeCover g κ)
local notation "E" => EuclideanSpace ℝ (Fin (Module.finrank ℝ R4))

/-- Finite first-order transport between the two original metric covers and
actual base charts. Both cutoffs are kept literally, with no quotient by a
partition function and no replacement of either original completion. -/
theorem exists_actual_cross_cover_H1_piece_bound (a b c d : M) (χ ρ : C^∞⟮I,M;ℝ⟯)
    (hχc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
    (hχd : tsupport (χ : M → ℝ) ⊆ (trivializationAt C4 T.complexCore.Fiber d).baseSet)
    (hρa : tsupport (ρ : M → ℝ) ⊆ (chartAt H a).source)
    (hρb : tsupport (ρ : M → ℝ) ⊆ (trivializationAt C4 S.complexCore.Fiber b).baseSet) :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : SmoothRealOneForm (I := I) (M := M)) (r : Fin 4),
      MemWkp 1 2 (fun y => chartZeroVector T c d (χ*ρ) (tsupport_mul_subset_left.trans hχd) α y r) univ ∧
      iteratedWeakSobolevNorm 1 2
        (fun y => chartZeroVector T c d (χ*ρ) (tsupport_mul_subset_left.trans hχd) α y r) univ ≤
        ENNReal.ofReal C * ∑ q : Fin 4, iteratedWeakSobolevNorm 1 2
          (fun y => chartZeroVector S a b ρ hρb α y q) univ := by
  classical
  have : NeZero (Module.finrank ℝ R4) := ⟨by simp⟩
  let K : Set M := tsupport (χ : M → ℝ) ∩ tsupport (ρ : M → ℝ)
  have hK : IsCompact K := (isClosed_tsupport (χ : M → ℝ)).isCompact.inter_right (isClosed_tsupport _)
  have hKc : K ⊆ (chartAt H c).source := fun x hx => hχc hx.1
  have hKa : K ⊆ (chartAt H a).source := fun x hx => hρa hx.2
  obtain ⟨Ω,Ω',hΩ,hΩ',_hΩt,_hΩ't,hΩo,_hΩ'o,hKΩbase,Φ,hΦ,_hΦinv⟩ :=
    chartTransition_smoothDiffeoBoundedAtOrder_strict (I := I) c a hK hKc hKa 1
  have hL : IsCompact ((fun x => toEuclidean (extChartAt I c x)) '' K) := by
    have ht := (image_extChartAt_compact_subset_target_of_subset (I := I) hK hKc).1
    simpa only [Set.image_image] using ht.image toEuclidean.continuous
  have hLD : ((fun x => toEuclidean (extChartAt I c x)) '' K) ⊆
      frameDomain (joined S T) toEuclidean c (Sum.inl (S.indexAt b)) (Sum.inr (T.indexAt d)) := by
    rintro y ⟨x,hx,rfl⟩
    apply (mem_frameDomain (joined S T) toEuclidean c (Sum.inl (S.indexAt b)) (Sum.inr (T.indexAt d)) _).mpr
    have hxs : x ∈ (extChartAt I c).source := by simpa only [extChartAt_source] using hKc hx
    simp only [ContinuousLinearEquiv.symm_apply_apply]
    refine ⟨(extChartAt I c).map_source hxs,?_⟩
    rw [(extChartAt I c).left_inv hxs]
    exact ⟨hρb hx.2,hχd hx.1⟩
  have hLΩ : ((fun x => toEuclidean (extChartAt I c x)) '' K) ⊆
      Ω ∩ frameDomain (joined S T) toEuclidean c (Sum.inl (S.indexAt b)) (Sum.inr (T.indexAt d)) :=
    fun y hy => ⟨hKΩbase hy,hLD hy⟩
  obtain ⟨A,hA,hAb⟩ := exists_actual_matrix_transport_bound (joined S T) toEuclidean c
    (Sum.inl (S.indexAt b)) (Sum.inr (T.indexAt d)) hΩ hΩ' Φ 1 (by omega) hL hLΩ
  have hχp : ContDiff ℝ ∞ (pushed I c χ) := contDiff_pushed I c
    (isClosed_tsupport (χ : M → ℝ)).isCompact hχc (Subset.refl _) χ.contMDiff
  have hχpc : HasCompactSupport (pushed I c χ) := pushed_hasCompactSupport I c
    (isClosed_tsupport (χ : M → ℝ)).isCompact hχc (Subset.refl _)
  have hp : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hpt : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  obtain ⟨D,hD,hDb⟩ := exists_uniform_iteratedFDeriv_bound_of_smooth_compactSupport hχp hχpc 1
  obtain ⟨B,hB,hBb⟩ := wkpNorm_smul_smooth_bounded_le 1 hp hpt isOpen_univ hχp hD
    (fun k hk y _ => hDb y k hk)
  refine ⟨B*A,mul_pos hB hA,?_⟩
  intro α r
  let L (q : Fin 4) : R4 →L[ℝ] ℝ := EuclideanSpace.proj q
  let u : Fin 4 → E → ℝ := fun q y => chartZeroVector S a b ρ hρb α y q
  have hreg := chartZeroVector_regular S a b ρ hρa hρb α
  have hu : ∀ q, ContDiff ℝ ∞ (u q) := fun q => (L q).contDiff.comp hreg.1
  have huc : ∀ q, HasCompactSupport (u q) := fun q => hreg.2.1.comp_left (L q).map_zero
  have hm := hAb u hu huc r
  have heq := targetEntry_piece_eq S T a b c d χ ρ hχd hρb hΩ hΩo Φ hΦ hL hLΩ α r
  have heq' : (fun y => chartZeroVector T c d (χ*ρ) (tsupport_mul_subset_left.trans hχd) α y r) =
      fun y => pushed I c χ y * ∑ q, extendedEntry (joined S T) toEuclidean c
        (Sum.inl (S.indexAt b)) (Sum.inr (T.indexAt d)) hL hΩ hLΩ (r,q) y * u q (Φ.toFun y) := by
    exact heq.trans (funext (fun y => by simp only [targetEntry,Finset.mul_sum,mul_assoc];rfl))
  have hregout := chartZeroVector_regular T c d (χ*ρ) (tsupport_mul_subset_left.trans hχc)
    (tsupport_mul_subset_left.trans hχd) α
  have hf := (L r).contDiff.comp hregout.1
  have hfc := hregout.2.1.comp_left (L r).map_zero
  refine ⟨MemWkp_of_smooth_compactSupport isOpen_univ hf hfc (subset_univ _) hp 1,?_⟩
  have houtbound := (congrArg (fun f : E → ℝ => iteratedWeakSobolevNorm 1 2 f univ) heq').le.trans (hBb hm.1)
  calc
    _ ≤ ENNReal.ofReal B * (ENNReal.ofReal A * ∑ q, iteratedWeakSobolevNorm 1 2 (u q) univ) :=
      houtbound.trans (mul_le_mul_right hm.2 _)
    _ = _ := by rw [ENNReal.ofReal_mul hB.le,mul_assoc]

end IndexTheory.Index.CovectorCrossCoverH1Piece4
#print axioms IndexTheory.Index.CovectorCrossCoverH1Piece4.exists_actual_cross_cover_H1_piece_bound
#lint- only unusedArguments simpNF synTaut

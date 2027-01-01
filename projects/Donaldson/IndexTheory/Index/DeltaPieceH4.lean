import IndexTheory.Index.GardingPiece
import Mathlib.Tactic.Linter

/-!
# P5d: each δ error term is bounded by the H4 norm

Fix a chart `c`, a `Q`-trivialization point `d`, a spin-frame point `b'`, a cutoff `ρ` supported
in all three and a word `u` of length three. If the ordered jets through order four of spin-frame
chart vectors of cutoffs supported in all three sets are bounded by a fixed quantity `B₄ α` (the
literal `Q`-frame H4 norm, `h8c`), then the third chart derivative `∂ᵘ` of the pullback of `ρ δα`
is bounded by one constant times `B₄ α` (`exists_pieceTerm_H4_bound`). It combines P5a with a nested
cutoff.
-/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.DeltaPieceH4
open Bundle Set Filter Function MeasureTheory DifferentialGeometry MetricComplexCotangent
open CovectorChartZeroExtension4 HermitianSectionChartL2 HermitianSectionL2
open DifferentialGeometry.Analysis.Sobolev.Chart DifferentialGeometry.Integral.Measure
open OrderedWordNorm MetricCovectorFrameCoordinates4 SmoothRealCodifferential4
open DeltaChartBound DeltaPieces Spin4 Spin4.VariationWeitzenbock4
open scoped Manifold ContDiff Topology ENNReal
local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {ι : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  {κ : Type*} (Q : MetricCoframeCover g κ)

include hm in
/-- **P5d.** One δ error term by the H4 quantity `B₄`. -/
theorem exists_pieceTerm_H4_bound (c d b' : M) (ρ : C^∞⟮I,M;ℝ⟯)
    (hρc : tsupport (ρ : M → ℝ) ⊆ (chartAt H c).source)
    (hρd : tsupport (ρ : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber d).baseSet)
    (hρb : tsupport (ρ : M → ℝ) ⊆ C.baseSet (C.indexAt b'))
    (B₄ : SmoothRealOneForm (I := I) (M := M) → ℝ) (hB₄ : ∀ α, 0 ≤ B₄ α)
    (h8c : ∀ (χ : C^∞⟮I,M;ℝ⟯) (_hχc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
      (hχb : tsupport (χ : M → ℝ) ⊆ C.baseSet (C.indexAt b'))
      (_hχd : tsupport (χ : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber d).baseSet),
      ∃ D : ℝ, 0 < D ∧ ∀ α : SmoothRealOneForm (I := I) (M := M),
        orderedJetNorm 4 (chartZeroVector (spinMetricCover C q hq) c b' χ hχb α) ≤
          ENNReal.ofReal D * ENNReal.ofReal (B₄ α))
    (u : Fin 3 → Fin (Module.finrank ℝ R4)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ α : SmoothRealOneForm (I := I) (M := M),
      (eLpNorm (orderedPartial 3 u (pushedDelta Q c ρ α)) 2 volume).toReal ≤ B * B₄ α := by
  let Qs := spinMetricCover C q hq
  have hΩ : IsOpen ((chartAt H c).source ∩ C.baseSet (C.indexAt b') ∩
      (trivializationAt C4 Q.complexCore.Fiber d).baseSet) :=
    ((chartAt H c).open_source.inter (C.isOpen_baseSet _)).inter
      (trivializationAt C4 Q.complexCore.Fiber d).open_baseSet
  obtain ⟨η₀, hη₀, -, hηΩ, he, -⟩ := NestedChartCutoff.exists_smooth_cutoff_of_compact_subset I
    (isClosed_tsupport (ρ : M → ℝ)).isCompact hΩ (fun x hx => ⟨⟨hρc hx, hρb hx⟩, hρd hx⟩)
  let η : C^∞⟮I,M;ℝ⟯ := ⟨η₀, hη₀⟩
  have hηc : tsupport (η : M → ℝ) ⊆ (chartAt H c).source := fun x hx => (hηΩ hx).1.1
  have hηb : tsupport (η : M → ℝ) ⊆ C.baseSet (C.indexAt b') := fun x hx => (hηΩ hx).1.2
  have hηd : tsupport (η : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber d).baseSet :=
    fun x hx => (hηΩ hx).2
  have hone : ∀ x ∈ tsupport (ρ : M → ℝ), η x = 1 := fun x hx => he.self_of_nhdsSet x hx
  obtain ⟨D5, hD5, h5⟩ := exists_delta_chart_bound C g q hm hq c b' ρ η hρc hρb hηc hηb hone u
  obtain ⟨Dρ, hDρ, h4ρ⟩ := h8c ρ hρc hρb hρd
  obtain ⟨Dη, hDη, h4η⟩ := h8c η hηc hηb hηd
  refine ⟨D5 * (Dρ + Dη), by positivity, fun α => ?_⟩
  have hreal : ∀ (χ : C^∞⟮I,M;ℝ⟯) (hχb : tsupport (χ : M → ℝ) ⊆ C.baseSet (C.indexAt b')) (D : ℝ),
      0 < D → orderedJetNorm 4 (chartZeroVector Qs c b' χ hχb α) ≤
        ENNReal.ofReal D * ENNReal.ofReal (B₄ α) →
      (orderedJetNorm 4 (chartZeroVector Qs c b' χ hχb α)).toReal ≤ D * B₄ α := by
    intro χ hχb D hD h
    have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) h
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hD.le, ENNReal.toReal_ofReal (hB₄ α)] at ht
  have j4ρ := hreal ρ hρb Dρ hDρ (h4ρ α)
  have j4η := hreal η hηb Dη hDη (h4η α)
  have hJ34 : (orderedJetNorm 3 (chartZeroVector Qs c b' η hηb α)).toReal ≤
      (orderedJetNorm 4 (chartZeroVector Qs c b' η hηb α)).toReal := by
    apply ENNReal.toReal_mono
    · exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
        (h4η α)
    · unfold orderedJetNorm
      exact Finset.sum_le_sum_of_subset (fun x hx =>
        Finset.mem_range.mpr (by have := Finset.mem_range.mp hx; omega))
  have h := h5 α
  rw [delta0_cover_eq Qs Q α] at h
  change (eLpNorm (orderedPartial 3 u (pushed I c (fun x => ρ x * delta0 Q α x))) 2 volume).toReal ≤ _
  calc _ ≤ _ := h
    _ ≤ D5 * (Dρ * B₄ α + Dη * B₄ α) :=
        mul_le_mul_of_nonneg_left (add_le_add j4ρ (hJ34.trans j4η)) hD5
    _ = _ := by ring

end IndexTheory.Index.DeltaPieceH4
#lint- only unusedArguments simpNF checkType synTaut

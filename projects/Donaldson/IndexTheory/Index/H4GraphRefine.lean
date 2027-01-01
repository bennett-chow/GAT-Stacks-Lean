import IndexTheory.Index.CoulombFourthJet
import IndexTheory.Index.DeltaChartBound
import IndexTheory.Index.SpinorSmoothH4Peetre4
import IndexTheory.Index.MetricCotangentOrderedRelocalization
import Mathlib.Tactic.Linter

/-!
# P7d: the literal H4 norm by its H3 part and refined fourth chart jets

For the literal `Q`-frame H4 norm with defining partition `(σ, a₀, b₀)` and any finite smooth
family `τ` summing to one, the H4 norm of a smooth real one-form is bounded by its H3 norm plus the
sum, over defining pieces `k`, fourth words and members `l` of `τ`, of the L² norms of the ordered
fourth partials of the real `Q`-frame chart vectors of `(σ k * τ l) α` (`smoothH4_le_refined`).

It combines Codex's graph triangle `SmoothH4Assembly.smoothEmbeddingH4_norm_le_H3_add_fourthJets`,
the identification of the complex chart coordinates of a real form with its complexified real
chart vector, and additivity of the chart vector in the cutoff.
-/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.H4GraphRefine
open Bundle Set Filter Function MeasureTheory DifferentialGeometry MetricComplexCotangent
open CovectorChartZeroExtension4 HermitianSectionChartL2 HermitianSectionL2
open DifferentialGeometry.Analysis.Sobolev.Chart DifferentialGeometry.Integral.Measure
open CovectorCoordinateNorm4 CoulombPrincipalSymbol4 OrderedWordNorm
open CoulombFourthJet DeltaChartBound Spin4.VariationWeitzenbock4
open scoped Manifold ContDiff Topology ENNReal
local notation "R4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ R4))
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
  {g : SmoothRiemannianMetric I M} {κ : Type*} (Q : MetricCoframeCover g κ)

omit [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- The chart vector is additive in the cutoff: a family `τ` summing to one splits `ρ`. -/
theorem chartZeroVector_refine (a b : M) (ρ : C^∞⟮I,M;ℝ⟯)
    (hb : tsupport (ρ : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber b).baseSet)
    {L : Type*} [Fintype L] (τ : L → C^∞⟮I,M;ℝ⟯) (hτ : ∀ x, ∑ l, τ l x = 1)
    (α : SmoothRealOneForm (I := I) (M := M)) :
    chartZeroVector Q a b ρ hb α = fun y => ∑ l, chartZeroVector Q a b (ρ * τ l)
      (tsupport_mul_subset_left.trans hb) α y := by
  funext y
  unfold chartZeroVector
  by_cases hy : y ∈ chartTargetEuclid (I := I) a
  · simp only [pushed_apply_of_mem I a _ hy]
    set x := (extChartAt I a).symm (toEuclidean.symm y)
    simp only [coefficientVector_eq_coordinates]
    ext i
    simp only [covectorCoordinates_apply, WithLp.ofLp_sum, Finset.sum_apply]
    change ((ρ : M → ℝ) x * α x _) = ∑ l, ((ρ : M → ℝ) x * (τ l : M → ℝ) x) * α x _
    rw [← Finset.sum_mul, ← Finset.mul_sum, hτ x, mul_one]
  · simp only [pushed_apply_of_notMem I a _ hy, Finset.sum_const_zero]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [T2Space M] in
/-- One fourth chart word of the literal H4 graph, in terms of the refined real chart vectors. -/
theorem fourthDerivative_norm_le_refined (a b : M) (ρ : C^∞⟮I,M;ℝ⟯)
    (ha : tsupport (ρ : M → ℝ) ⊆ (chartAt H a).source)
    (hb : tsupport (ρ : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber b).baseSet)
    {L : Type*} [Fintype L] (τ : L → C^∞⟮I,M;ℝ⟯) (hτ : ∀ x, ∑ l, τ l x = 1)
    (α : SmoothRealOneForm (I := I) (M := M)) (i₀ i₁ i₂ i₃ : Fin (Module.finrank ℝ R4)) :
    ‖HermitianSectionH4.fourthDerivativeL2Linear (F := C4) (V := Q.complexCore.Fiber) I a b
        ρ.contMDiff ha hb (EuclideanSpace.single i₀ 1) (EuclideanSpace.single i₁ 1)
        (EuclideanSpace.single i₂ 1) (EuclideanSpace.single i₃ 1) (Q.fromRealForm α)‖ ≤
      ∑ l, (eLpNorm (orderedPartial 4 ![i₀, i₁, i₂, i₃] (chartZeroVector Q a b (ρ * τ l)
        (tsupport_mul_subset_left.trans hb) α)) 2 volume).toReal := by
  classical
  have hreg : ∀ l, ContDiff ℝ ∞ (chartZeroVector Q a b (ρ * τ l)
      (tsupport_mul_subset_left.trans hb) α) := fun l =>
    (chartZeroVector_regular Q a b (ρ * τ l) (tsupport_mul_subset_left.trans ha)
      (tsupport_mul_subset_left.trans hb) α).1
  have hcpt : ∀ l, HasCompactSupport (chartZeroVector Q a b (ρ * τ l)
      (tsupport_mul_subset_left.trans hb) α) := fun l =>
    (chartZeroVector_regular Q a b (ρ * τ l) (tsupport_mul_subset_left.trans ha)
      (tsupport_mul_subset_left.trans hb) α).2.1
  have hv := (chartZeroVector_regular Q a b ρ ha hb α).1
  change ‖(HermitianSectionH4.fourthDerivativeCoordinates_memLp (F := C4)
    (V := Q.complexCore.Fiber) I a b ρ.contMDiff ha hb (Q.fromRealForm α)
    (EuclideanSpace.single i₀ 1) (EuclideanSpace.single i₁ 1) (EuclideanSpace.single i₂ 1)
    (EuclideanSpace.single i₃ 1)).toLp _‖ ≤ _
  rw [Lp.norm_toLp]
  have hfun : (fun y => fderiv ℝ (HermitianSectionH3.thirdDerivativeCoordinatesLinear (F := C4)
      (V := Q.complexCore.Fiber) I a b ρ.contMDiff ha hb (EuclideanSpace.single i₀ 1)
      (EuclideanSpace.single i₁ 1) (EuclideanSpace.single i₂ 1) (Q.fromRealForm α)) y
      (EuclideanSpace.single i₃ 1)) =
      orderedPartial 4 ![i₀, i₁, i₂, i₃] (chartCoordinatesLinear I a b (ρ : M → ℝ)
        (Q.fromRealForm α)) := rfl
  rw [hfun, chartCoordinates_fromRealForm Q a b ρ hb α, orderedPartial_clm complexify 4 _ hv,
    chartZeroVector_refine Q a b ρ hb τ hτ α, orderedPartial_sum Finset.univ 4 _ hreg]
  have hc1 := contDiff_orderedPartial 4 ![i₀, i₁, i₂, i₃]
    (ContDiff.sum fun l (_ : l ∈ Finset.univ) => hreg l)
  have heq : eLpNorm (fun y => complexify (∑ l, orderedPartial 4 ![i₀, i₁, i₂, i₃]
        (chartZeroVector Q a b (ρ * τ l) (tsupport_mul_subset_left.trans hb) α) y)) 2 volume =
      eLpNorm (fun y => ∑ l, orderedPartial 4 ![i₀, i₁, i₂, i₃]
        (chartZeroVector Q a b (ρ * τ l) (tsupport_mul_subset_left.trans hb) α) y) 2 volume := by
    have hm : Continuous (fun y => ∑ l, orderedPartial 4 ![i₀, i₁, i₂, i₃]
        (chartZeroVector Q a b (ρ * τ l) (tsupport_mul_subset_left.trans hb) α) y) :=
      continuous_finsetSum _ fun l _ => (contDiff_orderedPartial 4 _ (hreg l)).continuous
    exact eLpNorm_congr_norm_ae (complexify.continuous.comp hm).aestronglyMeasurable
      hm.aestronglyMeasurable (Eventually.of_forall fun y => norm_complexify _)
  rw [heq]
  have hs : eLpNorm (fun y => ∑ l, orderedPartial 4 ![i₀, i₁, i₂, i₃]
        (chartZeroVector Q a b (ρ * τ l) (tsupport_mul_subset_left.trans hb) α) y) 2 volume ≤
      ∑ l, eLpNorm (orderedPartial 4 ![i₀, i₁, i₂, i₃]
        (chartZeroVector Q a b (ρ * τ l) (tsupport_mul_subset_left.trans hb) α)) 2 volume := by
    simpa only [Finset.sum_fn] using
      (eLpNorm_sum_le (μ := (volume : Measure EuStd)) (p := 2)
        (f := fun l => orderedPartial 4 ![i₀, i₁, i₂, i₃]
          (chartZeroVector Q a b (ρ * τ l) (tsupport_mul_subset_left.trans hb) α))
        (s := Finset.univ) (by norm_num))
  have hfin : ∀ l, eLpNorm (orderedPartial 4 ![i₀, i₁, i₂, i₃]
      (chartZeroVector Q a b (ρ * τ l) (tsupport_mul_subset_left.trans hb) α)) 2 volume ≠ ⊤ :=
    fun l => (memLp_orderedPartial 4 _ (hreg l) (hcpt l)).eLpNorm_ne_top
  have ht := ENNReal.toReal_mono (by simp [ENNReal.sum_eq_top, hfin]) hs
  rwa [ENNReal.toReal_sum (fun l _ => hfin l)] at ht

/-- **P7d.** The literal H4 norm of a smooth real one-form by its H3 norm and the refined fourth
chart jets. -/
theorem smoothH4_le_refined {J₀ : Type*} [Fintype J₀]
    (σ : SmoothPartitionOfUnity J₀ I M univ) (a₀ b₀ : J₀ → M)
    (ha₀ : ∀ j, tsupport (σ j) ⊆ (chartAt H (a₀ j)).source)
    (hb₀ : ∀ j, tsupport (σ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b₀ j)).baseSet)
    {L : Type*} [Fintype L] (τ : L → C^∞⟮I,M;ℝ⟯) (hτ : ∀ x, ∑ l, τ l x = 1)
    (α : SmoothRealOneForm (I := I) (M := M)) :
    ‖HermitianSectionH4.smoothEmbeddingH4 (F := C4) (V := Q.complexCore.Fiber) I g σ a₀ b₀
        ha₀ hb₀ (Q.fromRealForm α)‖ ≤
      ‖HermitianSectionH3.smoothEmbeddingH3 (F := C4) (V := Q.complexCore.Fiber) I g σ a₀ b₀
          ha₀ hb₀ (Q.fromRealForm α)‖ +
        ∑ ji : J₀ × (Fin (Module.finrank ℝ R4) × (Fin (Module.finrank ℝ R4) ×
            (Fin (Module.finrank ℝ R4) × Fin (Module.finrank ℝ R4)))),
          ∑ l, (eLpNorm (orderedPartial 4 ![ji.2.1, ji.2.2.1, ji.2.2.2.1, ji.2.2.2.2]
            (chartZeroVector Q (a₀ ji.1) (b₀ ji.1) (σ ji.1 * τ l)
              (tsupport_mul_subset_left.trans (hb₀ ji.1)) α)) 2 volume).toReal := by
  have hg := SmoothH4Assembly.smoothEmbeddingH4_norm_le_H3_add_fourthJets (F := C4)
    (V := Q.complexCore.Fiber) I g σ a₀ b₀ ha₀ hb₀ (Q.fromRealForm α)
  refine hg.trans (add_le_add le_rfl (Finset.sum_le_sum fun ji _ => ?_))
  exact fourthDerivative_norm_le_refined Q (a₀ ji.1) (b₀ ji.1) (σ ji.1) (ha₀ ji.1) (hb₀ ji.1)
    τ hτ α ji.2.1 ji.2.2.1 ji.2.2.2.1 ji.2.2.2.2

end IndexTheory.Index.H4GraphRefine
#lint- only unusedArguments simpNF checkType synTaut

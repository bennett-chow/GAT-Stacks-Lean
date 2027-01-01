import IndexTheory.Index.DeltaChartBound
import Mathlib.Tactic.Linter

/-!
# P5c: chart pullbacks of a cut-off codifferential, in L² and linearly

For a chart `a` and a cutoff `ρ` supported in it, the chart pullback of `ρ δα` is real-linear in
the smooth real one-form `α` (`pushedDelta_sub`), and its Euclidean L² norm is bounded by the
physical L² norm `‖smoothDeltaL2 Q α‖` of `δα` (`exists_pushedDelta_le`).
-/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
namespace IndexTheory.Index.DeltaPieces
open Bundle Set Filter Function MeasureTheory DifferentialGeometry MetricComplexCotangent
open HermitianSectionChartL2 SmoothRealCodifferential4 Spin4.VariationWeitzenbock4
open DifferentialGeometry.Analysis.Sobolev.Chart DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal
local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : SmoothRiemannianMetric I M} {κ : Type*} (Q : MetricCoframeCover g κ)

/-- The chart pullback of a cut-off scalar function. -/
abbrev pushedDelta (a : M) (ρ : C^∞⟮I,M;ℝ⟯) (α : SmoothRealOneForm (I := I) (M := M)) :=
  pushed I a (fun x => ρ x * delta0 Q α x)

variable [I.Boundaryless]

/-- The chart pullback of `ρ δα` is additive under subtraction of forms. -/
theorem pushedDelta_sub (a : M) (ρ : C^∞⟮I,M;ℝ⟯) (α β : SmoothRealOneForm (I := I) (M := M)) :
    pushedDelta Q a ρ (α - β) = fun y => pushedDelta Q a ρ α y - pushedDelta Q a ρ β y := by
  have hd : delta0 Q (α - β) = fun x => delta0 Q α x - delta0 Q β x := by
    rw [sub_eq_add_neg, delta0_add, ← neg_one_smul ℝ β, delta0_smul]
    funext x
    simp [sub_eq_add_neg]
  funext y
  unfold pushedDelta
  by_cases hy : y ∈ chartTargetEuclid (I := I) a
  · simp only [pushed_apply_of_mem I a _ hy, hd]
    ring
  · simp only [pushed_apply_of_notMem I a _ hy, sub_zero]

variable [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- **P5c.** The Euclidean L² norm of the chart pullback of `ρ δα` is bounded by the physical
L² norm of `δα`, with one constant. -/
theorem exists_pushedDelta_le (a : M) (ρ : C^∞⟮I,M;ℝ⟯)
    (hρa : tsupport (ρ : M → ℝ) ⊆ (chartAt H a).source) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ α : SmoothRealOneForm (I := I) (M := M),
      (eLpNorm (pushedDelta Q a ρ α) 2 volume).toReal ≤ D * ‖smoothDeltaL2 Q α‖ := by
  have hK : IsCompact (tsupport (ρ : M → ℝ)) := (isClosed_tsupport _).isCompact
  obtain ⟨C₀, hC₀, h₀⟩ := exists_pushed_eLpNorm_le (F := ℝ) I g a hK hρa
  obtain ⟨R, hR⟩ := (HasCompactSupport.of_compactSpace (ρ : M → ℝ)).exists_bound_of_continuous
    ρ.contMDiff.continuous
  refine ⟨C₀ * |R|, by positivity, fun α => ?_⟩
  let u : M → ℝ := fun x => ρ x * delta0 Q α x
  have hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u := ρ.contMDiff.mul (delta0_contMDiff Q α)
  have hus : tsupport u ⊆ tsupport (ρ : M → ℝ) := tsupport_mul_subset_left
  have h1 := h₀ u hu hus
  have h2 : eLpNorm u 2 (riemannianVolumeMeasure I M g) ≤
      ENNReal.ofReal |R| * eLpNorm (delta0 Q α) 2 (riemannianVolumeMeasure I M g) := by
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul hu.continuous.aestronglyMeasurable
    refine Eventually.of_forall fun x => ?_
    change ‖(ρ : M → ℝ) x * delta0 Q α x‖ ≤ |R| * ‖delta0 Q α x‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((hR x).trans (le_abs_self R)) (norm_nonneg _)
  have hδ : ‖smoothDeltaL2 Q α‖ = (eLpNorm (delta0 Q α) 2 (riemannianVolumeMeasure I M g)).toReal := by
    change ‖(delta0_memLp Q α).toLp (delta0 Q α)‖ = _
    rw [Lp.norm_toLp]
  have hfin := (delta0_memLp Q α).eLpNorm_ne_top
  have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)) (h1.trans (mul_le_mul_right h2 _))
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC₀.le,
    ENNReal.toReal_ofReal (abs_nonneg R), ← hδ] at h3
  change (eLpNorm (pushed I a u) 2 volume).toReal ≤ _
  linarith

end IndexTheory.Index.DeltaPieces
#lint- only unusedArguments simpNF checkType synTaut

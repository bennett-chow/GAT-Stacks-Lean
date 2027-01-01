import IndexTheory.Index.DeltaPieces
import IndexTheory.Index.WeakJetVanishing
import Mathlib.Tactic.Linter

/-!
# P8b: the δ error terms vanish along approximating sequences

Fix a chart `a`, a cutoff `ρ` supported in it and a word `u` of length three. Let `E` be a map
from smooth real one-forms to a seminormed group, additive under subtraction, such that the third
ordered chart derivative `∂ᵘ` of the pullback of `ρ δα` is bounded by `B ‖E α‖`. Along any sequence
`γₙ` with `E γₙ` Cauchy and `δγₙ → 0` in L², the L² norm of `∂ᵘ` of the pullback of `ρ δγₙ` tends
to zero (`tendsto_pieceTerm_zero`).

The pullbacks are smooth with compact support, tend to zero in L² (P5c), and their `∂ᵘ` are
L²-Cauchy by linearity; `WeakJetVanishing` then identifies the limit as zero.
-/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
namespace IndexTheory.Index.S02aDeltaVanish
open Bundle Set Filter Function MeasureTheory DifferentialGeometry MetricComplexCotangent
open HermitianSectionChartL2 SmoothRealCodifferential4 Spin4.VariationWeitzenbock4
open DifferentialGeometry.Analysis.Sobolev.Chart DifferentialGeometry.Integral.Measure
open OrderedWordNorm CoulombFourthJet DeltaPieces
open scoped Manifold ContDiff Topology ENNReal
local notation "R4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ R4))

section Euclidean
variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Ordered partials of a difference of smooth functions. -/
theorem orderedPartial_sub (j : ℕ) (β : Fin j → Fin n) {f h : EuclideanSpace ℝ (Fin n) → V}
    (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ h) :
    orderedPartial j β (fun x => f x - h x) =
      fun x => orderedPartial j β f x - orderedPartial j β h x := by
  have hneg : ContDiff ℝ ∞ (fun x => (-ContinuousLinearMap.id ℝ V) (h x)) :=
    (-ContinuousLinearMap.id ℝ V).contDiff.comp hh
  have e1 : (fun x => f x - h x) = fun x => f x + (-ContinuousLinearMap.id ℝ V) (h x) := by
    funext x
    simp [sub_eq_add_neg]
  rw [e1, orderedPartial_add j β hf hneg, orderedPartial_clm _ j β hh]
  funext x
  simp [sub_eq_add_neg]

end Euclidean

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
  {g : SmoothRiemannianMetric I M} {κ : Type*} (Q : MetricCoframeCover g κ)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- **P8b.** One δ error term tends to zero along a sequence with `E γₙ` Cauchy and `δγₙ → 0`. -/
theorem tendsto_pieceTerm_zero (a : M) (ρ : C^∞⟮I,M;ℝ⟯)
    (hρa : tsupport (ρ : M → ℝ) ⊆ (chartAt H a).source)
    (u : Fin 3 → Fin (Module.finrank ℝ R4)) {X : Type*} [SeminormedAddCommGroup X]
    (E : SmoothRealOneForm (I := I) (M := M) → X) (hE : ∀ α β, E (α - β) = E α - E β)
    (B : ℝ) (hB : ∀ α, (eLpNorm (orderedPartial 3 u (pushedDelta Q a ρ α)) 2 volume).toReal ≤
      B * ‖E α‖)
    (γ : ℕ → SmoothRealOneForm (I := I) (M := M)) (hC : CauchySeq (fun n => E (γ n)))
    (h0 : Tendsto (fun n => smoothDeltaL2 Q (γ n)) atTop (𝓝 0)) :
    Tendsto (fun n => (eLpNorm (orderedPartial 3 u (pushedDelta Q a ρ (γ n))) 2 volume).toReal)
      atTop (𝓝 0) := by
  have hK : IsCompact (tsupport (ρ : M → ℝ)) := (isClosed_tsupport _).isCompact
  have hreg : ∀ α : SmoothRealOneForm (I := I) (M := M), ContDiff ℝ ∞ (pushedDelta Q a ρ α) :=
    fun α => contDiff_pushed I a hK hρa tsupport_mul_subset_left
      (ρ.contMDiff.mul (delta0_contMDiff Q α))
  have hcpt : ∀ α : SmoothRealOneForm (I := I) (M := M), HasCompactSupport (pushedDelta Q a ρ α) :=
    fun α => pushed_hasCompactSupport I a hK hρa tsupport_mul_subset_left
  let f : ℕ → EuStd → ℝ := fun n => pushedDelta Q a ρ (γ n)
  -- the L² limit
  obtain ⟨D, hD, hDb⟩ := exists_pushedDelta_le Q a ρ hρa
  have hL2 : Tendsto (fun n => eLpNorm (f n) 2 volume) atTop (𝓝 0) := by
    have hup : Tendsto (fun n => ENNReal.ofReal (D * ‖smoothDeltaL2 Q (γ n)‖)) atTop (𝓝 0) := by
      have h := ((continuous_norm.tendsto 0).comp h0).const_mul D
      simp only [norm_zero, mul_zero, Function.comp_def] at h
      simpa using ENNReal.tendsto_ofReal h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun n => bot_le)
      (fun n => ?_)
    have hfin : eLpNorm (f n) 2 volume ≠ ⊤ :=
      ((hreg (γ n)).continuous.memLp_of_hasCompactSupport (hcpt (γ n))).eLpNorm_ne_top
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal (hDb (γ n))
  -- the Cauchy property of the third partials
  have hCauchy : CauchySeq (fun n => (memLp_orderedPartial 3 u (hreg (γ n)) (hcpt (γ n))).toLp
      (orderedPartial 3 u (f n))) := by
    rw [Metric.cauchySeq_iff'] at hC ⊢
    intro ε hε
    have hB' : 0 < |B| + 1 := by positivity
    obtain ⟨N, hN⟩ := hC (ε / (|B| + 1)) (div_pos hε hB')
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp]
    have hsub : orderedPartial 3 u (f n) - orderedPartial 3 u (f N) =
        orderedPartial 3 u (pushedDelta Q a ρ (γ n - γ N)) := by
      rw [pushedDelta_sub Q a ρ (γ n) (γ N), orderedPartial_sub 3 u (hreg _) (hreg _)]
      rfl
    rw [hsub]
    have h1 := hB (γ n - γ N)
    rw [hE, ← dist_eq_norm] at h1
    have h2 := hN n hn
    have hd := dist_nonneg (x := E (γ n)) (y := E (γ N))
    calc _ ≤ B * dist (E (γ n)) (E (γ N)) := h1
      _ ≤ (|B| + 1) * dist (E (γ n)) (E (γ N)) :=
          mul_le_mul_of_nonneg_right (by linarith [le_abs_self B]) hd
      _ < (|B| + 1) * (ε / (|B| + 1)) := mul_lt_mul_of_pos_left h2 hB'
      _ = ε := by field_simp
  have h := WeakJetVanishing.tendsto_orderedPartial_eLpNorm_zero f (fun n => hreg (γ n))
    (fun n => hcpt (γ n)) hL2 3 u hCauchy
  have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  simpa only [Function.comp_def, ENNReal.toReal_zero] using ht

end IndexTheory.Index.S02aDeltaVanish
#lint- only unusedArguments simpNF checkType synTaut

/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeBoundedComparison
import RicciFlow.Geometry.Flow.RicciFlow.NativeDensityControl

/-! # Extending the scalar gradient bound to the observation clock -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

open DifferentialGeometry.Integral.DivergenceTheorem

open DifferentialGeometry.Geometry.Connection

/-- The retained endpoint inequality closes by joint interior smoothness of the heat field.
There is no upper bound required at times beyond the observation clock. -/
def nativeHeatGradientClosureContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S →
  ∀ (s c B : ℝ) (U : Set ℝ), s < c → 0 ≤ B →
    IsOpen U → U ⊆ D.regular → Ioc s c ⊆ U →
    ∀ u : ℝ → C^∞⟮I, M; ℝ⟯,
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (U ×ˢ (univ : Set M)) →
    let Q := fun t => normGradSqFun (S.family.metric t) (u t)
    let μ := fun t => riemannianVolumeMeasure I M (S.family.metric t)
    (∀ t ∈ Ioo s c, ∀ x, 2 * (t - s) * Q t x + u t x ^ 2 ≤ B) →
    (∀ t ∈ Ioc s c, ∀ x, 2 * (t - s) * Q t x + u t x ^ 2 ≤ B) ∧
    ∀ a ∈ Ioc s c,
      (IsFiniteMeasure (μ a) → Integrable (Q a) (μ a)) ∧
      ∀ t ∈ Icc a c, ∀ x, Q t x ≤ B / (2 * (a - s))

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma heat_vertical {U : Set ℝ} (ho : IsOpen U) {c : ℝ} (hc : c ∈ U)
    (f : ℝ → M → ℝ)
    (h : ContinuousOn (fun p : ℝ × M => f p.1 p.2) (U ×ˢ (univ : Set M))) (x : M) :
    ContinuousAt (fun t => f t x) c := by
  have hh : U ×ˢ (univ : Set M) ∈ 𝓝 (c, x) :=
    (ho.prod isOpen_univ).mem_nhds ⟨hc, mem_univ _⟩
  exact ContinuousAt.comp (f := fun r : ℝ => (r, x)) (g := fun p : ℝ × M => f p.1 p.2)
    (h.continuousAt hh) (continuousAt_id.prodMk_nhds continuousAt_const)

/-- Pass to the observation clock with the retained value term, then obtain the slice
integrability needed at every interior starting time. -/
theorem native_heat_gradient_closure {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : nativeHeatGradientClosureContract S := by
  intro hS s c B U hsc hB ho hj hm u hu Q μ hh
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hq : ContinuousOn (fun p : ℝ × M => Q p.1 p.2) (U ×ˢ (univ : Set M)) :=
    (gradSq_joint S.family.metric ho
      (fun α i j => hS.smoothMetric.chartGramMatrix_contDiffOn
        (G := S.family) hj α i j) (fun t x => u t x) hu).continuousOn
  have hn (t : ℝ) (x : M) : 0 ≤ Q t x := metric_inner_self_nonneg (S.family.metric t) x _
  have h (t : ℝ) (ht : t ∈ Ioc s c) (x : M) :
      2 * (t - s) * Q t x + u t x ^ 2 ≤ B := by
    rcases ht.2.eq_or_lt with e | e
    · subst t
      have h₁ := heat_vertical ho (hm ⟨hsc, le_rfl⟩) Q hq x
      have h₂ := heat_vertical ho (hm ⟨hsc, le_rfl⟩) (fun t y => u t y) hu.continuousOn x
      have h₃ : ContinuousAt (fun r => 2 * (r - s) * Q r x + u r x ^ 2) c :=
        (continuousAt_const.mul (continuousAt_id.sub continuousAt_const) |>.mul h₁).add (h₂.pow 2)
      apply le_of_tendsto (h₃.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio c)))
      filter_upwards [Ioo_mem_nhdsLT hsc] with r hr
      exact hh r hr x
    exact hh t ⟨ht.1, e⟩ x
  refine ⟨h, ?_⟩
  intro a ha
  have hb (t : ℝ) (ht : t ∈ Icc a c) (x : M) : Q t x ≤ B / (2 * (a - s)) := by
    rw [le_div_iff₀ (mul_pos zero_lt_two (sub_pos.mpr ha.1)), mul_comm]
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.1 s) zero_le_two) (hn t x)) ?_
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans (h t ⟨ha.1.trans_le ht.1, ht.2⟩ x)
  refine ⟨?_, hb⟩
  intro hi
  have hc : Continuous (Q a) := (normGradSqFun_contMDiff (S.family.metric a)
    (u a).contMDiff).continuous
  apply (integrable_const (μ := μ a) (B / (2 * (a - s)))).mono' hc.aestronglyMeasurable
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_nonneg (hn a x)]
  exact hb a ⟨le_rfl, ha.2⟩ x

end DifferentialGeometry.PDE.RicciFlow
end

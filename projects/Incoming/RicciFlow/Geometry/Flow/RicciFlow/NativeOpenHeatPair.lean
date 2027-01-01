/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDirichletHeatTrace

/-! # Compact square comparison with two continuous initial traces -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- No boundary trace is needed where the test vanishes. -/
def nativeContinuousHeatPairContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (s c B K A : ℝ) (U V : ℝ → M → ℝ) (χ : C^∞⟮I, M; ℝ⟯),
    let g := S.family.metric
    let μ := fun t => riemannianVolumeMeasure I M (g t)
    Ico s c ⊆ D.regular → 0 ≤ K → 0 ≤ A →
    nativeContinuousHeat S s c U → nativeContinuousHeat S s c V → U s = V s →
    HasCompactSupport χ → (∀ x, χ x ∈ Icc 0 1) →
    (∀ r ∈ Ioo s c, ∀ x, |U r x| ≤ B ∧ |V r x| ≤ B ∧ -K ≤ metricScalarAt (g r) x) →
    (∀ r ∈ Ioo s c, (∫ x, |ΔG (g r) χ x| ∂μ r) ≤ A) →
    ∀ t ∈ Ioo s c, Real.exp (-K * (t - s)) * (∫ x, χ x * (U t x - V t x) ^ 2 ∂μ t) ≤
      (t - s) * ((2 * B) ^ 2 * A)

open private trace_linear trace_bundle from
  RicciFlow.Geometry.Flow.RicciFlow.NativeContinuousHeatTrace
open private cut_trace cut_upper from RicciFlow.Geometry.Flow.RicciFlow.NativeBoundedComparison
open private square_rate from RicciFlow.Geometry.Flow.RicciFlow.NativeHeatCutCost

/-- A continuous common trace suffices because the difference has smooth zero data. -/
theorem native_continuous_heat_pair {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : nativeContinuousHeatPairContract S := by
  intro hS s c B K A U V χ g μ hr hk ha hu hv h0 hs hp hbound hcost t ht
  have hw := trace_linear S hu hv (-1)
  obtain ⟨d, hd, he⟩ := trace_bundle S hw (0 : C^∞⟮I, M; ℝ⟯) (by
    intro x
    change U s x + -1 * V s x = 0
    rw [h0, neg_one_mul, add_neg_cancel])
  let F := fun r => d r * d r
  have heq (r : ℝ) (h : r ∈ Ico s c) (x : M) : F r x = (U r x - V r x) ^ 2 := by
    change d r x * d r x = _
    rw [he r h x, neg_one_mul, ← sub_eq_add_neg, sq]
  have hst : Icc s t ⊆ Ico s c := fun _ h => ⟨h.1, h.2.trans_lt ht.2⟩
  have hcont : ContinuousOn (fun p : ℝ × M => F p.1 p.2) (Icc s t ×ˢ univ) := by
    refine (((hu.1.sub hv.1).pow 2).mono (prod_mono hst (Subset.refl _))).congr ?_
    exact fun p h => heq p.1 (hst h.1) p.2
  have hj : Ioo s c ⊆ D.regular := Ioo_subset_Ico_self.trans hr
  have hm : Ioc s t ⊆ Ioo s c := fun _ h => ⟨h.1, h.2.trans_lt ht.2⟩
  simp_rw [← heq t (Ioo_subset_Ico_self ht)]
  refine cut_trace S hS ht.1 hk (mul_nonneg (sq_nonneg _) ha) (hst.trans hr)
    isOpen_Ioo hj hm F hcont (hd.1.mul hd.1) ?_ χ hs ?_
  · intro x
    rw [heq s ⟨le_rfl, ht.1.trans ht.2⟩ x, h0, sub_self, zero_pow (by decide : 2 ≠ 0)]
  intro r h
  have h' := hm h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hcost r h') (sq_nonneg (2 * B)))
  refine cut_upper S hS isOpen_Ioo hj F (hd.1.mul hd.1) χ hs (fun x => (hp x).1)
    h' (fun x => (hbound r h' x).2.2) (fun x => mul_self_nonneg _) ?_
    (fun x => square_rate _ d (hd.2 r h' x))
  intro x
  rw [heq r (Ioo_subset_Ico_self h') x]
  have hB := hbound r h' x
  apply sq_le_sq.mpr
  exact (abs_sub _ _).trans ((add_le_add hB.1 hB.2.1).trans
    ((two_mul B).ge.trans (le_abs_self _)))

end DifferentialGeometry.PDE.RicciFlow
end

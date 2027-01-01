/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeGradientEdge
import OriginalInteriorRestartSources

/-! # Projected edge with actual gradient energy -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "II" => 𝓘(ℝ, E)

/-- Sharp leading coefficient on the row at x. The distance is the
projected limit and no identification of metrics is assumed. -/
def nativeGradientEdgeContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D)
    {X Q : Type*} [MetricSpace X] [MetricSpace Q] (G : Set X) (j : G → M) (p : X → Q) : Prop :=
  IsSolutionOn S → Dense G → Continuous p →
    ∀ s T : ℝ,
    let μ := riemannianVolumeMeasure II M (S.family.metric s)
    ∀ k : X → Lp ℝ 2 μ, nativeRegularClock S G j s T k →
    (∀ x y : G, Tendsto (fun t => riemannianEDistOf (S.family.metric t) (j x) (j y))
      (𝓝[<] T) (𝓝 (edist (p x) (p y)))) →
    nativeProjectedEdge μ p (T - s) k ∧
    ∀ (f : C^∞⟮II, M; ℝ⟯) (B : ℝ), 0 ≤ B →
      (∀ x, |f x| ≤ B ∧ normGradSqFun (S.family.metric s) f x ≤ 1) →
      let ν := fun z => nativeRowMeasure μ (k z)
      let A := fun z => ∫ x, normGradSqFun (S.family.metric s) f x ∂ν z
      let q := T - s
      (∀ z, A z ∈ Icc 0 1 ∧
        ((∫ x, f x ^ 2 ∂ν z) - (∫ x, f x ∂ν z) ^ 2) / (2 * q) ≤ A z) ∧
      ∀ x y, let d := dist (p x) (p y)
        ((∫ v, f v ∂ν y) - (∫ v, f v ∂ν x)) ^ 2 ≤
          d ^ 2 * (A x + (3 * B ^ 2 / (2 * q * Real.sqrt (2 * q))) * d)

/-- The regular edge calculation and pointed variance use a single
choice of the proper heat, density classes and physical source clock. -/
theorem native_gradient_edge {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D)
    {X Q : Type*} [MetricSpace X] [MetricSpace Q] (G : Set X) (j : G → M) (p : X → Q) :
    nativeGradientEdgeContract S G j p := by
  intro hS hG hp s T μ k hc hd
  obtain ⟨hs, hr, hv, hl, hμ, A, L, u, hL, hu, he, hi, F, K, ht, hk⟩ := hc
  let : IsFiniteMeasure μ := hμ
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace II M
  have hedge : nativeProjectedEdge μ p (T - s) k := by
    apply native_completed_edge μ (Subtype.val : G → X) p hG.denseRange_val hp
      K (T - s) F k (sub_pos.mpr hs) hk
    intro x y
    let d (r : ℝ) := riemannianEDistOf (S.family.metric r) (j x) (j y)
    have hlim : Tendsto (fun r => (d r).toReal) (𝓝[<] T) (𝓝 (dist (p x) (p y))) := by
      rw [dist_edist]
      exact (ENNReal.tendsto_toReal (edist_ne_top _ _)).comp (hd x y)
    refine native_regular_edge S j hS s T hs hv hμ A L u hL hu he F ht x y _ _ hlim ?_
    filter_upwards [(hd x y).eventually (gt_mem_nhds (edist_lt_top _ _))] with r h
    exact ⟨ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal h.ne).symm.le⟩
  refine ⟨hedge, ?_⟩
  intro f B hB hf ν J q
  obtain ⟨b, hsb, hbt⟩ := exists_between hs
  have hcore := native_smooth_slope S s b hsb (hl b ⟨hsb, hbt⟩).1 hμ f B hB hf
  have hcmp := native_pointed_compact S j (Subtype.val : G → X) hS hG.denseRange_val
    s T hs hr hv hl hμ A L u hL hu he hi F K k ht hk
  have hj (z) : J z ∈ Icc 0 1 ∧
      ((∫ x, f x ^ 2 ∂ν z) - (∫ x, f x ∂ν z) ^ 2) / (2 * q) ≤ J z := by
    obtain ⟨hz, _, hcap, _, _⟩ :=
      native_row_measure μ (Subtype.val : G → X) K q F k hk z
    let : IsProbabilityMeasure (ν z) := hz
    refine ⟨⟨integral_nonneg (normGradSqFun_nonneg _ _), ?_⟩,
      native_cutoff_variance (S.family.metric s) (ν z) K q inferInstance hcap
        (fun h hh => hcmp h hh z) f _ hcore⟩
    have hi' : Integrable (normGradSqFun (S.family.metric s) f) (ν z) := by
      refine (integrable_const (1 : ℝ)).mono'
        (normGradSqFun_contMDiff _ f.contMDiff).continuous.aestronglyMeasurable ?_
      filter_upwards [] with x
      rw [Real.norm_eq_abs, abs_of_nonneg (normGradSqFun_nonneg _ _ _)]
      exact (hf x).2
    have h := integral_mono hi' (integrable_const (1 : ℝ)) (fun x => (hf x).2)
    rwa [integral_const, probReal_univ, one_smul] at h
  refine ⟨hj, ?_⟩
  intro x y d
  have h := hedge B f hB f.contMDiff.continuous.aestronglyMeasurable
    (ae_of_all _ (fun x => (hf x).1)) x y
  refine h.trans (mul_le_mul_of_nonneg_left (add_le_add (hj x).2 ?_) (sq_nonneg d))
  exact le_of_eq (div_mul_eq_mul_div _ _ _).symm

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_gradient_edge))

end DifferentialGeometry.PDE.RicciFlow
end

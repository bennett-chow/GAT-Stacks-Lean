/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativePointedLimit
import OriginalTraceWindowSources

/-! # Pointed Poincaré from the scalar heat paths -/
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

/-- The proper scalar assumptions include only compact initial traces.
The same row integrates both moments and the initial metric energy. -/
def nativePointedCompactContract {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D)
    {G X : Type*} [MetricSpace X] (j : G → M) (i : G → X) : Prop :=
  IsSolutionOn S → DenseRange i → ∀ s T : ℝ, s < T → s ∈ D.regular →
    nativeVarianceGeometry S s T →
    (∀ b ∈ Ioo s T, slabLogLaplacian S s (b - s) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Ioc s b, ∀ x, -C ≤ metricScalarAt (S.family.metric r) x) →
    let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M (S.family.metric s)
    IsFiniteMeasure μ →
    ∀ (A : ℝ → ℝ) (L : ℝ → M → (M →ᵇ ℝ) →ₗ[ℝ] ℝ) (u : (M →ᵇ ℝ) → ℝ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯),
      (∀ r ∈ Ioo s T, 0 ≤ A r ∧ ∀ z, nativeHeatFunctional μ (A r) (L r z)) →
      (∀ f, nativeInteriorHeat S s T (u f)) →
      (∀ f, ∀ r ∈ Ioo s T, ∀ z, u f r z = L r z f) →
      (∀ f : M →ᵇ ℝ, HasCompactSupport f → ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f →
        (∀ x, u f s x = f x) ∧ ContinuousOn (fun p : ℝ × M => u f p.1 p.2)
          (Ico s T ×ˢ (univ : Set M))) →
      ∀ (F : G → (M →ᵇ ℝ) → ℝ) (K : ℝ) (k : X → Lp ℝ 2 μ),
        (∀ y f, Tendsto (fun r => u f r (j y)) (𝓝[<] T) (𝓝 (F y f))) →
        nativeHeatRowFamily μ i K (T - s) F k →
        ∀ h : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, HasCompactSupport h →
          ∀ z, let ν := nativeRowMeasure μ (k z)
               ((∫ x, h x ^ 2 ∂ν) - (∫ x, h x ∂ν) ^ 2) / (2 * (T - s)) ≤
                 ∫ x, normGradSqFun (S.family.metric s) h x ∂ν

/-- The squared gradient of the initial datum has the same support
control. All three paths come from the given proper heat operators. -/
theorem native_pointed_compact {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D)
    {G X : Type*} [MetricSpace X] (j : G → M) (i : G → X) :
    nativePointedCompactContract S j i := by
  intro hS hi s T hs hs' hg hsl μ hμ A L u hL hu he h0 F K k ht hk h hh
  let g := S.family.metric s
  let w : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ :=
    ⟨_, normGradSqFun_contMDiff g h.contMDiff⟩
  have hw : HasCompactSupport w := by
    apply HasCompactSupport.of_support_subset_isCompact hh
    intro x hx
    by_contra hn
    apply hx
    change normGradSqFun g h x = 0
    rw [normGradSqFun_def, gradFun_eq_zero_of_eventuallyEq_zero g
      (notMem_tsupport_iff_eventuallyEq.mp hn)]
    simp
  let a : M →ᵇ ℝ := ⟨⟨h, h.contMDiff.continuous⟩,
    Metric.isBounded_range_iff.mp (hh.isCompact_range h.contMDiff.continuous).isBounded⟩
  let c : M →ᵇ ℝ := ⟨⟨w, w.contMDiff.continuous⟩,
    Metric.isBounded_range_iff.mp (hw.isCompact_range w.contMDiff.continuous).isBounded⟩
  refine native_pointed_limit μ i hi s T K F k hs hk (fun b x f => u f b (j x)) ht a c ?_
  intro b hb x
  obtain ⟨hl, C, hC, hr⟩ := hsl b hb
  have hm (f : M →ᵇ ℝ) (r : ℝ) (h' : r ∈ Ioo s T) (z : M) :=
    native_heat_moment μ (A r) (hL r h').1 (L r z) ((hL r h').2 z) f
  have hbound (f : M →ᵇ ℝ) (r : ℝ) (h' : r ∈ Ioo s T) (z : M) : |u f r z| ≤ ‖f‖ := by
    rw [he f r h']
    exact (hm f r h' z).2.1
  have hj (r : ℝ) (h' : r ∈ Ioo s T) (z : M) : u a r z ^ 2 ≤ u (a * a) r z := by
    rw [he a r h', he (a * a) r h']
    exact (hm a r h' z).1
  have start (f : M →ᵇ ℝ) (hc : HasCompactSupport f)
      (hd : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) : nativeCompactStart S s b T ⟨f, hd⟩ (u f) := by
    obtain ⟨hv, ht'⟩ := h0 f hc hd
    refine ⟨hc, hu f, ht'.mono ?_, hv, ‖f‖, fun r h' =>
      hbound f r ⟨h'.1, h'.2.trans_lt hb.2⟩⟩
    exact fun _ h' => ⟨⟨h'.1.1, h'.1.2.trans_lt hb.2⟩, h'.2⟩
  have h2 : HasCompactSupport (⇑(a * a)) := hh.mul_right (f' := (h : M → ℝ))
  exact (native_log_sandwich S hS s b T hb.1 hb.2 hs' hg hl C hC hr h
    (u a) (u (a * a)) (u c) (start a hh h.contMDiff) (start _ h2 (h * h).contMDiff)
    (start c hw w.contMDiff) hj ‖a‖ (norm_nonneg _) (hbound a) (j x)).2.1

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_pointed_compact))

end DifferentialGeometry.PDE.RicciFlow
end

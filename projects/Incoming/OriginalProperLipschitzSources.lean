/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeProperLipschitz
import OriginalHeatSegmentsSources

/-! # Sharp Lipschitz propagation strictly before the terminal time -/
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

/-- No terminal pole, distance limit or completed row is needed.
The proper representatives agree with the given heat functionals. -/
def nativeProperLipschitzContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ s T : ℝ, s < T → s ∈ D.regular →
    nativeVarianceGeometry S s T →
    (∀ b ∈ Ioo s T, slabLogLaplacian S s (b - s) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Ioc s b, ∀ x, -C ≤ metricScalarAt (S.family.metric r) x) →
    let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M (S.family.metric s)
    IsFiniteMeasure μ → ∀ W : TopologicalSpace.Opens M,
    (∀ᵐ x ∂μ, x ∈ (W : Set M)) →
    (∃ c ∈ Ioo s T, nativeOpenLogSlab S W c (c - s)) →
    ∀ (A : ℝ → ℝ) (L : ℝ → M → (M →ᵇ ℝ) →ₗ[ℝ] ℝ) (u : (M →ᵇ ℝ) → ℝ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯),
      (∀ r ∈ Ioo s T, 0 ≤ A r ∧ ∀ z, nativeHeatFunctional μ (A r) (L r z)) →
      (∀ f, nativeInteriorHeat S s T (u f)) →
      (∀ f, ∀ r ∈ Ioo s T, ∀ z, u f r z = L r z f) →
      (∀ f : M →ᵇ ℝ, HasCompactSupport f → ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f →
        (∀ x, u f s x = f x) ∧ ContinuousOn (fun p : ℝ × M => u f p.1 p.2)
          (Ico s T ×ˢ (univ : Set M))) →
      ∀ f : M →ᵇ ℝ, (∀ x y, edist (f x) (f y) ≤ riemannianEDistOf (S.family.metric s) x y) →
      ∀ b ∈ Ioo s T, let g := S.family.metric b
        (∀ x, normGradSqFun g (u f b) x ≤
          (L b x (f * f) - (L b x f) ^ 2) / (2 * (b - s)) ∧
          (L b x (f * f) - (L b x f) ^ 2) / (2 * (b - s)) ≤ 1) ∧
        ∀ x y, edist (L b x f) (L b y f) ≤ riemannianEDistOf g x y

omit [SigmaCompactSpace M] [T2Space M] in
private lemma proper_unit_distance (g : SmoothRiemannianMetric II M) (v : C^∞⟮II, M; ℝ⟯)
    (hv : ∀ z, normGradSqFun g v z ≤ 1) (x y : M) :
    edist (v x) (v y) ≤ riemannianEDistOf g x y := by
  have hd (z : M) (w : TangentSpace II z) :
      ‖(show ℝ from mfderiv II 𝓘(ℝ) v z w)‖ ≤
        (↑(1 : ℝ≥0) : ℝ) * Real.sqrt (g.inner z w w) := by
    rw [Real.norm_eq_abs, ← inner_gradFun g v z w, NNReal.coe_one]
    apply (abs_inner_le_sqrt_mul_sqrt g z _ w).trans
    exact mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt (hv z)).trans_eq Real.sqrt_one)
      (Real.sqrt_nonneg _)
  simpa using Geometry.edist_map_le_of_metric_mfderiv_bound g (C := 1) one_pos
    (v.contMDiff.of_le (by decide)) hd x y

/-- Forward and reverse bounds for the same scalar solution. The logarithmic
cutoff at the source need not extend to the evaluation time. -/
theorem native_proper_lipschitz {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeProperLipschitzContract S := by
  intro hS s T _ hs hg hsl μ hμ W hW hc A L u hL hu he h0 f hf b hb g
  obtain ⟨c, hsc, hlc⟩ := hc
  obtain ⟨hl, C, hC, hr⟩ := hsl b hb
  have hm (v : M →ᵇ ℝ) (r : ℝ) (h' : r ∈ Ioo s T) (z : M) :=
    native_heat_moment μ (A r) (hL r h').1 (L r z) ((hL r h').2 z) v
  have hbound (v : M →ᵇ ℝ) (r : ℝ) (h' : r ∈ Ioo s T) (z : M) : |u v r z| ≤ ‖v‖ := by
    rw [he v r h']
    exact (hm v r h' z).2.1
  have hj (v : M →ᵇ ℝ) (r : ℝ) (h' : r ∈ Ioo s T) (z : M) :
      u v r z ^ 2 ≤ u (v * v) r z := by
    rw [he v r h', he (v * v) r h']
    exact (hm v r h' z).1
  have start (v : M →ᵇ ℝ) (ht : HasCompactSupport v)
      (hd : ContMDiff II 𝓘(ℝ) ∞ v) : nativeCompactStart S s b T ⟨v, hd⟩ (u v) := by
    obtain ⟨hv, ht'⟩ := h0 v ht hd
    refine ⟨ht, hu v, ht'.mono ?_, hv, ‖v‖, fun r h' =>
      hbound v r ⟨h'.1, h'.2.trans_lt hb.2⟩⟩
    exact fun _ h' => ⟨⟨h'.1.1, h'.1.2.trans_lt hb.2⟩, h'.2⟩
  have hup (x : M) : (L b x (f * f) - (L b x f) ^ 2) / (2 * (b - s)) ≤ 1 := by
    refine native_proper_unit_variance S s c (A b) (b - s) W hsc.1 hlc hW hμ (hL b hb).1
      (sub_pos.mpr hb.1) (L b x) ((hL b hb).2 x) ?_ f hf
    intro a w ha hd hw
    let h : C^∞⟮II, M; ℝ⟯ := ⟨a, hd⟩
    have hwc : HasCompactSupport w := by
      apply HasCompactSupport.of_support_subset_isCompact ha
      intro z hz
      by_contra hn
      apply hz
      rw [hw, normGradSqFun_def, gradFun_eq_zero_of_eventuallyEq_zero _
        (notMem_tsupport_iff_eventuallyEq.mp hn)]
      simp
    have hwd : ContMDiff II 𝓘(ℝ) ∞ w := by
      rw [funext hw]
      exact normGradSqFun_contMDiff _ hd
    have h2 : HasCompactSupport (⇑(a * a)) := ha.mul_right (f' := (a : M → ℝ))
    have hw' := start w hwc hwd
    have hw'' : (⟨w, hwd⟩ : C^∞⟮II, M; ℝ⟯) =
        ⟨_, normGradSqFun_contMDiff (S.family.metric s) h.contMDiff⟩ := by
      ext z
      exact hw z
    rw [hw''] at hw'
    rw [← he (a * a) b hb, ← he a b hb, ← he w b hb]
    exact (native_log_sandwich S hS s b T hb.1 hb.2 hs hg hl C hC hr h
      (u a) (u (a * a)) (u w) (start a ha hd) (start _ h2 (h * h).contMDiff)
      hw' (hj a) ‖a‖ (norm_nonneg _) (hbound a) x).2.1
  have hlo (x : M) : normGradSqFun g (u f b) x ≤
      (L b x (f * f) - (L b x f) ^ 2) / (2 * (b - s)) := by
    rw [← he (f * f) b hb, ← he f b hb]
    apply (le_div_iff₀' (mul_pos two_pos (sub_pos.mpr hb.1))).mpr
    exact native_log_variance S hS s T hg _ _ (hu f) (hu (f * f)) (hj f)
      ‖f‖ (norm_nonneg _) (hbound f) b hb x
  refine ⟨fun x => ⟨hlo x, hup x⟩, ?_⟩
  intro x y
  rw [← he f b hb x, ← he f b hb y]
  exact proper_unit_distance g (u f b) (fun z => (hlo z).trans (hup z)) x y

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_proper_lipschitz))

end DifferentialGeometry.PDE.RicciFlow
end

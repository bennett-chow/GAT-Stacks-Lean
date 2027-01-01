/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeSharpSmoothing
import RicciFlow.Geometry.Flow.RicciFlow.NativeRowMeasure
import DifferentialGeometry.Geometry.Metric.SmoothLipschitz

/-! # Unit variance at a proper heat evaluation -/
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

/-- At one proper target the source cap may depend on the clock.
Compact forward variance suffices for the unit estimate on arbitrary
bounded continuous Lipschitz data. -/
def nativeProperUnitVarianceContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  ∀ (s c K q : ℝ) (W : TopologicalSpace.Opens M),
    let g := S.family.metric s
    let μ := riemannianVolumeMeasure II M g
    s < c → nativeOpenLogSlab S W c (c - s) → (∀ᵐ x ∂μ, x ∈ (W : Set M)) →
    IsFiniteMeasure μ → 0 ≤ K → 0 < q →
    ∀ L : (M →ᵇ ℝ) →ₗ[ℝ] ℝ, nativeHeatFunctional μ K L →
    (∀ f w : M →ᵇ ℝ, HasCompactSupport f → ContMDiff II 𝓘(ℝ) ∞ f →
      (∀ x, w x = normGradSqFun g f x) →
      (L (f * f) - (L f) ^ 2) / (2 * q) ≤ L w) →
    ∀ f : M →ᵇ ℝ, (∀ x y, edist (f x) (f y) ≤ riemannianEDistOf g x y) →
      (L (f * f) - (L f) ^ 2) / (2 * q) ≤ 1

open private square_control from RicciFlow.Geometry.Flow.RicciFlow.NativeSharpSmoothing

private lemma evaluation_measure {U : Type*} [TopologicalSpace U] [MeasurableSpace U]
    [BorelSpace U] [NormalSpace U] (μ : Measure U) [IsFiniteMeasure μ] [μ.WeaklyRegular]
    {K : ℝ} (hK : 0 ≤ K) {L : (U →ᵇ ℝ) →ₗ[ℝ] ℝ} (hL : nativeHeatFunctional μ K L) :
    ∃ ν : Measure U, IsProbabilityMeasure ν ∧ ν ≤ ENNReal.ofReal K • μ ∧
      ∀ f : U →ᵇ ℝ, (∫ x, f x ∂ν) = L f := by
  obtain ⟨k, hk, _⟩ := native_physical_row μ K hK L hL
  have hp : 0 ≤ᵐ[μ] (k : U → ℝ) := hk.1.mono fun _ hx => hx.1
  have hi : Integrable k μ := (Lp.memLp _).integrable (by norm_num)
  refine ⟨nativeRowMeasure μ k, ⟨?_⟩, ?_, ?_⟩
  · rw [nativeRowMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi hp, hk.2.1, ENNReal.ofReal_one]
  · rw [← withDensity_const]
    exact withDensity_mono (hk.1.mono fun _ hx => ENNReal.ofReal_le_ofReal hx.2)
  · intro f
    rw [nativeRowMeasure, integral_withDensity_eq_integral_toReal_smul₀
      (Lp.aestronglyMeasurable _).aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← hk.2.2.2 f]
    apply integral_congr_ae
    filter_upwards [hp] with x hx
    rw [ENNReal.toReal_ofReal hx, smul_eq_mul]

private lemma unit_smoothing (g : SmoothRiemannianMetric II M) (W : TopologicalSpace.Opens M)
    (f : M →ᵇ ℝ) (hf : ∀ x y, edist (f x) (f y) ≤ riemannianEDistOf g x y) :
    nativeSupportSmoothing g W f (fun _ => 1) := by
  intro K _ _ ε hε δ hδ
  obtain ⟨v, hv, ha, hb⟩ := native_sharp_smoothing g f hf ε hε δ hδ
  refine ⟨⟨v, hv⟩, fun x _ => ⟨ha x, ?_⟩⟩
  have hh := hb x (gradFun g v x)
  have hm : mvfderiv II v x (gradFun g v x) = normGradSqFun g v x :=
    (inner_gradFun g v x _).symm
  rw [hm] at hh
  exact square_control (normGradSqFun_nonneg g v x) (normGradSqFun_nonneg g v x)
    zero_le_one (one_mul _).symm.le hh

omit [SigmaCompactSpace M] in
private lemma compact_tests (g : SmoothRiemannianMetric II M) (h : C^∞⟮II, M; ℝ⟯)
    (hh : HasCompactSupport h) :
    ∃ f w : M →ᵇ ℝ, (∀ x, f x = h x) ∧ ∀ x, w x = normGradSqFun g h x := by
  have hw : HasCompactSupport (normGradSqFun g h) := by
    apply HasCompactSupport.of_support_subset_isCompact hh
    intro x hx
    by_contra hn
    apply hx
    rw [normGradSqFun_def, gradFun_eq_zero_of_eventuallyEq_zero g
      (notMem_tsupport_iff_eventuallyEq.mp hn)]
    simp
  have hc := normGradSqFun_continuous g h.contMDiff
  exact ⟨⟨⟨h, h.contMDiff.continuous⟩,
      Metric.isBounded_range_iff.mp (hh.isCompact_range h.contMDiff.continuous).isBounded⟩,
    ⟨⟨_, hc⟩, Metric.isBounded_range_iff.mp (hw.isCompact_range hc).isBounded⟩,
    fun _ => rfl, fun _ => rfl⟩

/-- Represent one proper evaluation and pass from compact sources
to the physical unit slope by the almost-everywhere cutoff theorem. -/
theorem native_proper_unit_variance {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeProperUnitVarianceContract S := by
  intro s c K q W g μ hs hl hW hμ hK _ L hL hcomp f hf
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace II M
  obtain ⟨ν, hp, hcap, he⟩ := evaluation_measure μ hK hL
  have he2 (v : M →ᵇ ℝ) : (∫ x, v x ^ 2 ∂ν) = L (v * v) := by
    rw [← he (v * v)]
    simp only [sq, BoundedContinuousFunction.mul_apply]
  have hc (h : C^∞⟮II, M; ℝ⟯) (hh : HasCompactSupport h) :
      ((∫ x, h x ^ 2 ∂ν) - (∫ x, h x ∂ν) ^ 2) / (2 * q) ≤ ∫ x, normGradSqFun g h x ∂ν := by
    obtain ⟨v, w, hv, hw⟩ := compact_tests g h hh
    have hs' : HasCompactSupport v := by rw [funext hv]; exact hh
    have hd : ContMDiff II 𝓘(ℝ) ∞ v := by rw [funext hv]; exact h.contMDiff
    have hw' : ∀ x, w x = normGradSqFun g v x := by rw [funext hv]; exact hw
    have h' := hcomp v w hs' hd hw'
    rw [← he2 v, ← he v, ← he w, funext hv, funext hw] at h'
    exact h'
  have hslope := native_open_slope S W s c hs hl hW f (fun _ => 1)
    ‖f‖ (norm_nonneg _) (fun x _ => f.norm_coe_le_norm x) (integrable_const _)
    (ae_of_all _ fun _ => zero_le_one) (unit_smoothing g W f hf)
  have hb := native_cutoff_variance g ν K q inferInstance hcap hc f _ hslope
  rw [he2 f, he f] at hb
  simpa using hb

end DifferentialGeometry.PDE.RicciFlow
end

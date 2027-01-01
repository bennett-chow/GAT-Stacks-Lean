/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeContinuousHeatTrace

/-! # Local spatial control near a regular terminal point -/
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

/-- A bound in the moving metric gives one ambient neighborhood
for all sufficiently late clocks. No terminal heat value is assumed. -/
def nativeRegularHeatModulusContract {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) : Prop :=
  ∀ (T : ℝ) (W : TopologicalSpace.Opens M) (h : SmoothRiemannianMetric 𝓘(ℝ, E) W),
    nativeTerminalMetricLimit S T W h →
    ∀ (u : ℝ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (A : ℝ), 0 ≤ A →
    (∀ᶠ r in 𝓝[<] T, ∀ y, normGradSqFun (S.family.metric r) (u r) y ≤ A) →
    ∀ x : W, ∀ ε : ℝ, 0 < ε →
      ∃ O : Set M, IsOpen O ∧ x.val ∈ O ∧ O ⊆ (W : Set M) ∧
        ∀ᶠ r in 𝓝[<] T, ∀ y ∈ O, |u r y - u r x.val| ≤ ε

local notation "II" => 𝓘(ℝ, E)
open DifferentialGeometry.Geometry.Connection

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [SigmaCompactSpace M] in
private lemma compact_heat_ball (W : TopologicalSpace.Opens M)
    (h : SmoothRiemannianMetric II W) (x : W) :
    ∃ (K : Set W) (ρ : ℝ), IsCompact K ∧ 0 < ρ ∧
      ∀ y : W, riemannianEDistOf h x y < ENNReal.ofReal ρ → y ∈ K := by
  let : RiemannianBundle (fun x : W => TangentSpace II x) := ⟨h.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : W => TangentSpace II x) :=
    ⟨h.inner, h.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : LocallyCompactSpace W := Manifold.locallyCompact_of_finiteDimensional (M := W) II
  let : RegularSpace W := inferInstance
  let : PseudoEMetricSpace W := PseudoEMetricSpace.ofRiemannianMetric II W
  obtain ⟨K, hk, hx⟩ := exists_compact_mem_nhds x
  obtain ⟨a, ha, hb⟩ := EMetric.mem_nhds_iff.mp hx
  obtain ⟨ρ, _, hr, he⟩ := ENNReal.lt_iff_exists_real_btwn.mp ha
  refine ⟨K, ρ, hk, ENNReal.ofReal_pos.mp hr, fun y hy => hb ?_⟩
  rw [Metric.mem_eball, edist_comm]
  exact hy.trans he

omit [SigmaCompactSpace M] in
private lemma restricted_heat_gradient (W : TopologicalSpace.Opens M)
    (g : SmoothRiemannianMetric II M) (f : C^∞⟮II, M; ℝ⟯) (y : W) :
    normGradSqFun (g.restrictOpen W) (fun z : W => f z) y = normGradSqFun g f y.val := by
  have hg := gradFun_restrictOpen g W f y
    (f.contMDiff.mdifferentiable (by simp)).mdifferentiableAt
  rw [mfderiv_subtype_val_apply] at hg
  rw [normGradSqFun_def, normGradSqFun_def, SmoothRiemannianMetric.restrictOpen_inner, hg]

omit [SigmaCompactSpace M] in
private lemma heat_on_ball (W : TopologicalSpace.Opens M)
    (g : SmoothRiemannianMetric II M) (h : SmoothRiemannianMetric II W)
    (f : C^∞⟮II, M; ℝ⟯) {x y : W} {ρ A d : ℝ}
    (hu : ∀ z, normGradSqFun g f z ≤ A)
    (hg : ∀ z, riemannianEDistOf h x z < ENNReal.ofReal ρ →
      ∀ v : TangentSpace II z, (g.restrictOpen W).inner z v v ≤ 2 * h.inner z v v)
    (hd : 0 ≤ d) (hr : d < ρ) (hy : riemannianEDistOf h x y ≤ ENNReal.ofReal d) :
    |f y - f x| ≤ Real.sqrt A * Real.sqrt 2 * d := by
  let u : W → ℝ := fun z => f z
  have hf : ContMDiff II 𝓘(ℝ, ℝ) 1 u :=
    (f.contMDiff.comp contMDiff_subtype_val).of_le (by decide)
  refine Geometry.abs_sub_le_mul_of_mfderiv_bound_on_ball h hf x
    (by positivity : 0 ≤ Real.sqrt A * Real.sqrt 2) ?_ hd hr hy
  intro z hz v
  have hs : normGradSqFun (g.restrictOpen W) u z ≤ A :=
    (restricted_heat_gradient W g f z).le.trans (hu z)
  rw [← inner_gradFun (g.restrictOpen W) u z v]
  refine (abs_inner_le_sqrt_mul_sqrt (g.restrictOpen W) z _ v).trans ?_
  rw [mul_assoc, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  exact mul_le_mul (Real.sqrt_le_sqrt hs) (Real.sqrt_le_sqrt (hg z hz v))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

omit [SigmaCompactSpace M] in
/-- Work in the terminal metric on a compact neighborhood. We need
only the upper bound for the moving metric on that neighborhood. -/
theorem native_regular_heat_modulus {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeRegularHeatModulusContract S := by
  intro T W h hm u A _ hu x ε he
  obtain ⟨K, ρ, hk, hr, hs⟩ := compact_heat_ball W h x
  let C := Real.sqrt A * Real.sqrt 2
  have hc : 0 ≤ C := by unfold C; positivity
  let d := min (ρ / 2) (ε / (C + 1))
  have hd : 0 < d := by unfold d; positivity
  have hdρ : d < ρ := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hdε : C * d ≤ ε := by
    have hd' : d ≤ ε / (C + 1) := min_le_right _ _
    linarith only [hd, (le_div_iff₀ (show 0 < C + 1 by positivity)).mp hd']
  let B := {y : W | riemannianEDistOf h x y < ENNReal.ofReal d}
  have ho : IsOpen B :=
    isOpen_lt (show Continuous (fun z : W => riemannianEDistOf h x z) from
      continuous_riemannianEDist h x) continuous_const
  have hx : x ∈ B := by
    change riemannianEDistOf h x x < _
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hd
  refine ⟨Subtype.val '' B, W.isOpen.isOpenMap_subtype_val _ ho, ⟨x, hx, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨z, _, rfl⟩
    exact z.property
  filter_upwards [hu, hm K hk 1 zero_lt_one] with r hru hrm
  rintro _ ⟨y, hy, rfl⟩
  refine (heat_on_ball W (S.family.metric r) h (u r) hru ?_ hd.le hdρ
    (show riemannianEDistOf h x y < ENNReal.ofReal d from hy).le).trans hdε
  intro z hz v
  have hv := (inner_bounds_of_metricTensorErrorNorm_le
    ((S.family.metric r).restrictOpen W) h hrm z (hs z hz) v).2
  norm_num at hv
  exact hv

end DifferentialGeometry.PDE.RicciFlow
end

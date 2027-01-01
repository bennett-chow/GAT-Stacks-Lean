/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeVarianceUpper
import DifferentialGeometry.Geometry.Metric.SmoothLipschitz

/-! # Intrinsic heat bounds and completed evaluations -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
open scoped ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A bound on the second moment controls oscillation across any
regular pair at finite intrinsic distance. -/
def nativeIntrinsicHeatContract (g : SmoothRiemannianMetric I M) : Prop :=
  ∀ q A : ℝ, 0 < q → 0 ≤ A → ∀ u v : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) 1 u →
    (∀ p, 2 * q * normGradSqFun g u p ≤ v p - u p ^ 2) → (∀ p, v p ≤ A ^ 2) →
    ∀ x y : M, ∀ r : ℝ, 0 ≤ r → riemannianEDistOf g x y ≤ ENNReal.ofReal r →
      |u x - u y| ≤ A / Real.sqrt (2 * q) * r

/-- A real test on a dense image, including the zero Lipschitz constant.
No injectivity or regularity of a target point is required. -/
def nativeDenseHeatContract {G X : Type*} [MetricSpace X] (i : G → X) : Prop :=
  DenseRange i → ∀ f : G → ℝ, ∀ c : ℝ, 0 ≤ c →
    (∀ x y, |f x - f y| ≤ c * dist (i x) (i y)) →
    ∃! F : C(X, ℝ), (∀ x, F (i x) = f x) ∧
      ∀ x y, |F x - F y| ≤ c * dist x y

section
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [I.Boundaryless] in
private lemma heat_pair (g : SmoothRiemannianMetric I M) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) 1 u) {c : ℝ} (hc : 0 < c)
    (h : ∀ p, Real.sqrt (normGradSqFun g u p) ≤ c)
    (x y : M) {r : ℝ} (hr : 0 ≤ r) (hd : riemannianEDistOf g x y ≤ ENNReal.ofReal r) :
    |u x - u y| ≤ c * r := by
  let C : ℝ≥0 := ⟨c, hc.le⟩
  have hder (p : M) (v : TangentSpace I p) :
      ‖(mfderiv I 𝓘(ℝ, ℝ) u p v : ℝ)‖ ≤ C * Real.sqrt (g.inner p v v) := by
    change |(show ℝ from mfderiv I 𝓘(ℝ, ℝ) u p v)| ≤ c * Real.sqrt (g.inner p v v)
    rw [← inner_gradFun g u p v]
    exact (abs_inner_le_sqrt_mul_sqrt g p _ v).trans
      (mul_le_mul_of_nonneg_right (h p) (Real.sqrt_nonneg _))
  have ht := Geometry.edist_map_le_of_metric_mfderiv_bound g (C := C) hc hu hder x y
  have hs := ht.trans (mul_le_mul_right hd (C : ℝ≥0∞))
  have hm : (C : ℝ≥0∞) = ENNReal.ofReal c := by
    change (C : ℝ≥0∞) = ENNReal.ofReal (C : ℝ)
    simp
  rw [edist_dist, Real.dist_eq, hm, ← ENNReal.ofReal_mul hc.le] at hs
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc.le hr)).mp hs

end

omit [I.Boundaryless] in
/-- Pass to the exact constant from above, also for a vanishing bound. -/
theorem native_intrinsic_heat (g : SmoothRiemannianMetric I M) :
    nativeIntrinsicHeatContract g := by
  intro q A hq ha u v hu hv hA x y r hr hd
  have hp := mul_pos two_pos hq
  let c := A / Real.sqrt (2 * q)
  have hc : 0 ≤ c := div_nonneg ha (Real.sqrt_nonneg _)
  have hg (p : M) : Real.sqrt (normGradSqFun g u p) ≤ c := by
    have h := (hv p).trans ((sub_le_self _ (sq_nonneg _)).trans (hA p))
    have hs := Real.sqrt_le_sqrt h
    rw [Real.sqrt_mul hp.le, Real.sqrt_sq ha] at hs
    exact (le_div_iff₀ (Real.sqrt_pos.mpr hp)).mpr ((mul_comm _ _).le.trans hs)
  have ht : Tendsto (fun t => t * r) (𝓝[>] c) (𝓝 (c * r)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (continuousAt_id.mul_const r)
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t ht'
  exact heat_pair g hu (hc.trans_lt ht') (fun p => (hg p).trans (le_of_lt ht')) x y hr hd

/-- The regular pair estimate descends to the range and determines the
continuous extension. No choice of geodesics in the completion is needed. -/
theorem native_dense_heat {G X : Type*} [MetricSpace X] (i : G → X) :
    nativeDenseHeatContract i := by
  classical
  intro hi f c hc h
  let w (x : X) := if hx : x ∈ range i then f hx.choose else 0
  have hw (x : G) : w (i x) = f x := by
    have hx : i x ∈ range i := mem_range_self x
    unfold w
    rw [dite_eq_left hx]
    have ha := h hx.choose x
    rw [hx.choose_spec, dist_self, mul_zero] at ha
    exact sub_eq_zero.mp (abs_nonpos_iff.mp ha)
  let C : ℝ≥0 := ⟨c, hc⟩
  have hl : LipschitzOnWith C w (range i) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    rw [Real.dist_eq, hw, hw]
    exact h x y
  obtain ⟨F, hF, he⟩ := hl.extend_real
  have hreg (x : G) : F (i x) = f x := (he (mem_range_self x)).symm.trans (hw x)
  refine ⟨⟨F, hF.continuous⟩, ⟨hreg, fun x y => ?_⟩, ?_⟩
  · change |F x - F y| ≤ (C : ℝ) * dist x y
    rw [← Real.dist_eq]
    exact hF.dist_le_mul x y
  rintro W ⟨hW, _⟩
  have heq : (W : X → ℝ) = F :=
    hi.equalizer W.continuous hF.continuous (funext fun x => (hW x).trans (hreg x).symm)
  exact ContinuousMap.ext (congrFun heq)

end DifferentialGeometry.PDE.RicciFlow
end

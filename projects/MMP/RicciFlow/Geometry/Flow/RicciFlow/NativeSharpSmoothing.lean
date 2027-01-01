/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeOpenSlope
import DifferentialGeometry.Analysis.Calculus.Manifold.LipschitzApproximation
import DifferentialGeometry.Geometry.Metric.LipschitzApproximation

/-! # Smoothing with arbitrarily small slope loss -/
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

section Smooth
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]

/-- Global smoothing, including incomplete metrics. No compact support
or extension hypothesis on the input function is needed. -/
def nativeSharpSmoothingContract (g : SmoothRiemannianMetric I M) : Prop :=
  ∀ f : M → ℝ, (∀ x y, edist (f x) (f y) ≤ riemannianEDistOf g x y) →
    ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ δ : ℝ, 0 < δ →
      ∃ u : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ u ∧ (∀ x, |u x - f x| ≤ δ) ∧
      ∀ x, ∀ v : TangentSpace I x, |mvfderiv I u x v| ≤ (1 + ε) * Real.sqrt (g.inner x v v)

end Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Compare quadratic forms on W. The smooth approximants in the
conclusion live on the original carrier. -/
def nativeRegularSmoothingContract (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (W : TopologicalSpace.Opens M) (h : SmoothRiemannianMetric 𝓘(ℝ, E) W) : Prop :=
  ∀ f τ : M → ℝ,
    (∀ x : W, 0 ≤ τ x) →
    (∀ x : W, ∀ v : TangentSpace 𝓘(ℝ, E) x,
      h.inner x v v ≤ τ x * (g.restrictOpen W).inner x v v) →
    (∀ x y : W, edist (f x) (f y) ≤ riemannianEDistOf h x y) →
    nativeSupportSmoothing g W f τ

section Scale

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ V H} [I.Boundaryless]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
variable [T2Space N] [SigmaCompactSpace N]

open DifferentialGeometry.Geometry
open private local_smooth_approx from
  DifferentialGeometry.Analysis.Calculus.Manifold.LipschitzApproximation

private lemma scaled_approx (g : SmoothRiemannianMetric I N) (F : N → ℝ) (L κ : ℝ≥0)
    (hκ : (1 : ℝ) < κ)
    (hf : ∀ x y, edist (F x) (F y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ u : N → ℝ, ContMDiff I 𝓘(ℝ) ∞ u ∧ (∀ x, |u x - F x| ≤ δ) ∧
      ∀ x, ∀ v : TangentSpace I x,
        |mvfderiv I u x v| ≤ ((κ : ℝ) ^ 2 * L + 1) * Real.sqrt (g.inner x v v) := by
  refine exists_contMDiff_approx_with_mvfderiv_bound_of_local g F ((κ : ℝ) ^ 2 * L) ?_ hd
  intro p
  obtain ⟨U, ho, hp, hs⟩ := local_smooth_approx g hf hκ p
  refine ⟨U, ho, hp, ?_⟩
  intro r hr
  obtain ⟨u, hu, he, hg⟩ := hs r hr
  exact ⟨u, hu, fun x hx => (he x hx).le, hg⟩

/-- Absorb the partition error by scaling the function before gluing.
The local charts use distortion 1+ε/6. -/
theorem native_sharp_smoothing (g : SmoothRiemannianMetric I N) :
    nativeSharpSmoothingContract g := by
  intro f hf ε he δ hd
  have he' := he.1
  let C := 2 / ε
  have hc : 0 < C := by unfold C; positivity
  let κ : ℝ≥0 := ⟨1 + ε / 6, by positivity⟩
  have hk : (1 : ℝ) < κ := lt_add_of_pos_right _ (by positivity : 0 < ε / 6)
  have hL : (‖C‖₊ : ℝ) = C := abs_of_pos hc
  have hbound : (κ : ℝ) ^ 2 * ‖C‖₊ + 1 ≤ C * (1 + ε) := by
    rw [hL]
    change (1 + ε / 6) ^ 2 * (2 / ε) + 1 ≤ 2 / ε * (1 + ε)
    field_simp
    nlinarith only [he.1, he.2]
  let F := fun x => C * f x
  have hl (x y : N) : edist (F x) (F y) ≤ (‖C‖₊ : ℝ≥0∞) * riemannianEDistOf g x y := by
    change edist (C • f x) (C • f y) ≤ _
    rw [edist_smul₀, ENNReal.smul_def, smul_eq_mul]
    exact mul_le_mul_right (hf x y) _
  obtain ⟨u, hu, ha, hb⟩ := scaled_approx g F ‖C‖₊ κ hk hl (mul_pos hc hd)
  refine ⟨fun x => C⁻¹ * u x, contMDiff_const.mul hu, ?_, ?_⟩
  · intro x
    rw [show C⁻¹ * u x - f x = C⁻¹ * (u x - F x) by
      rw [mul_sub, show F x = C * f x from rfl, inv_mul_cancel_left₀ hc.ne']]
    rw [abs_mul, abs_of_pos (inv_pos.mpr hc), inv_mul_le_iff₀ hc]
    exact ha x
  intro x v
  rw [mvfderiv_const_mul I C⁻¹ (hu.mdifferentiable (by simp) x)]
  change |C⁻¹ * mvfderiv I u x v| ≤ _
  rw [abs_mul, abs_of_pos (inv_pos.mpr hc), inv_mul_le_iff₀ hc, ← mul_assoc]
  exact (hb x v).trans (mul_le_mul_of_nonneg_right hbound (Real.sqrt_nonneg _))

end Scale

local notation "II" => 𝓘(ℝ, E)
local notation "Sc" => C^∞⟮II, M; ℝ⟯

omit [SigmaCompactSpace M] in
private lemma compact_extension (W : TopologicalSpace.Opens M) (K : Set M)
    (hk : IsCompact K) (hw : K ⊆ (W : Set M))
    (u : W → ℝ) (hu : ContMDiff II 𝓘(ℝ) ∞ u) :
    ∃ v : Sc, ∀ x : W, (x : M) ∈ K →
      (fun y : W => v (y : M)) =ᶠ[𝓝 x] u := by
  obtain ⟨χ, hχ, _, ht, _, ho⟩ :=
    DifferentialGeometry.Topology.exists_contMDiff_cutoff_of_isCompact
      (I := II) hk W.isOpen hw
  let F := nativeSublevelLift W u
  have he (x : W) : F (x : M) = u x := by
    simp only [F, nativeSublevelLift, dite_eq_left x.property]
  have hd : ContMDiff II 𝓘(ℝ) ∞ (fun x => χ x * F x) := by
    intro x
    by_cases hx : x ∈ (W : Set M)
    · apply (hχ x).mul
      apply (contMDiffAt_subtype_iff (U := W) (x := ⟨x, hx⟩)).mp
      rw [funext he]
      exact hu _
    refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (mt (@ht x) hx)] with y hy
    rw [hy, Pi.zero_apply, zero_mul]
  refine ⟨⟨_, hd⟩, ?_⟩
  intro x hx
  have h := (eventually_nhdsSet_iff_forall.mp ho) (x : M) hx
  filter_upwards [continuous_subtype_val.continuousAt.eventually h] with y hy
  change χ y * F y = u y
  rw [hy, Pi.one_apply, one_mul, he]

private lemma square_control {a b t L : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : 0 ≤ t) (hc : b ≤ t * a) (hd : |a| ≤ L * Real.sqrt b) :
    a ≤ L ^ 2 * t := by
  rcases ha.eq_or_lt with he | hp
  · rw [← he]
    positivity
  have h := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs, mul_pow, Real.sq_sqrt hb, sq] at h
  apply le_of_mul_le_mul_right _ hp
  rw [mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left hc (sq_nonneg _))

/-- Match the open smoothing near the compact set. Evaluate its derivative
on the ambient gradient itself for the sharp quadratic comparison. -/
theorem native_regular_smoothing (g : SmoothRiemannianMetric II M)
    (W : TopologicalSpace.Opens M) (h : SmoothRiemannianMetric II W) :
    nativeRegularSmoothingContract g W h := by
  intro f τ ht hc hf K hk hw ε he δ hd
  let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen II W.isOpen)
  obtain ⟨u, hu, ha, hb⟩ := native_sharp_smoothing h (fun x => f x) hf ε he δ hd
  obtain ⟨v, hv⟩ := compact_extension W K hk hw u hu
  refine ⟨v, ?_⟩
  intro x hx
  let y : W := ⟨x, hw hx⟩
  have hy := hv y hx
  have hvy : v x = u y := hy.self_of_nhds
  refine ⟨by rw [hvy]; exact ha y, ?_⟩
  let w : TangentSpace II y := gradFun g v x
  have hm : mvfderiv II u y w = normGradSqFun g v x := by
    rw [← DifferentialGeometry.Tensor.Coordinates.mvfderiv_congr_eventually w hy,
      mvfderiv_restrictOpen W v y w (v.contMDiff.mdifferentiable (by simp) x)]
    exact (inner_gradFun g v x w).symm
  have h' := hb y w
  rw [hm] at h'
  exact square_control (normGradSqFun_nonneg g v x) (metric_inner_self_nonneg h y w)
    (ht y) (hc y w) h'

end DifferentialGeometry.PDE.RicciFlow
end

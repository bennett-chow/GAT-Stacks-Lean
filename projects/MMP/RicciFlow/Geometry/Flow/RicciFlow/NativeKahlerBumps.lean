/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeRegularConcentration
import RicciFlow.Analysis.Complex.CanonicalKahlerPotentialLaplacian
import RicciFlow.Analysis.Complex.CompactFormDomination
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.TensorError

/-! # Uniform Kähler Laplacian bounds on compact regular supports -/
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
variable [T2Space M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Uniform zeroth order convergence on each compact part of the common
regular open set, measured in the terminal metric on that set alone. -/
def nativeTerminalMetricLimit {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D)
    (T : ℝ) (W : TopologicalSpace.Opens M) (h : SmoothRiemannianMetric 𝓘(ℝ, E) W) : Prop :=
  ∀ K : Set W, IsCompact K → ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[<] T, ∀ x ∈ K,
    metricTensorErrorNorm (I := 𝓘(ℝ, E))
      (Tensor0SBundle.metricTensorField ((S.family.metric t).restrictOpen W)) h x ≤ ε

/-- Use only proper Kähler metrics and the regular metric limit.
No terminal derivatives of the moving metric occur. -/
def nativeKahlerBumpsContract {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) : Prop :=
  ∀ (T : ℝ) (W : TopologicalSpace.Opens M) (h : SmoothRiemannianMetric 𝓘(ℝ, E) W),
    (∀ᶠ t in 𝓝[<] T, CanonicalKahlerPotential.IsKahler (S.family.metric t)) →
    nativeTerminalMetricLimit S T W h → nativeBumpGeometry S T W

open ComplexManifold
open private twoFormTensor twoFormTensor_apply from
  RicciFlow.Analysis.Complex.CompactFormDomination
open private trace_eq_orthonormal_sum from
  RicciFlow.Analysis.Complex.CanonicalKahlerPotentialLaplacian
open private laplace_off from RicciFlow.Geometry.Flow.RicciFlow.NativeFirstExpansion

local notation "II" => 𝓘(ℝ, E)
local notation "Sc" => C^∞⟮II, M; ℝ⟯

omit [T2Space M] in
private lemma fixed_form_bound (g : SmoothRiemannianMetric II M)
    (hg : CanonicalKahlerPotential.IsKahler g) (A : DifferentialForm II M 2)
    {K : Set M} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∀ v : TangentSpace II x,
      |A x ![v, canonicalRealTangentJ x v]| ≤ C * g.inner x v v := by
  obtain ⟨C, hC, hc⟩ := Geometry.Tensor.exists_pos_bound_norm_on_compact g
    (twoFormTensor A) hK
  refine ⟨C, hC, fun x hx v => ?_⟩
  have h := Tensor0SBundle.abs_apply_le_norm0S g x 2 (twoFormTensor A x)
    ![v, canonicalRealTangentJ x v]
  rw [twoFormTensor_apply] at h
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hg.1,
    Real.mul_self_sqrt (metric_inner_self_nonneg g x v)] at h
  exact h.trans (mul_le_mul_of_nonneg_right (hc x hx) (metric_inner_self_nonneg g x v))

private lemma fixed_laplacian_bound (g : SmoothRiemannianMetric II M)
    (hg : CanonicalKahlerPotential.IsKahler g) (φ : Sc) (x : M) (B : ℝ)
    (hb : ∀ v : TangentSpace II x,
      |DifferentialForm.exteriorDerivative (canonicalDC φ) x ![v, canonicalRealTangentJ x v]| ≤
        B * g.inner x v v) :
    |ΔG g φ x| ≤ (Module.finrank ℝ E : ℝ) * B := by
  let b := smoothOrthoFrameBasis g x
  have ho : ∀ i j, g.inner x (b i) (b j) = if i = j then (1 : ℝ) else 0 := by
    intro i j
    simpa only [b, smoothOrthoFrameBasis_apply, CurvedMapEnergy.frame]
      using CurvedMapEnergy.frame_orthonormal g x i j
  rw [laplacian_canonicalDC g hg.1 hg.2, ← MixedTrace.realTrace_eq_two_mul,
    MixedTrace.realTrace, trace_eq_orthonormal_sum g x b ho]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp_rw [MixedTrace.inner_raisedEndomorphism]
  calc
    _ ≤ ∑ _i : Fin (Module.finrank ℝ E), B := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [ho, ite_true, mul_one] using hb (b i)
    _ = _ := by simp

/-- Compare two proper metrics via their common limit on the support.
This avoids extending the terminal tensor across the deleted set. -/
theorem native_kahler_bumps {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) :
    nativeKahlerBumpsContract S := by
  intro T W h hg hm φ hc hs
  let K := (Subtype.val : W → M) ⁻¹' tsupport φ
  have hk : IsCompact K :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' hc
      (fun x hx => ⟨⟨x, hs hx⟩, rfl⟩)
  have hu := hg.and (hm K hk (1 / 2) (by norm_num))
  obtain ⟨a, ha, ht⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hu
  obtain ⟨b, hb, hb'⟩ := exists_between (show a < T from ha)
  let g := S.family.metric
  have hg' : ∀ r ∈ Ioo a T, CanonicalKahlerPotential.IsKahler (g r) :=
    fun _ hr => (ht hr).1
  have hi (r : ℝ) (hr : r ∈ Ioo a T) :=
    inner_bounds_of_metricTensorErrorNorm_le ((g r).restrictOpen W) h
      (K := K) (ε := 1 / 2) (ht hr).2
  obtain ⟨C, hC, hA⟩ := fixed_form_bound (g b) (hg' b ⟨hb, hb'⟩)
    (DifferentialForm.exteriorDerivative (canonicalDC φ)) hc
  let L := (Module.finrank ℝ E : ℝ) * (C * 3)
  have hl : 0 ≤ L := by unfold L; positivity
  refine ⟨L, a, hl, ha, fun r hr x => ?_⟩
  by_cases hx : x ∈ tsupport φ
  · have hle (v : TangentSpace II x) : (g b).inner x v v ≤ 3 * (g r).inner x v v := by
      let y : W := ⟨x, hs hx⟩
      have hbnd := (hi b ⟨hb, hb'⟩ y hx v).2
      have hrnd := (hi r hr y hx v).1
      change ((g b).restrictOpen W).inner y v v ≤ 3 * ((g r).restrictOpen W).inner y v v
      linarith only [hbnd, hrnd]
    apply (abs_le.mp (fixed_laplacian_bound (g r) (hg' r hr) φ x (C * 3) ?_)).1
    intro v
    rw [mul_assoc]
    exact (hA x hx v).trans (mul_le_mul_of_nonneg_left (hle v) hC.le)
  rw [laplace_off _ _ hx]
  exact neg_nonpos.mpr hl

end DifferentialGeometry.PDE.RicciFlow
end

/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeSoftTruncation
import RicciFlow.Geometry.Flow.RicciFlow.NativeCommonSlope

/-! # Smooth tests for all late comparison metrics -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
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
local notation "Sc" => C^∞⟮II, M; ℝ⟯

open DifferentialGeometry.Geometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.DivergenceTheorem
local notation "Met" => SmoothRiemannianMetric II M
local notation "Vec" => Cₛ^∞⟮II; E, (fun p : M => TangentSpace II p)⟯

local notation "PP" => ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝓘(ℝ, E)

open ComplexManifold

/-- Choose the smooth test before the comparison time, simultaneously
for all directions in the given compact set. -/
def nativeLateSmoothingContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  ∀ (T : ℝ) (W : TopologicalSpace.Opens M) (h : SmoothRiemannianMetric II W),
    nativeTerminalMetricLimit S T W h →
    ∀ (f : W → ℝ) (A : ℝ), 0 ≤ A → (∀ x, |f x| ≤ A) →
      (∀ x y, edist (f x) (f y) ≤ riemannianEDistOf h x y) →
      ∀ L : Set M, IsCompact L → L ⊆ (W : Set M) →
      ∀ δ : ℝ, 0 < δ → ∃ Y : Sc,
        (∀ x : W, x.val ∈ L → |Y x.val - f x| ≤ δ) ∧
        ∀ᶠ b in 𝓝[<] T, ∀ x ∈ L, ∀ u : TangentSpace II x,
          |mvfderiv II Y x u| ≤ Real.sqrt ((S.family.metric b).inner x u u)

open DifferentialGeometry.Geometry.Riemannian
open private compact_extension from RicciFlow.Geometry.Flow.RicciFlow.NativeSharpSmoothing

private lemma shrink_value {ε δ A u f : ℝ} (he : 0 < ε) (he' : ε ≤ 1 / 4)
    (hδ : ε * (4 * (A + 1)) ≤ δ) (hu : |u - f| ≤ δ / 2) (hf : |f| ≤ A) :
    |(1 - 2 * ε) * u - f| ≤ δ := by
  rw [show (1 - 2 * ε) * u - f = (1 - 2 * ε) * (u - f) - 2 * ε * f by ring]
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - 2 * ε),
    abs_of_nonneg (by positivity : 0 ≤ 2 * ε)]
  have h₁ := (mul_le_of_le_one_left (abs_nonneg (u - f))
    (by linarith : 1 - 2 * ε ≤ 1)).trans hu
  linarith only [h₁, mul_le_mul_of_nonneg_left hf he.le, hδ, he]

private lemma shrink_slope {ε d h k : ℝ} (he : 0 < ε) (he' : ε ≤ 1 / 4)
    (hh : 0 ≤ h) (hd : |d| ≤ (1 + ε) * Real.sqrt h) (hk : (1 - ε) * h ≤ k) :
    |(1 - 2 * ε) * d| ≤ Real.sqrt k := by
  have ha : 0 ≤ 1 - 2 * ε := by linarith
  rw [abs_mul, abs_of_nonneg ha]
  apply (mul_le_mul_of_nonneg_left hd ha).trans
  rw [← mul_assoc]
  have hc : (1 - 2 * ε) * (1 + ε) ≤ 1 - ε := by nlinarith [sq_nonneg ε]
  apply (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg h)).trans
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, Real.sq_sqrt hh]
  exact (mul_le_mul_of_nonneg_right (by nlinarith : (1 - ε) ^ 2 ≤ 1 - ε) hh).trans hk

/-- Rescale after smoothing. A small loss in values pays for both
the smooth slope excess and the lower quadratic comparison. -/
theorem native_late_smoothing {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeLateSmoothingContract S := by
  intro T W h hm f A ha hf hdist L hL hw δ hδ
  let ε := min (1 / 4 : ℝ) (δ / (4 * (A + 1)))
  have he : 0 < ε := by unfold ε; positivity
  have he' : ε ≤ 1 / 4 := min_le_left _ _
  have heδ : ε * (4 * (A + 1)) ≤ δ :=
    (le_div_iff₀ (by positivity : 0 < 4 * (A + 1))).mp (min_le_right _ _)
  let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen II W.isOpen)
  obtain ⟨u, hu, hval, hdu⟩ := native_sharp_smoothing h f hdist ε ⟨he, by linarith⟩
    (δ / 2) (by positivity)
  let F := fun x => (1 - 2 * ε) * u x
  have hF : ContMDiff II 𝓘(ℝ, ℝ) ∞ F := contMDiff_const.mul hu
  obtain ⟨Y, hY⟩ := compact_extension W L hL hw F hF
  refine ⟨Y, ?_, ?_⟩
  · intro x hx
    have hy : Y x.val = F x := (hY x hx).self_of_nhds
    rw [hy]
    exact shrink_value he he' heδ (hval x) (hf x)
  let K := (Subtype.val : W → M) ⁻¹' L
  have hk : IsCompact K :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' hL
      (fun x hx => ⟨⟨x, hw hx⟩, rfl⟩)
  filter_upwards [hm K hk ε he] with b hb
  intro x hx v
  let y : W := ⟨x, hw hx⟩
  let w : TangentSpace II y := v
  have hv : mvfderiv II Y x v = mvfderiv II F y w := by
    rw [← DifferentialGeometry.Tensor.Coordinates.mvfderiv_congr_eventually w (hY y hx),
      mvfderiv_restrictOpen W Y y w (Y.contMDiff.mdifferentiable (by simp) x)]
  have hl := (inner_bounds_of_metricTensorErrorNorm_le ((S.family.metric b).restrictOpen W)
    h hb y hx v).1
  rw [hv]
  unfold F
  rw [mvfderiv_const_mul II (1 - 2 * ε) (hu.mdifferentiable (by simp) y)]
  exact shrink_slope he he' (metric_inner_self_nonneg h y v) (hdu y v) hl

end DifferentialGeometry.PDE.RicciFlow
end

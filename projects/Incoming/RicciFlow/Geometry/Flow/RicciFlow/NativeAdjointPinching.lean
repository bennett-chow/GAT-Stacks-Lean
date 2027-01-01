/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeGoodClocks

/-! # Endpoint action from a preserved adjoint pairing -/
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

open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.DivergenceTheorem

local notation "Sc" => C^∞⟮I, M; ℝ⟯

attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

local notation "Met" => SmoothRiemannianMetric I M
local notation "Vec" => Cₛ^∞⟮I; E, (fun p : M => TangentSpace I p)⟯

/-- A unit field at each time pairs with the given adjoint to at least
the terminal mass. This is the input supplied by rotated transport. -/
def nativeAdjointAlignment (g : ℝ → Met) (ρ : ℝ → Sc) (u v c m : ℝ)
    (W : ℝ → ∀ x : M, TangentSpace I x) : Prop :=
  ∀ t ∈ Icc u v, ∃ Y : ∀ x : M, TangentSpace I x,
    let X := fun x => (ρ t x)⁻¹ • W (c - t) x
    let f := fun x => ρ t x * (g t).inner x (Y x) (X x)
    let μ := riemannianVolumeMeasure I M (g t)
    (∀ x, (g t).inner x (Y x) (Y x) ≤ 1) ∧ Integrable f μ ∧ m ≤ ∫ x, f x ∂μ

/-- The deficit pays for the gradient integral and bounds the mass loss.
Keep the left endpoint in the alignment assumption. -/
def nativeAdjointPinchingContract (g : ℝ → Met) : Prop :=
  ∀ (ρ : ℝ → Sc) (b u v c : ℝ), b < u → u ≤ v → v < c →
    let μ := fun t => riemannianVolumeMeasure I M (g t)
    (∀ t ∈ Ioo b c, (∀ x, 0 < ρ t x) ∧ (∫ x, ρ t x ∂μ t) = 1) →
    ∀ Z W, nativeAdjointDynamics g ρ b c Z W →
    let X := fun t x => (ρ t x)⁻¹ • W (c - t) x
    let m := ∫ x, ρ c x * (g c).inner x (Z x) (Z x) ∂μ c
    let E₁ := fun t => ∫ x, ρ t x * ambientGradientSquare (g t) (X t) x ∂μ t
    nativeAdjointAlignment g ρ u v c m W →
      0 ≤ 1 - m ∧
      (∀ t ∈ Icc u v, |(∫ x, ρ t x * (g t).inner x (X t x) (X t x) ∂μ t) - m| ≤ 1 - m) ∧
      2 * (∫ t in Ioc u v, E₁ t) ≤ 1 - m

open DifferentialGeometry.Tensor0SBundle

/-- The same terminal deficit controls the mass error and pays twice
the action on the smaller window. -/
theorem native_adjoint_pinching (g : ℝ → Met) : nativeAdjointPinchingContract g := by
  intro ρ b u v c hb huv hc μ hρ Z W hw X m E₁ hy
  have huc := huv.trans_lt hc
  have hsub : Icc u v ⊆ Ioo b c := fun _ ht => ⟨hb.trans_le ht.1, ht.2.trans_lt hc⟩
  have hu := hw.2.2.2 u ⟨hb, huc⟩
  have hm : m ≤ 1 := hu.2.2.2.2
  let M₀ := fun t => ∫ x, ρ t x * (g t).inner x (X t x) (X t x) ∂μ t
  have bounds (t) (ht : t ∈ Icc u v) : 2 * m ≤ M₀ t + 1 ∧ M₀ t ≤ 1 := by
    obtain ⟨hp, hone⟩ := hρ t (hsub ht)
    have hi : Integrable (ρ t) (μ t) :=
      Classical.byContradiction fun hn => one_ne_zero (hone.symm.trans (integral_undef hn))
    obtain ⟨hx, hm', _⟩ := hw.2.2.2 t (hsub ht)
    obtain ⟨Y, hY, hf, hle⟩ := hy t ht
    constructor
    · refine (mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
      unfold M₀
      rw [← hone, ← integral_add hm' hi, ← integral_const_mul]
      refine integral_mono (hf.const_mul 2) (hm'.add hi) fun x => ?_
      change 2 * (ρ t x * (g t).inner x (Y x) (X t x)) ≤
        ρ t x * (g t).inner x (X t x) (X t x) + ρ t x
      have hn := metric_inner_self_nonneg (g t) x (X t x - Y x)
      simp only [map_sub, sub_apply, (g t).symm x (X t x) (Y x)] at hn
      have hh : 2 * (g t).inner x (Y x) (X t x) ≤ (g t).inner x (X t x) (X t x) + 1 := by
        linarith only [hn, hY x]
      linarith only [mul_le_mul_of_nonneg_left hh (hp x).le]
    · exact (integral_mono hm' hi fun x =>
        mul_le_of_le_one_right (hp x).le (hx x)).trans hone.le
  refine ⟨sub_nonneg.mpr hm, fun t ht => ?_, ?_⟩
  · change |M₀ t - m| ≤ 1 - m
    obtain ⟨hh, hh'⟩ := bounds t ht
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hi : IntegrableOn E₁ (Ioc u c) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le huc.le).mp hu.2.2.1
  have hn : 0 ≤ᵐ[volume.restrict (Ioc u c)] E₁ := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact integral_nonneg fun x =>
      mul_nonneg ((hρ t ⟨hb.trans ht.1, ht.2⟩).1 x).le (MetricFiberData.inner_nonneg _ _)
  have hle := setIntegral_mono_set hi hn (Eventually.of_forall (Ioc_subset_Ioc_right hc.le))
  have he : M₀ u + 2 * (∫ t in u..c, E₁ t) ≤ m := hu.2.2.2.1
  rw [intervalIntegral.integral_of_le huc.le] at he
  linarith only [hle, he, (bounds u ⟨le_rfl, huv⟩).1]

end DifferentialGeometry.PDE.RicciFlow
end

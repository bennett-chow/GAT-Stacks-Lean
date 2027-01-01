/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeGaussianMass
import OriginalGibbsProbeSources

/-! # Regular chart bounds give entropy probes -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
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

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)

open DifferentialGeometry.Geometry DifferentialGeometry.Integral.DivergenceTheorem
local notation "Sc" => C^∞⟮II, M; ℝ⟯

local notation "PP" => ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
local notation "Vec" => Cₛ^∞⟮II; E, (fun p : M => TangentSpace II p)⟯

open DifferentialGeometry.Tensor.Coordinates

/-- Only J and D₀ have to be uniform as the regular pole varies. -/
def nativeRegularGaussianContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  ∀ (T : ℝ) (p : M) (J D₀ V : ℝ), 0 ≤ J →
    let g := S.family.metric
    let μ := fun t => riemannianVolumeMeasure II M (g t)
    let m : ℝ := Module.finrank ℝ E
    (∀ᶠ t in 𝓝[<] T, IsFiniteMeasure (μ t) ∧ (μ t).real univ ≤ V) →
    ∀ (h : Sc) (c L δ : ℝ) (κ : E → M) (Ω : Set E),
    HasCompactSupport h → (∀ x, h x ∈ Icc 0 1) → h p = 1 →
    0 < c → 0 ≤ L → c * L ≤ D₀ → 0 < δ →
    IsOpen Ω → ContMDiffOn II II 1 κ Ω → InjOn κ Ω → IsOpen (κ '' Ω) →
    (∀ u ∈ Ω, ‖toEuclidean u‖ ^ 2 ≤ c * (1 - h (κ u))) →
    (∀ x ∉ κ '' Ω, δ ≤ c * (1 - h x)) →
    (∀ᶠ t in 𝓝[<] T, ∀ u ∈ Ω, paramDensity (g t) κ u ≤ J) →
    (∀ᶠ t in 𝓝[<] T, ∀ x, -L ≤ ΔG (g t) h x) →
    ∀ᶠ s in 𝓝[<] T, nativeEntropyProbe S s T p (J * Real.pi ^ (m / 2) + 1) D₀

private lemma exterior_small (T m V : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ t in 𝓝[<] T,
      Real.exp (-(m / 2) * Real.log (T - t) - δ / (T - t)) * V ≤ 1 := by
  have ht : Tendsto (fun t : ℝ => T - t) (𝓝[<] T) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa only [id_eq, sub_self] using
        (tendsto_nhdsWithin_of_tendsto_nhds (s := Iio T)
          (tendsto_id : Tendsto id (𝓝 T) (𝓝 T))
          |>.const_sub T)
    · filter_upwards [self_mem_nhdsWithin] with t h using
        show 0 < T - t from sub_pos.mpr (show t < T from h)
  have hz := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (m / 2) δ hd).comp
    (tendsto_inv_nhdsGT_zero.comp ht)).mul_const V
  rw [zero_mul] at hz
  filter_upwards [hz.eventually (gt_mem_nhds zero_lt_one), self_mem_nhdsWithin] with t h hT
  have hq : 0 < T - t := sub_pos.mpr hT
  change (T - t)⁻¹ ^ (m / 2) * Real.exp (-δ * (T - t)⁻¹) * V < 1 at h
  rw [Real.rpow_def_of_pos (inv_pos.mpr hq), Real.log_inv, ← Real.exp_add] at h
  rw [show -(m / 2) * Real.log (T - t) - δ / (T - t) =
    -Real.log (T - t) * (m / 2) + -δ * (T - t)⁻¹ by ring]
  exact h.le

/-- A fixed chart suffices, with a threshold depending on its exterior gap. -/
theorem native_regular_gaussian {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeRegularGaussianContract S := by
  intro T p J D₀ V hJ g μ m hV h c L δ κ Ω hc hn hp hpos hL hD hd ho hk hi he hu hout hj hΔ
  obtain ⟨b, hb, hbl⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hΔ
  filter_upwards [hV, hj, Ioo_mem_nhdsLT hb, exterior_small T m V hd] with s hs hj' hb' hsmall
  refine ⟨h, c, L, hc, hn, hp, hpos, hL, hD, fun t ht => hbl ⟨hb'.1.trans ht.1, ht.2⟩, ?_⟩
  have hh := native_gaussian_mass (g s) hs.1 (T - s) J δ (fun x => c * (1 - h x)) κ Ω
    (sub_pos.mpr hb'.2) hJ hd (continuous_const.mul (continuous_const.sub h.contMDiff.continuous))
    (fun x => mul_nonneg hpos.le (sub_nonneg.mpr (hn x).2)) ho hk hi he.measurableSet hj' hu hout
  simp only [mul_div_right_comm c _ (T - s)] at hh
  exact hh.trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_left hs.2
    (Real.exp_pos _).le).trans hsmall))

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_regular_gaussian))

end DifferentialGeometry.PDE.RicciFlow
end

/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeOpenCutSequence
import OriginalSupportedTailSources

/-! # Compact test transfer along the capped reverse heat -/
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

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- One bound holds at every starting clock, including zero. A cap
on proper interior slices suffices for the integral estimate. -/
def nativeReverseCutTransportContract {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (c T : ℝ) (hT : 0 < T), Icc (c - T) c ⊆ D.regular →
    ∀ F : NativeSlabEvolution (c := c) S hT,
    let q := S.family.metric c
    let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M q
    let g := fun t => S.family.metric (c - T + t)
    let m := fun t => riemannianVolumeMeasure 𝓘(ℝ, E) M (g t)
    let pt := projIcc 0 T hT.le
    ∀ (k : Lp ℝ 2 μ) (B A : ℝ) (χ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯),
      let Z := fun t => F.scalarL2 k (pt (T - t))
      0 ≤ B → 0 ≤ A → HasCompactSupport χ →
      (∀ t ∈ Ioo 0 T, ∀ᵐ x ∂m t, |Z t x| ≤ B) →
      (∀ t ∈ Ioo 0 T, (∫ x, |ΔG (g t) χ x| ∂m t) ≤ A) →
      ∀ s ∈ Icc 0 T,
        |(∫ x, Z s x * χ x ∂m s) - ∫ x, k x * χ x ∂μ| ≤ B * A * T

open DifferentialGeometry.Integral.DivergenceTheorem
open private native_scalar_initial from RicciFlow.Geometry.Flow.RicciFlow.NativeCoherentRowFamily
local notation "II" => 𝓘(ℝ, E)

/-- Pair a single compact spatial test with the physical reverse solution
all the way to its terminal datum. Only interior values use the cap. -/
theorem native_reverse_cut_transport {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeReverseCutTransportContract S := by
  classical
  intro hS c T hT hr F q μ g m pt k B A χ Z hB hA hc hcap hΔ s hs
  obtain ⟨p, hp, hfix⟩ := native_reverse_fixed_test S hS c T hT hr F k
  let z := smoothToTensorH1Compl q 0 0 ⟨SmoothCcTensor.ofScalar q χ χ.contMDiff hc⟩
  let j := scalarH1ToL2 q
  have hz : (j z : M → ℝ) =ᵐ[μ] χ := by
    unfold j z
    rw [scalarH1ToL2_smoothToTensorH1Compl]
    simpa only [SmoothCcTensor.scalar0_ofScalar] using
      (SmoothCcTensor.memLp_scalar0 q (SmoothCcTensor.ofScalar q χ χ.contMDiff hc) 2).coeFn_toLp
  have hm : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts q
  have hd (t : ℝ) : MemLp (ΔG (g t) χ) 2 μ :=
    (Δ_g_contMDiff (g t) χ).continuous.memLp_of_hasCompactSupport
      (hasCompactSupport_divergence_g (g t) (hasCompactSupport_grad_g (g t) χ hc))
  let d := fun t => (hd t).toLp _
  have hd' (t : ℝ) : (d t : M → ℝ) =ᵐ[μ] laplacian (LeviCivita (g t)) (g t) χ := by
    rw [show laplacian (LeviCivita (g t)) (g t) χ = ΔG (g t) χ from
      funext (laplacian_levi_eq _ χ.contMDiff)]
    exact (hd t).coeFn_toLp
  have ha (t : ℝ) : m t ≪ μ := by
    unfold m μ
    rw [riemannianVolumeMeasure_eq_withDensity q (g t)]
    exact withDensity_absolutelyContinuous _ _
  have he (t : ℝ) (ht : t ∈ Icc 0 T) :
      p t (j z) = ∫ x, Z t x * χ x ∂m t := by
    refine (hp.2.1 t ht (j z)).2.trans (integral_congr_ae ?_)
    exact ((ha t).ae_eq hz).mono fun x hx => congrArg (Z t x * ·) hx
  have hend : p T (j z) = ∫ x, k x * χ x ∂μ := by
    have ht : Z T = k := by
      have he' : pt (T - T) = ⟨0, le_rfl, hT.le⟩ := by
        rw [sub_self]
        exact projIcc_of_mem _ ⟨le_rfl, hT.le⟩
      unfold Z
      rw [he', native_scalar_initial S hT F k]
    have ht' : m T = μ := by simp only [m, g, μ, q, sub_add_cancel]
    rw [he T ⟨hT.le, le_rfl⟩, ht, ht']
  have hb (t : ℝ) (ht : t ∈ Ioo 0 T) : ‖p t (d t)‖ ≤ B * A := by
    have hi : Integrable (fun x => |ΔG (g t) χ x|) (m t) :=
      (Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure (g t)
        (Δ_g_contMDiff (g t) χ).continuous
        (hasCompactSupport_divergence_g (g t) (hasCompactSupport_grad_g (g t) χ hc))).abs
    rw [(hp.2.1 t (Ioo_subset_Icc_self ht) (d t)).2]
    refine (norm_integral_le_of_norm_le (hi.const_mul B) ?_).trans ?_
    · filter_upwards [hcap t ht, (ha t).ae_eq (hd t).coeFn_toLp] with x hx hx'
      change ‖Z t x * d t x‖ ≤ B * |ΔG (g t) χ x|
      rw [Real.norm_eq_abs, abs_mul, show d t x = _ from hx']
      exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hΔ t ht) hB
  obtain ⟨_, hdiff⟩ := hfix z χ χ.contMDiff hz s T hs.1 hs.2 le_rfl d
    (ae_of_all _ hd')
  rw [← he s hs, ← hend, hdiff, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const_ae (C := B * A) ?_).trans ?_
  · rw [uIoc_of_le hs.2, ← ae_restrict_iff' measurableSet_Ioc,
      ← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hb t ⟨hs.1.trans_lt ht.1, ht.2⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hs.2)]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ hs.1) (mul_nonneg hB hA)

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_reverse_cut_transport))

end DifferentialGeometry.PDE.RicciFlow
end

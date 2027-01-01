/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDistanceClip
import RicciFlow.Geometry.Flow.RicciFlow.NativePotentialMass
import RicciFlow.Geometry.Flow.RicciFlow.NativeExponentialCutoff

/-! # Logarithmic gradient bound from an upper Laplacian bound -/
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

/-- Obtain the needed integrability from the volume inequality
before taking the weighted square. Neither cap enters the bound. -/
def nativeLogPotentialEnergyContract (g : SmoothRiemannianMetric I M) : Prop :=
  let μ := riemannianVolumeMeasure I M g
  IsFiniteMeasure μ →
    ∀ (L : Sc) (K : ℝ), (∀ x, 1 ≤ L x) → (∀ z : ℝ, IsCompact {x | L x ≤ z}) →
    (∃ f : M → ℝ, Integrable f μ ∧ (∫ x, f x ∂μ) ≤ K ∧
      ∀ x, 0 ≤ f x ∧ -f x ≤ ΔG g (-L) x) →
    ∀ (k : Lp ℝ 2 μ) (ρ : Sc) (A : ℝ), ⇑ρ =ᵐ[μ] k → (∀ x, 0 < ρ x) → hasRowCutoffs g ρ →
    let ν := nativeRowMeasure μ k
    let F := normGradSqFun g (fun x => Real.log (ρ x))
    IsProbabilityMeasure ν → ν ≤ ENNReal.ofReal A • μ → Integrable F ν →
    ∀ (P : Sc) (B q N : ℝ), 0 < q → 0 ≤ N → (∀ x, P x ∈ Icc 1 B) →
      (∀ x, q * ΔG g P x ≤ 2 * N) →
      let E₀ := normGradSqFun g (fun x => Real.log (P x))
      Integrable E₀ ν ∧
        3 * (q * ∫ x, E₀ x ∂ν) ≤ 8 * N + 4 * (q * ∫ x, F x ∂ν)

open private cutoff_exp from RicciFlow.Geometry.Flow.RicciFlow.NativeExponentialCutoff
open private laplace_scale from RicciFlow.Geometry.Flow.RicciFlow.NativeHeatBarrier

/-- Use a nonnegative defect for both integrations. The first gives integrability,
the second uses the signed entropy identity and preserves the physical lag. -/
theorem native_log_potential_energy (g : SmoothRiemannianMetric I M) :
    nativeLogPotentialEnergyContract g := by
  unfold nativeLogPotentialEnergyContract
  intro μ hμ L K hL hk hf k ρ A he hp hc ν F hν hcap hi P B q N hq hN hP hΔ E₀
  have hpos (x : M) := zero_lt_one.trans_le (hP x).1
  let w : Sc := ⟨fun x => Real.log (P x), fun y =>
    (Real.contDiffAt_log.mpr (hpos y).ne').contMDiffAt.comp y (P.contMDiff y)⟩
  let C := 2 * N / q
  have hC : 0 ≤ C := by unfold C; positivity
  let Y := fun x => C - ΔG g w x
  have hgrad (x : M) : E₀ x ≤ Y x := by
    have hh : ΔG g P x ≤ C := (le_div_iff₀' hq).mpr (hΔ x)
    have hmul : P x * (ΔG g w x + E₀ x) ≤ P x * C := calc
      _ = ΔG g P x := by
        rw [mul_add]
        exact (cutoff_exp g w P (fun y => (Real.exp_log (hpos y)).symm) x).1.symm
      _ ≤ C := hh
      _ ≤ _ := le_mul_of_one_le_left hC (hP x).1
    exact le_sub_iff_add_le'.mpr (le_of_mul_le_mul_left hmul (hpos x))
  let V : Sc := ContMDiffMap.const |B| + (-1 : ℝ) • w
  have hV (x : M) : V x ∈ Icc 0 |B| := by
    change |B| + -1 * Real.log (P x) ∈ _
    have hl := Real.log_nonneg (hP x).1
    have hu := Real.log_le_sub_one_of_pos (hpos x)
    constructor <;> linarith [(hP x).2, le_abs_self B]
  have huu : Integrable Y μ := by
    refine (native_potential_mass g hμ L V K C |B| Y hL hk hf hC (abs_nonneg _) hV
      (continuous_const.sub (Δ_g_contMDiff g w).continuous) ?_).1
    intro x
    refine ⟨(normGradSqFun_nonneg g w x).trans (hgrad x), ?_⟩
    unfold V Y
    rw [Δ_g_add, Δ_g_const, laplace_scale]
    linarith
  have hy : Integrable Y ν := (huu.smul_measure ENNReal.ofReal_ne_top).mono_measure hcap
  have hd : Integrable (ΔG g w) ν :=
    ((integrable_const C).sub hy).congr (ae_of_all _ fun x => sub_sub_cancel _ _)
  have hv : Integrable E₀ ν := by
    refine hy.mono' (normGradSqFun_continuous g w.contMDiff).aestronglyMeasurable ?_
    exact ae_of_all _ fun x =>
      (Real.norm_of_nonneg (normGradSqFun_nonneg g w x)).trans_le (hgrad x)
  refine ⟨hv, ?_⟩
  have ht := integral_mono (hv.add hd) (integrable_const C)
    (fun x => le_sub_iff_add_le.mp (hgrad x))
  simp only [Pi.add_apply, integral_add hv hd, integral_const, probReal_univ, one_smul] at ht
  obtain ⟨_, hn, hsq⟩ := native_entropy_gradient g k ρ w 2 he hp hc hv hi hd
  have hw : 0 ≤ (∫ x, E₀ x ∂ν) + 2 * 2 * (∫ x, ΔG g w x ∂ν) +
      2 ^ 2 * (∫ x, F x ∂ν) := (integral_nonneg hn).trans_eq hsq
  have ha := (le_div_iff₀' hq).mp ht
  linarith only [ha, mul_nonneg hq.le hw]

end DifferentialGeometry.PDE.RicciFlow
end

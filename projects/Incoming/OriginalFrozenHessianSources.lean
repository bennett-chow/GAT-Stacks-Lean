/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeFrozenHessian
import OriginalLogPotentialEnergySources

/-! # One family for the base and shifted rows -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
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

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)

open DifferentialGeometry.Geometry DifferentialGeometry.Integral.DivergenceTheorem
local notation "Sc" => C^∞⟮II, M; ℝ⟯

local notation "PP" => ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
local notation "Vec" => Cₛ^∞⟮II; E, (fun p : M => TangentSpace II p)⟯

open Tensor0SBundle

/-- One smooth family controls the logarithmic energy at the base
and the first moment under every admissible shifted measure. -/
def nativePositiveFamilyContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (a s T B : ℝ) (φ v : ℝ → Sc),
    a < s → s < T → 0 ≤ B → nativeAffinePotentialPath S a T φ v →
    (∀ t ∈ Ioo a T, ∀ x, -B ≤ S.scalar t x) →
    let q := T - s
    let g := S.family.metric s
    let μ := riemannianVolumeMeasure II M g
    let n := (Module.finrank ℂ E : ℝ)
    let N := n + B * q
    IsFiniteMeasure μ → (∃ c : ℝ, 0 < c ∧ slabLogLaplacian S s c) →
    ∀ (k : Lp ℝ 2 μ) (ρ : Sc) (A : ℝ), ⇑ρ =ᵐ[μ] k → (∀ x, 0 < ρ x) → hasRowCutoffs g ρ →
    let ν := nativeRowMeasure μ k
    let F := normGradSqFun g (fun x => Real.log (ρ x))
    IsProbabilityMeasure ν → ν ≤ ENNReal.ofReal A • μ → Integrable F ν →
    q * (∫ x, F x ∂ν) ≤ N →
    ∀ (W : TopologicalSpace.Opens M) (h : SmoothRiemannianMetric II W) (ψ : M → ℝ),
      nativeTerminalMetricLimit S T W h →
      (∀ x ∈ (W : Set M), Tendsto (fun b => φ b x) (𝓝[<] T) (𝓝 (ψ x))) →
      let P := nativePositiveTrial φ v s T B
      let Z := fun x => q * v s x + φ s x - ψ x + B * q ^ 2
      (∃ U, ∀ b ∈ Ioo s T, (∀ x, P b x ∈ Icc 1 U) ∧
        (∀ x, ∀ u : TangentSpace II x, q * nativeHermitianHessian g (P b) x u =
          g.inner x u u - 2 * (b - s) * S.ricciAt s x (vec2 u u) -
            (S.family.metric b).inner x u u) ∧
        let E₀ := normGradSqFun g (fun x => Real.log (P b x))
        Integrable E₀ ν ∧ q * (∫ x, E₀ x ∂ν) ≤ 4 * N) ∧
      (∀ x : W, ∀ u : TangentSpace II x.val,
        Tendsto (fun b => q * nativeHermitianHessian g (P b) x.val u) (𝓝[<] T)
          (𝓝 (g.inner x.val u u - 2 * q * S.ricciAt s x.val (vec2 u u) - h.inner x u u))) ∧
      (∀ x ∈ (W : Set M), Tendsto (fun b => P b x) (𝓝[<] T) (𝓝 (1 + Z x / q)) ∧
        ∀ b ∈ Ioo s T, P b x ≤ 1 + Z x / q) ∧
      ∀ (σ : ℝ → Measure M) (τ : ℝ → M → ℝ), (∀ᵐ x ∂σ s, x ∈ (W : Set M)) →
        nativeJointTraceBound s T n B σ Z τ →
        ∀ b ∈ Ioo s T, Integrable (P b) (σ s) ∧ (∫ x, P b x ∂σ s) ≤ 2 * n + 1 + B * q

/-- Domination is pointwise on the regular open. One may change the
shifted row without changing the trial or the comparison time. -/
theorem native_positive_family {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativePositiveFamilyContract S := by
  intro hS a s T B φ v has hst hB hφ hR q g μ n N hμ hL k ρ A he hp hc ν F hν hcap hi hI
    W h ψ hm hl P Z
  obtain ⟨hv, hmono, ht, hu⟩ := native_frozen_hessian S hS a s T B φ v has hst hB hφ hR
  obtain ⟨U, hU⟩ := native_frozen_log_energy S hS a s T B φ v has hst hB hφ hR
    hμ hL k ρ A he hp hc hν hcap hi hI
  have hh (b : ℝ) (hb : b ∈ Ioo s T) : (∀ x, P b x ∈ Icc 1 U) ∧
      let E₀ := normGradSqFun g (fun x => Real.log (P b x))
      Integrable E₀ ν ∧ q * (∫ x, E₀ x ∂ν) ≤ 4 * N := by
    obtain ⟨Y, hY, hy, _, _, hE⟩ := hU b hb
    have eq : P b = Y := by
      ext x
      exact (hv b hb x).trans (hY x).symm
    rw [eq]
    exact ⟨hy, hE⟩
  have hlim (x : M) (hx : x ∈ (W : Set M)) :
      Tendsto (fun b => P b x) (𝓝[<] T) (𝓝 (1 + Z x / q)) := by
    have hd : Tendsto (fun b => b - s) (𝓝[<] T) (𝓝 q) :=
      tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.sub_const s)
    have h₁ := ((hd.mul_const (v s x)).add_const (φ s x)).sub (hl x hx)
    refine (((h₁.add ((hd.pow 2).const_mul B)).div_const q).const_add 1).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hst] with b hb using (hv b hb x).symm
  have hle (x : M) (hx : x ∈ (W : Set M)) (b : ℝ) (hb : b ∈ Ioo s T) :
      P b x ≤ 1 + Z x / q := by
    apply ge_of_tendsto (hlim x hx)
    filter_upwards [Ioo_mem_nhdsLT hb.2] with c hc'
    exact hmono x hb ⟨hb.1.trans hc'.1, hc'.2⟩ hc'.1.le
  refine ⟨⟨U, fun b hb => ⟨(hh b hb).1, ht b hb, (hh b hb).2⟩⟩,
    hu W h hm, fun x hx => ⟨hlim x hx, hle x hx⟩, ?_⟩
  intro σ τ hW htr b hb
  have hdom : ∀ᵐ x ∂σ s, P b x ≤ 1 + Z x / q :=
    hW.mono fun x hx => hle x hx b hb
  have hj : Integrable (P b) (σ s) := by
    refine htr.1.mono' (P b).contMDiff.continuous.aestronglyMeasurable ?_
    filter_upwards [hdom] with x hx
    exact (Real.norm_of_nonneg (zero_le_one.trans ((hh b hb).1 x).1)).trans_le hx
  exact ⟨hj, (integral_mono_ae hj htr.1 hdom).trans htr.2.2.2.2.1⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_positive_family))

end DifferentialGeometry.PDE.RicciFlow
end

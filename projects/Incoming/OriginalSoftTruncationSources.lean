/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeSoftTruncation
import OriginalFrozenHessianSources

/-! # Pointwise scalar comparison at a proper comparison time -/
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

/-- The same smooth truncation controls every shifted row. The differential
test is on the regular source with a tolerance for smooth approximation. -/
def nativeTrialSquareContract {D : RealTimeInterval}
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
      let J := ComplexManifold.canonicalRealTangentJ (E := E) (M := M)
      ∀ b ∈ Ioo s T, ∀ K : ℝ, 0 < K → ∃ θ τ : Sc,
        (∀ x, θ x = Real.exp (-(P b x) / (2 * K)) ∧ τ x = 2 * K * (1 - θ x) ∧
          θ x ∈ Icc 0 1 ∧ τ x ∈ Icc 0 (2 * K)) ∧
        (Integrable (normGradSqFun g θ) ν ∧ Integrable (normGradSqFun g τ) ν ∧
          q * (∫ x, normGradSqFun g θ x ∂ν) ≤ 4 * N ∧
          q * (∫ x, normGradSqFun g τ x ∂ν) ≤ (2 * K) ^ 2 * (4 * N)) ∧
        (∀ (σ : ℝ → Measure M) (t : ℝ → M → ℝ), (∀ᵐ x ∂σ s, x ∈ (W : Set M)) →
          nativeJointTraceBound s T n B σ Z t →
          Integrable τ (σ s) ∧ (∫ x, τ x ∂σ s) ≤ 2 * n + 1 + B * q ∧
          (∫ x, 1 - θ x ∂σ s) ≤ (2 * n + 1 + B * q) / (2 * K)) ∧
        ∀ x, ∀ u : TangentSpace II x, ∀ d e U H : ℝ,
          g.inner x u u ≤ 1 → |U| ≤ H → 0 ≤ e →
          d ≤ Real.sqrt ((S.family.metric b).inner x u u) + e →
          θ x * (d - g.inner x u u) + U * (Real.sqrt q * mvfderiv II θ x u) ≤
            (1 - g.inner x u u) / 2 - θ x * ((b - s) * S.ricciAt s x (vec2 u u)) -
            q * (hessFun g τ x u u + hessFun g τ x (J x u) (J x u)) / 4 +
            3 * H ^ 2 / (4 * K) + e

private lemma trial_numbers {q K B R h d e U H w c p r P Q : ℝ}
    (hq : 0 < q) (hK : 0 < K) (hB : B ≤ 1) (hU : |U| ≤ H) (he : 0 ≤ e)
    (hh : 0 ≤ h) (hd : d ≤ Real.sqrt h + e) (hw : w ∈ Icc 0 1)
    (hc : c ∈ Icc (-(3 / (4 * K))) 0) (ht : q * ((P + Q) / 2) = B - 2 * R - h) :
    w * (d - B) + U * (Real.sqrt q * (c * p)) ≤
      (1 - B) / 2 - w * R - q * ((w * P + c * p ^ 2) + (w * Q + c * r ^ 2)) / 4 +
      3 * H ^ 2 / (4 * K) + e := by
  have ha := Metric.scalar_difference_square (d - e) h B R (q * P) (q * Q) w c
    (Real.sqrt q * p) (Real.sqrt q * r) U H K hh (by linarith) (by linarith) hB
    hw.1 hw.2 hK hc.1 hc.2 hU
  rw [mul_pow, mul_pow (Real.sqrt q) r, Real.sq_sqrt hq.le] at ha
  linarith only [ha, mul_le_of_le_one_left he hw.2]

/-- Keep the metric at the comparison time until after the pointwise
estimate. The error is additive, with unit coefficient. -/
theorem native_trial_square {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeTrialSquareContract S := by
  intro hS a s T B φ v has hst hB hφ hR q g μ n N hμ hL k ρ A he hp hc ν F hν hcap hi hI
    W h ψ hm hl P Z J b hb K hK
  obtain ⟨⟨_, hbase⟩, _, _, hcost⟩ := native_positive_family S hS a s T B φ v has hst hB
    hφ hR hμ hL k ρ A he hp hc hν hcap hi hI W h ψ hm hl
  obtain ⟨hP, ht, hj, hE⟩ := hbase b hb
  obtain ⟨θ, τ, hθ, hd, hg⟩ := native_soft_truncation g (P b) K (fun x => (hP x).1) hK
  have hq : 0 < q := sub_pos.mpr hst
  refine ⟨θ, τ, ?_, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨h₁, h₂, h₃, h₄, _⟩ := hθ x
    exact ⟨h₁, h₂, h₃, h₄.1, (le_min_iff.mp h₄.2).2⟩
  · obtain ⟨hi₁, hi₂, h₁, h₂⟩ := hg ν hj
    refine ⟨hi₁, hi₂, (mul_le_mul_of_nonneg_left h₁ hq.le).trans hE, ?_⟩
    apply (mul_le_mul_of_nonneg_left h₂ hq.le).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hE (sq_nonneg _)
  · intro σ t hW htr
    obtain ⟨hi', hu⟩ := hcost σ t hW htr b hb
    have hle (x : M) : τ x ≤ P b x := (le_min_iff.mp (hθ x).2.2.2.1.2).1
    have hy : Integrable τ (σ s) := hi'.mono' τ.contMDiff.continuous.aestronglyMeasurable
      (ae_of_all _ fun x => (Real.norm_of_nonneg (hθ x).2.2.2.1.1).trans_le (hle x))
    have hτ := (integral_mono hy hi' hle).trans hu
    refine ⟨hy, hτ, (le_div_iff₀' (by positivity : 0 < 2 * K)).mpr ?_⟩
    rw [← integral_const_mul]
    exact le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun x => (hθ x).2.1.symm))) hτ
  intro x u d e U H hu hU he' htest
  obtain ⟨h₁, h₂, h₃⟩ := hd x u
  rw [h₂, h₃, (hd x (J x u)).2.2]
  apply trial_numbers hq hK hu hU he' (metric_inner_self_nonneg _ x u) htest
    (hθ x).2.2.1 h₁
  rw [← mul_assoc 2 (b - s)]
  exact ht x u

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_trial_square))

end DifferentialGeometry.PDE.RicciFlow
end

/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDensityFloor
import OriginalFrameFormSources

/-! # Ordinary projective concentration on a fiber -/
noncomputable section
open scoped Topology NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- The two scalar projection squares are measurable. The frames
can be chosen pointwise. Outside the piece one may extend the
squares by the values at any one regular point on that piece. -/
def nativeProjectiveTest {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (o : X) (n : ℕ) (C t : ℝ) (W : X → ℝ) (α J : ℝ) : Prop :=
  ∃ m : ℕ, let E := EuclideanSpace ℂ (Fin m)
  ∃ (w : E) (ξ P : X → ℝ), ‖w‖ = 1 ∧ Measurable ξ ∧ Measurable P ∧
    (∀ z, ∃ v : Fin (n + 2) → E, Orthonormal ℂ v ∧
      ξ z = ‖inner ℂ (v 0) w‖ ^ 2 ∧
      P z = ∑ i : Fin (n + 1), ‖inner ℂ (v i.succ) w‖ ^ 2) ∧
    (∀ᵐ z ∂μ.restrict (Metric.ball o t), 1 - ξ z ≤ C * t ^ 2) ∧
    let δ := fun z => 1 - (1 - t ^ 2) * ξ z
    let ℓ := fun z => Real.log (δ z)
    let a := fun z => 1 / δ z
    let b := fun z => (δ z - (1 - t ^ 2) * P z) / δ z ^ 2
    let A := fun (s : ℝ) x => 1 - s + s * a x
    let B := fun (s : ℝ) x => 1 - s + s * b x
    let K := fun s x => A s x ^ n * B s x
    let σ := fun s => μ.withDensity (fun x => ENNReal.ofReal (K s x))
    let R := fun s x => (n : ℝ) * ((a x - 1) / A s x) + (b x - 1) / B s x
    let T := fun s x => (n : ℝ) / A s x + 1 / B s x
    ∀ s ∈ Ioo (0 : ℝ) 1, (∫ x, R s x ∂σ s) = 0 ∧
      ∃ p u q : X → ℝ, Integrable p (σ s) ∧ Integrable u (σ s) ∧ Integrable q (σ s) ∧
        (∀ᵐ z ∂σ s, 0 ≤ p z ∧ 0 ≤ q z ∧
          ∀ t : ℝ, 0 ≤ p z * (t * t) + 2 * u z * t + q z) ∧
        nativePartitionGreen (σ s) p α (J * ∫ x, T s x ∂σ s) ∧
        (∫ x, ℓ x * R s x ∂σ s) = -(∫ x, q x ∂σ s) ∧
        ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ →
          (∫ x, ψ (W x) * R s x ∂σ s) = -(∫ x, deriv ψ (W x) * u x ∂σ s)

/-- No derivative in the path parameter, mixed current estimate
or concentration inequality appears in the inputs. -/
def nativeProjectiveConcentrationContract : Prop :=
  ∀ {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (S : Set X) (o : X), o ∈ closure S →
    ∀ (n : ℕ) (c D L C t : ℝ), 0 < c → 0 < D → 0 < L → 0 ≤ C → 0 < t → t ≤ 1 →
    let d := 2 * (n + 1)
    (∀ᶠ y in 𝓝[S] o, nativeLogarithmicTest (μ.restrict (Metric.ball o t))
      d c D (L / t ^ d) (fun _ => 1) y) →
    ∀ (W : X → ℝ) (α J : ℝ), Continuous W → 0 ≤ α → 0 ≤ J →
    nativeProjectiveTest μ o n C t W α J →
    ∃ ν : Measure X, IsFiniteMeasure ν ∧ ν.real univ = μ.real univ ∧
      c * D * (1 / (1 + C) ^ (n + 2)) / (2 * L) ≤ ν.real (Metric.ball o t) ∧
      ∀ (ψ : ℝ → ℝ) (B : ℝ), ContDiff ℝ ∞ ψ → 0 ≤ B → (∀ s, |deriv ψ s| ≤ B) →
        |(∫ z, ψ (W z) ∂ν) - ∫ z, ψ (W z) ∂μ| ≤
          B * Real.sqrt (4 * (α * (-2 * Real.log t)) *
            (J * ((n + 1 : ℝ) * μ.real univ)) * μ.real univ)

/-- Use the same endpoint density both inside the anchor ball
and in the scalar Green comparison. No selection of a measurable
frame is needed in this passage. -/
theorem native_projective_concentration : nativeProjectiveConcentrationContract := by
  intro X _ _ _ _ μ _ S o ho n c D L C t hc hD hL hC ht ht1 d hlog W α J hw hα hJ hg
  obtain ⟨m, w, ξ, P, hw', hξ, hP, hframe, hball, hg⟩ := hg
  let δ := fun z => 1 - (1 - t ^ 2) * ξ z
  let ℓ := fun z => Real.log (δ z)
  let a := fun z => 1 / δ z
  let b := fun z => (δ z - (1 - t ^ 2) * P z) / δ z ^ 2
  let K := fun z => (1 - 1 + 1 * a z) ^ n * (1 - 1 + 1 * b z)
  have ha : Measurable a := by unfold a δ; fun_prop
  have hb : Measurable b := by unfold b δ; fun_prop
  have hk : Measurable K := by unfold K; fun_prop
  have hl : Measurable ℓ := by unfold ℓ δ; fun_prop
  have he (z : X) : (0 < a z ∧ a z ≤ 1 / t ^ 2 ∧ 0 < b z ∧ b z ≤ 1 / t ^ 2) ∧
      |ℓ z| ≤ -2 * Real.log t ∧ 0 < K z ∧
      (1 - ξ z ≤ C * t ^ 2 → 1 / (1 + C) ^ (n + 2) ≤ t ^ d * K z) := by
    obtain ⟨v, hv, hx, hy⟩ := hframe z
    obtain ⟨ha', hu, hb', hl', hv', hpos, hfloor⟩ :=
      native_projective_frame v w hv hw' t ht ht1
    obtain ⟨_, _, hk', _⟩ := hpos 1 (right_mem_Icc.mpr zero_le_one)
    unfold K a b ℓ δ
    rw [hx, hy]
    exact ⟨⟨ha', hu, hb', hl'⟩, hv', hk', hfloor C hC⟩
  have hi (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) : Integrable (fun x => ψ (W x)) μ :=
    (hψ.continuous.comp hw).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcost : 0 ≤ -2 * Real.log t :=
    mul_nonneg_of_nonpos_of_nonpos (by norm_num) (Real.log_nonpos ht.le ht1)
  obtain ⟨hfin, hmass, hbound⟩ := native_volume_green μ n a b (1 / t ^ 2) ha hb
    (fun z => (he z).1) W ℓ α (-2 * Real.log t) J hw.measurable hl hi
    (fun z => (he z).2.1) hα hcost hJ hg
  refine ⟨_, hfin, hmass, ?_, hbound⟩
  exact native_density_floor μ S o ho d c D L _ t hc hD hL (by positivity) ht hlog K hk
    (fun z => (he z).2.2.1.le) (hball.mono fun z hz => (he z).2.2.2 hz) hfin

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_projective_concentration))

end DifferentialGeometry.PDE.RicciFlow
end

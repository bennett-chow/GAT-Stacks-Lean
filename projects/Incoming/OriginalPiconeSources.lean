/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativePicone
import OriginalDyadicComparisonSources

/-! # From fixed-class oscillation to the small-support power -/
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
variable [CompactSpace M] [Nonempty M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open FCapacityCanonicalApproximation
local notation "II" => 𝓘(ℝ, E)
local notation "Sc" => C^∞⟮II, M; ℝ⟯
variable {U : Type*} [TopologicalSpace U] [ChartedSpace E U] [IsManifold 𝓘(ℝ, E) ∞ U]
variable [T2Space U] [SigmaCompactSpace U]
private local instance : MeasurableSpace U := borel U
private local instance : BorelSpace U := ⟨rfl⟩

/-- The smooth normalized density has p-norm at most K/b. Only
the support of z requires a Laplacian gain. Both the compact and
physical carriers and their measures are retained. -/
def nativeSmallSupportPowerContract (μ : Measure M) (θ h : DifferentialForm II M 2)
    (g : SmoothRiemannianMetric II U) (j : U → M) : Prop :=
  IsProbabilityMeasure μ → μ.IsOpenPosMeasure → ContMDiff II II ∞ j →
  let J := ComplexManifold.canonicalRealTangentJ (E := E) (M := M)
  let Ω := fun v : Sc => θ + manifoldDdc J v v.contMDiff
  let normalized := fun v : Sc => (∀ x, v x ≤ 0) ∧ ∃ x, v x = 0
  let good := fun v : Sc => normalized v ∧ ∀ x, PosAt (Ω v) x
  let n : ℝ := Module.finrank ℂ E
  let ν := riemannianVolumeMeasure II U g
  ∀ (m : ℕ) (p q H K C L b B c : ℝ) (F : Sc) (φ z : C^∞⟮II, U; ℝ⟯),
    0 < n → 2 * Module.finrank ℂ E ≤ m → p.HolderConjugate q → 0 ≤ K → 0 ≤ C → 0 < L →
    b ∈ Ioc (0 : ℝ) 1 → 0 ≤ B → 0 < c → (∀ x, |φ x| ≤ B) → HasCompactSupport z →
    IsReal11 θ → IsReal11 h → (∀ x, PosAt θ x) → (∀ x, PosAt h x) →
    (∀ x, SemiposAt (H • h - θ) x) →
    (∀ v : Sc, normalized v → (∀ x, SemiposAt (H • h + manifoldDdc J v v.contMDiff) x) →
      (∫ x, (-v x) ^ ((m : ℝ) * q) ∂μ) ^ (1 / q) ≤ C) →
    (∀ G : Sc, (∀ x, 0 < G x) → (∫ x, G x ∂μ) = 1 →
      ∃ v, good v ∧ ∀ x, volumeRatio (Ω v) h x = L * G x) →
    (∀ x, 0 < F x) → (∫ x, F x ∂μ) = 1 → (∫ x, F x ^ p ∂μ) ^ (1 / p) ≤ K / b →
    (∀ v, good v → (∀ x, volumeRatio (Ω v) h x = L * F x) →
      ∀ x ∈ tsupport z, c ≤ b ^ (1 / n) *
        (-laplacian (LeviCivita g) g (fun y => 1 + B + φ y - v (j y)) x)) →
    c * (∫ x, z x ^ 2 ∂ν) ≤ (1 + 2 * B + 4 * (1 + K * C) ^ (1 / (m : ℝ))) *
      b ^ (1 / n - 1 / (m : ℝ)) * ∫ x, normGradSqFun g z x ∂ν

private lemma support_scale {m n b K C B c d w : ℝ}
    (hb : b ∈ Ioc (0 : ℝ) 1) (hk : 0 ≤ K) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hm : 0 < m) (hc : 0 < c)
    (hw : w ≤ 1 + 2 * B + 4 * (1 + K / b * C) ^ (1 / m)) (hd : c ≤ b ^ (1 / n) * d) :
    c * w ≤ (1 + 2 * B + 4 * (1 + K * C) ^ (1 / m)) * b ^ (1 / n - 1 / m) * d := by
  have h := hb.1
  have he : b * (1 + K / b * C) = b + K * C := by field_simp
  have hr : b ^ (1 / m) * (1 + K / b * C) ^ (1 / m) ≤ (1 + K * C) ^ (1 / m) := by
    rw [← Real.mul_rpow h.le (by positivity), he]
    exact Real.rpow_le_rpow (by positivity) (add_le_add_left hb.2 _) (by positivity)
  have hb' := Real.rpow_le_one h.le hb.2 (show 0 ≤ 1 / m by positivity)
  let A := 1 + 2 * B + 4 * (1 + K * C) ^ (1 / m)
  have hA : 0 ≤ A := by unfold A; positivity
  have hs : b ^ (1 / m) * w ≤ A := by
    apply (mul_le_mul_of_nonneg_left hw (Real.rpow_nonneg h.le _)).trans
    unfold A
    linarith only [hr, mul_le_mul_of_nonneg_right hb' (show 0 ≤ 1 + 2 * B by positivity)]
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos h (1 / m))
  rw [Real.rpow_sub h]
  calc
    _ = c * (b ^ (1 / m) * w) := mul_left_comm _ _ _
    _ ≤ c * A := mul_le_mul_of_nonneg_left hs hc.le
    _ ≤ (b ^ (1 / n) * d) * A := mul_le_mul_of_nonneg_right hd hA
    _ = _ := by
      change _ = b ^ (1 / m) * (A * (b ^ (1 / n) / b ^ (1 / m)) * d)
      have hne := (Real.rpow_pos_of_pos h (1 / m)).ne'
      field_simp

/-- Use the potential on M for the oscillation estimate, then test
only on U with the physical metric and volume. -/
theorem native_small_support_power (μ : Measure M) (θ h : DifferentialForm II M 2)
    (g : SmoothRiemannianMetric II U) (j : U → M) :
    nativeSmallSupportPowerContract μ θ h g j := by
  intro hμ hopen hj J Ω normalized good n ν m p q H K C L b B c F φ z hn hmn hpq hK
    hC hL hb hB hc hφ hz hθ hh hθp hhp hle hmom solve hf hmass hnorm hgain
  have hd : 0 < Module.finrank ℂ E := by
    dsimp only [n] at hn
    exact_mod_cast hn
  have hm : 0 < m := lt_of_lt_of_le (Nat.mul_pos (by decide) hd) hmn
  obtain ⟨v, hv, he⟩ := solve F hf hmass
  have hosc := native_dyadic_oscillation μ θ h hμ hopen m p q H (K / b) C L F v
    hm hmn hpq (div_nonneg hK hb.1.le) hC hL hθ hh hθp hhp hle hmom solve hf hmass hnorm hv he
  let Y : C^∞⟮II, U; ℝ⟯ := ⟨fun x => 1 + B + φ x - v (j x),
    (contMDiff_const.add φ.contMDiff).sub (v.contMDiff.comp hj)⟩
  have hY (x : U) : 0 < Y x := by
    change 0 < 1 + B + φ x - v (j x)
    linarith only [(abs_le.mp (hφ x)).1, hv.1.1 (j x)]
  have hpos := hb.1
  apply native_picone g Y z c _ hY hz (by positivity)
  intro x hx
  apply support_scale hb hK hC hB (by exact_mod_cast hm) hc
  · change 1 + B + φ x - v (j x) ≤ _
    linarith only [(abs_le.mp (hφ x)).2, hosc (j x)]
  · have heq : laplacian (LeviCivita g) g Y x = ΔG g Y x :=
      laplacian_levi_eq g Y.contMDiff x
    rw [← heq]
    exact hgain v hv he x hx

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_small_support_power))

end DifferentialGeometry.PDE.RicciFlow
end

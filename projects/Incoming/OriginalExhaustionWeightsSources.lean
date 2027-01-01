/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeExhaustionWeights
import OriginalDefectMeasurabilitySources

/-! # Physical Laplacian pairing after exhaustion -/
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

/-- One nested exhaustion, with prescribed scalar limit and capped
density limit. Require the domain identity only from the compact source
to almost every upper endpoint. -/
def nativeExhaustedLaplacianPairingContract
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) : Prop :=
  ∀ T : ℝ, 0 < T →
    let ν := volume.restrict (Ioo 0 T)
    ∀ (O Ω : ℕ → Set M) (u K : ℕ → ℝ → M → ℝ)
      (v k : ℝ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (A V B : ℝ),
    let m := fun t => riemannianVolumeMeasure 𝓘(ℝ, E) M (g t)
    let H := fun t z => tensorSq (g t) (hermitianHessian (g t) z)
    let C := fun t x => metricScalarAt (g t) x ^ 2 / 2 + tensorSq (g t) (ricciBilinear (g t)) x
    (∀ j, IsOpen (O j) ∧ IsCompact (Ω j) ∧ O j ⊆ Ω j ∧ Ω j ⊆ O (j + 1)) →
    (∀ᵐ t ∂ν, IsFiniteMeasure (m t) ∧ (m t).real univ ≤ V ∧ Integrable (C t) (m t)) →
    Integrable (fun t => ∫ x, C t x ∂m t) ν →
    (∀ᵐ t ∂ν, IsKahler (g t) ∧ (∀ᵐ x ∂m t, ∀ᶠ j in atTop, x ∈ Ω j) ∧
      (∀ j, ∀ x ∈ O j, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ (u j t) x) ∧
      nativeScalarTestLimit (g t) O (fun j => u j t) (v t)) →
    (∀ j, nativeActionBound ν (fun t => (m t).restrict (Ω j)) (fun t => H t (u j t)) A) →
    HasCompactSupport φ → 0 ≤ B →
    (∀ t ∈ Ico 0 T,
      (∀ j, AEStronglyMeasurable (K j t) (m t) ∧ (∀ᵐ x ∂m t, |K j t x| ≤ B)) ∧
      (∀ᵐ x ∂m t, |k t x| ≤ B) ∧ TendstoInMeasure (m t) (fun j => K j t) atTop (k t)) →
    (∀ j, ∀ t ∈ Ioo 0 T, ∀ x ∉ O j, K j t x = 0) →
    let L := fun t => laplacian (LeviCivita (g t)) (g t)
    let R := fun t z x => 2 * tensorPair (g t) (ricciBilinear (g t)) (hessFun (g t) z) x
    let Y := fun j t => ∫ x, K j t x * L t (if t = 0 then φ else u j t) x ∂m t
    let Q := fun j t => ∫ x, K j t x * R t (u j t) x ∂m t
    let y₀ := ∫ x, k 0 x * L 0 φ x ∂m 0
    let y := fun t => ∫ x, k t x * L t (v t) x ∂m t
    let q := fun t => ∫ x, k t x * R t (v t) x ∂m t
    (∀ j, ∀ᵐ b ∂ν, IntegrableOn (Q j) (Ioo 0 b) ∧
      Y j b - Y j 0 = ∫ t in Ioo 0 b, Q j t) →
    let P := fun b => y₀ + ∫ t in Ioo 0 b, q t
    nativeActionBound ν m (fun t => H t (v t)) A ∧
      Integrable q ν ∧ (∀ j, Integrable (Q j) ν) ∧
      Tendsto (fun j => ∫ t, |Q j t - q t| ∂ν) atTop (𝓝 0) ∧
      P 0 = y₀ ∧ AbsolutelyContinuousOnInterval P 0 T ∧
      (∀ᵐ b ∂ν, HasDerivAt P (q b) b) ∧
      (∀ᵐ b ∂ν, Tendsto (fun j => Y j b) atTop (𝓝 (P b))) ∧ y =ᵐ[ν] P

open DifferentialGeometry.Integral.DivergenceTheorem

private lemma defect_congr {ν : Measure ℝ} {F G : ℕ → ℝ → ℝ}
    (h : nativePairingDefect ν F) (he : ∀ᵐ t ∂ν, ∀ j, F j t = G j t) :
    nativePairingDefect ν G := by
  obtain ⟨w, B, hw, hδ⟩ := h
  refine ⟨w, B, hw, fun δ hd => ?_⟩
  obtain ⟨⟨W, hW, ha⟩, hb⟩ := hδ δ hd
  refine ⟨⟨W, hW, fun j => ?_⟩, ?_⟩
  · filter_upwards [he, ha j] with t et ht
    rwa [← et]
  filter_upwards [he, hb] with t et ht
  intro ε hε
  filter_upwards [ht ε hε] with j hj
  rwa [← et]

private lemma compact_trace_limit {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f k : X → ℝ} {K : ℕ → X → ℝ} {B : ℝ} (hf : Integrable f μ)
    (hK : ∀ j, AEStronglyMeasurable (K j) μ ∧ ∀ᵐ x ∂μ, |K j x| ≤ B)
    (hk : TendstoInMeasure μ K atTop k) :
    Tendsto (fun j => ∫ x, K j x * f x ∂μ) atTop (𝓝 (∫ x, k x * f x ∂μ)) := by
  refine tendsto_of_subseq_tendsto fun σ hσ => ?_
  obtain ⟨τ, _, hτ⟩ := (hk.comp hσ).exists_seq_tendsto_ae
  refine ⟨τ, ?_⟩
  apply tendsto_integral_of_dominated_convergence (fun x => B * |f x|)
    (fun n => (hK (σ (τ n))).1.mul hf.1) (hf.abs.const_mul B)
  · intro n
    filter_upwards [(hK (σ (τ n))).2] with x hx
    rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  filter_upwards [hτ] with x hx
  exact hx.mul_const (f x)

/-- Identify the two mixed pairings simultaneously from the same
limits. Recover the initial term before using the primitive. -/
theorem native_exhausted_laplacian_pairing (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    nativeExhaustedLaplacianPairingContract g := by
  intro T hT ν O Ω u K v k φ A V B m H C hs hV hJ hg hu hc hB hk hz L R Y Q y₀ y q hp P
  obtain ⟨he, hE, ⟨dl, hL⟩, ⟨dr, hR⟩⟩ :=
    native_exhaustion_weights g ν O Ω u v A V hs hV hJ hg hu
  let Z := fun j t => (O j).indicator (H t (u j t))
  let Y' := fun j t => (O j).indicator (L t (u j t))
  let Q' := fun j t => (O j).indicator (R t (u j t))
  have htest : ∀ᵐ t ∂ν,
      nativeWeightedSlice (m t) B (fun _ => (Module.finrank ℝ E : ℝ))
        (fun j => Z j t) (H t (v t)) (fun j => Y' j t) (L t (v t)) (fun j => K j t) (k t) ∧
      nativeWeightedSlice (m t) B (fun x => 4 * tensorSq (g t) (ricciBilinear (g t)) x)
        (fun j => Z j t) (H t (v t)) (fun j => Q' j t) (R t (v t)) (fun j => K j t) (k t) := by
    filter_upwards [hg, ae_restrict_mem measurableSet_Ioo] with t ht ht'
    obtain ⟨hK, hcap, hlim⟩ := hk t ⟨ht'.1.le, ht'.2⟩
    exact native_geometric_weighted_slice (g t) ht.1 O Ω (fun j => u j t) (v t) (k t)
      (fun j => K j t) B hs ht.2.1 ht.2.2.1 ht.2.2.2 hK hcap hlim
  have hY' := (native_weighted_pairing_defect ν m B A dl A _ Z (fun t => H t (v t))
    Y' (fun t => L t (v t)) K (fun t => (k t : M → ℝ)) hB hL hE he
    (htest.mono fun _ h => h.1)).1
  obtain ⟨hQ', hi⟩ := native_weighted_pairing_defect ν m B A dr A _ Z (fun t => H t (v t))
    Q' (fun t => R t (v t)) K (fun t => (k t : M → ℝ)) hB hR hE he
    (htest.mono fun _ h => h.2)
  have eq (j : ℕ) (t : ℝ) (ht : t ∈ Ioo 0 T) (z : M → ℝ) :
      (∫ x, K j t x * (O j).indicator z x ∂m t) = ∫ x, K j t x * z x ∂m t := by
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ O j
    · rw [indicator_of_mem hx]
    rw [hz j t ht x hx, zero_mul, zero_mul]
  have hQ : nativePairingDefect ν (fun j t => Q j t - q t) := by
    refine defect_congr hQ' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact fun j => congrArg (· - q t) (eq j t ht (R t (u j t)))
  have hY : nativePairingDefect ν (fun j t => Y j t - y t) := by
    refine defect_congr hY' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    intro j
    simp only [Y, ite_eq_right ht.1.ne']
    exact congrArg (· - y t) (eq j t ht (L t (u j t)))
  have hI : Integrable (L 0 φ) (m 0) := by
    have heq : L 0 φ = ΔG (g 0) φ := funext (laplacian_levi_eq _ φ.contMDiff)
    rw [heq]
    exact Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure (g 0)
      (Δ_g_contMDiff (g 0) φ).continuous
      (hasCompactSupport_divergence_g (g 0) (hasCompactSupport_grad_g (g 0) φ hc))
  have h0 : Tendsto (fun j => Y j 0) atTop (𝓝 y₀) := by
    obtain ⟨hK, _, hlim⟩ := hk 0 ⟨le_rfl, hT⟩
    simpa only [Y, y₀, ite_true] using compact_trace_limit hI hK hlim
  exact ⟨he, native_measured_pairing_limit T hT Y Q y q y₀ hp h0 hi hQ hY⟩

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_exhausted_laplacian_pairing))

end DifferentialGeometry.PDE.RicciFlow
end

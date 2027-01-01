/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.PositivePowerCutoffEnergy
import CheegerColdingNaber.Geometry.Manifold.PositiveSmoothExtension

/-! Power-energy estimates require positivity and smoothness only locally. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Tensor0SBundle
  Integral.Measure Integral.DivergenceTheorem
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Positive local subsolutions have actual interior power-gradient energy
controlled by the power mass in a compact cutoff buffer. -/
theorem setIntegral_rpow_gradient_le_of_local_cutoff
    (g : SmoothRiemannianMetric I M) {f φ : M → ℝ} {A K U : Set M}
    (hA : MeasurableSet A) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) (hpos : ∀ x ∈ U, 0 < f x)
    (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hφK : tsupport φ ⊆ K)
    (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1) (hφone : EqOn φ (fun _ => 1) A)
    {p κ D : ℝ} (hp : 2 ≤ p) (hκ : 0 ≤ κ)
    (hsub : ∀ x ∈ U, -κ * f x ≤ laplacian (LeviCivita g) g f x)
    (hΔφ : ∀ x ∈ K, |ΔG g ⟨φ, hφ⟩ x| ≤ D) :
    IntegrableOn (fun x => f x ^ p) K (riemannianVolumeMeasure I M g) ∧
    IntegrableOn (normGradSqFun g (fun y => f y ^ (p / 2))) A
      (riemannianVolumeMeasure I M g) ∧
    (∫ x in A, normGradSqFun g (fun y => f y ^ (p / 2)) x
      ∂riemannianVolumeMeasure I M g) ≤
      (D + p * κ) * ∫ x in K, f x ^ p ∂riemannianVolumeMeasure I M g := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  obtain ⟨F, hF, hFp, hFeq⟩ := exists_positive_contMDiff_eq_near_closed
    hK.isClosed hU hKU hf hpos
  have hpF (q : ℝ) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => F x ^ q) := by
    intro x
    exact (Real.contDiffAt_rpow_const_of_ne (p := q) (hFp x).ne').comp_contMDiffAt (hF x)
  have hAK : A ⊆ K := by
    intro x hx
    apply hφK
    apply subset_tsupport
    change φ x ≠ 0
    rw [hφone hx]
    exact one_ne_zero
  have hgeq (x : M) (hx : x ∈ K) :
      normGradSqFun g (fun y => F y ^ (p / 2)) x =
        normGradSqFun g (fun y => f y ^ (p / 2)) x := by
    have he : (fun y => F y ^ (p / 2)) =ᶠ[𝓝 x] fun y => f y ^ (p / 2) := by
      filter_upwards [hFeq x hx] with y hy
      rw [hy]
    simp only [normGradSqFun_def, gradFun_def]
    rw [he.mfderiv_eq]
    rfl
  have hWi : IntegrableOn (fun x => F x ^ p) K μ :=
    (hpF p).continuous.continuousOn.integrableOn_compact hK
  have hEi : IntegrableOn (normGradSqFun g (fun y => F y ^ (p / 2))) A μ :=
    ((normGradSqFun_contMDiff g (hpF _)).continuous.continuousOn.integrableOn_compact
      hK).mono_set hAK
  have hW : IntegrableOn (fun x => f x ^ p) K μ := by
    apply hWi.congr_fun _ hK.measurableSet
    intro x hx
    change F x ^ p = f x ^ p
    rw [(hFeq x hx).self_of_nhds]
  have hE : IntegrableOn (normGradSqFun g (fun y => f y ^ (p / 2))) A μ := by
    apply hEi.congr_fun _ hA
    intro x hx
    exact hgeq x (hAK hx)
  refine ⟨hW, hE, ?_⟩
  have hbound := setIntegral_rpow_gradient_le_of_cutoff g hF hFp hφ hA hK hφK
    hφ0 hφ1 hφone hp hκ (fun x hx => by
      have heq := hFeq x (hφK hx)
      rw [laplacian_congr_of_eventuallyEq (LeviCivita g) g hF.contMDiffAt
        (hf.contMDiffAt (hU.mem_nhds (hKU (hφK hx)))) heq, heq.self_of_nhds]
      exact hsub x (hKU (hφK hx))) hΔφ
  have hleft : (∫ x in A, normGradSqFun g (fun y => F y ^ (p / 2)) x ∂μ) =
      ∫ x in A, normGradSqFun g (fun y => f y ^ (p / 2)) x ∂μ :=
    setIntegral_congr_fun hA (fun x hx => hgeq x (hAK hx))
  have hright : (∫ x in K, F x ^ p ∂μ) = ∫ x in K, f x ^ p ∂μ := by
    apply setIntegral_congr_fun hK.measurableSet
    intro x hx
    change F x ^ p = f x ^ p
    rw [(hFeq x hx).self_of_nhds]
  change (∫ x in A, normGradSqFun g (fun y => F y ^ (p / 2)) x ∂μ) ≤
    (D + p * κ) * ∫ x in K, F x ^ p ∂μ at hbound
  rw [hleft, hright] at hbound
  exact hbound
end DifferentialGeometry

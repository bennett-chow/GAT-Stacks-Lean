/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.WeakCutoffWeightedHessian
import CheegerColdingNaber.Geometry.Manifold.SmoothLocalExtension
/-! Positive-alpha weighted Hessian estimates from one-sided weak cutoffs. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature
  Geometry.Riemannian.VolumeComparison Tensor0SBundle Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The weak-cutoff weighted Hessian estimate retains a function smooth only
on its original harmonic domain and the original ambient volume. -/
theorem power_weighted_hessian_weak_cutoff_estimate_of_contMDiffOn
    (g : SmoothRiemannianMetric I M) {u χ : M → ℝ}
    {U A K : Set M} (hU : IsOpen U)
    (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u U) (hA : IsOpen A) (hK : IsCompact K)
    (hAK : A ⊆ K) (hKU : K ⊆ U)
    (hharm : ∀ x ∈ U, laplacian (LeviCivita g) g u x = 0)
    {κ β : ℝ} (hκ : 0 ≤ κ) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hcoef : 0 < 1 - (1 - β) * ((Module.finrank ℝ E : ℝ) - 1))
    (hRic : ricciBoundedBelowOn g U (-κ))
    {L D : ℝ} (hL0 : 0 ≤ L) (hD : 0 ≤ D)
    (hL : ∀ x ∈ K, Real.sqrt (normGradSqFun g u x) ≤ L) {Λ : ℝ≥0}
    (hχ : ∀ x y, edist (χ x) (χ y) ≤ (Λ : ENNReal) * riemannianEDistOf g x y)
    (hχc : HasCompactSupport χ) (hχK : tsupport χ ⊆ interior K)
    (hχ0 : ∀ x, 0 ≤ χ x) (hχ1 : ∀ x, χ x ≤ 1) (hχA : EqOn χ (fun _ => 1) A)
    (hupper : ∀ x : M, ∀ ψ : M → ℝ, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ ψ x →
      IsLocalMax (fun y => χ y - ψ y) x → -D ≤ laplacian (LeviCivita g) g ψ x) :
    let W := fun x => normSq0S g x 2 (hessTensorAt g u x) *
      Real.sqrt (normGradSqFun g u x) ^ (β - 2)
    IntegrableOn W A (riemannianVolumeMeasure I M g) ∧
      (β * (1 - (1 - β) * ((Module.finrank ℝ E : ℝ) - 1)) /
        (Module.finrank ℝ E : ℝ)) * (∫ x in A, W x ∂riemannianVolumeMeasure I M g) ≤
      D * (∫ x in K, L ^ β - Real.sqrt (normGradSqFun g u x) ^ β
        ∂riemannianVolumeMeasure I M g) +
      (β * κ) * ∫ x in K, Real.sqrt (normGradSqFun g u x) ^ β
        ∂riemannianVolumeMeasure I M g := by
  obtain ⟨F, hF, hFu⟩ := exists_contMDiff_eq_near_closed_of_contMDiffOn hK.isClosed hU hKU hu
  let V := U ∩ interior {x | F x = u x}
  have hV : IsOpen V := hU.inter isOpen_interior
  have hKV : K ⊆ V := fun x hx =>
    ⟨hKU hx, mem_interior_iff_mem_nhds.mpr (hFu x hx)⟩
  have hnear {x : M} (hx : x ∈ V) : F =ᶠ[𝓝 x] u := mem_interior_iff_mem_nhds.mp hx.2
  have hgrad {x : M} (hx : x ∈ V) : gradFun g F x = gradFun g u x := by
    rw [gradFun_def, gradFun_def, (hnear hx).mfderiv_eq]
    rfl
  have he {x : M} (hx : x ∈ V) : normGradSqFun g F x = normGradSqFun g u x := by
    simp only [normGradSqFun_def, hgrad hx]
  have hhess {x : M} (hx : x ∈ V) : hessTensorAt g F x = hessTensorAt g u x := by
    ext v
    have hv : v = vec2 (I := I) (v 0) (v 1) := by
      funext i
      fin_cases i <;> rfl
    rw [hv, hessTensorAt_apply, hessTensorAt_apply, hessFun_congr g (hnear hx)]
  have hFharm (x : M) (hx : x ∈ V) : laplacian (LeviCivita g) g F x = 0 := by
    rw [laplacian_congr_of_eventuallyEq (LeviCivita g) g hF.contMDiffAt
      (hu.contMDiffAt (hU.mem_nhds hx.1)) (hnear hx)]
    exact hharm x hx.1
  have hFL (x : M) (hx : x ∈ K) : Real.sqrt (normGradSqFun g F x) ≤ L := by
    rw [he (hKV hx)]
    exact hL x hx
  obtain ⟨hi, hb⟩ := power_weighted_hessian_weak_cutoff_estimate g hF hV hA hK hAK hKV
    hFharm hκ hβ0 hβ1 hcoef (fun x hx v => hRic x hx.1 v)
    hL0 hD hFL hχ hχc hχK hχ0 hχ1 hχA hupper
  let μ := riemannianVolumeMeasure I M g
  let WF := fun x => normSq0S g x 2 (hessTensorAt g F x) *
    Real.sqrt (normGradSqFun g F x) ^ (β - 2)
  let W := fun x => normSq0S g x 2 (hessTensorAt g u x) *
    Real.sqrt (normGradSqFun g u x) ^ (β - 2)
  have hWA (x : M) (hx : x ∈ A) : WF x = W x := by
    dsimp only [WF, W]
    rw [he (hKV (hAK hx)), hhess (hKV (hAK hx))]
  refine ⟨hi.congr_fun hWA hA.measurableSet, ?_⟩
  have hWint : (∫ x in A, WF x ∂μ) = ∫ x in A, W x ∂μ :=
    setIntegral_congr_fun hA.measurableSet hWA
  have hdef : (∫ x in K, L ^ β - Real.sqrt (normGradSqFun g F x) ^ β ∂μ) =
      ∫ x in K, L ^ β - Real.sqrt (normGradSqFun g u x) ^ β ∂μ := by
    apply setIntegral_congr_fun hK.measurableSet
    intro x hx
    change L ^ β - Real.sqrt (normGradSqFun g F x) ^ β =
      L ^ β - Real.sqrt (normGradSqFun g u x) ^ β
    rw [he (hKV hx)]
  have hq : (∫ x in K, Real.sqrt (normGradSqFun g F x) ^ β ∂μ) =
      ∫ x in K, Real.sqrt (normGradSqFun g u x) ^ β ∂μ := by
    apply setIntegral_congr_fun hK.measurableSet
    intro x hx
    change Real.sqrt (normGradSqFun g F x) ^ β = Real.sqrt (normGradSqFun g u x) ^ β
    rw [he (hKV hx)]
  change _ * (∫ x in A, WF x ∂μ) ≤ _ at hb
  rw [hWint, hdef, hq] at hb
  exact hb

end DifferentialGeometry

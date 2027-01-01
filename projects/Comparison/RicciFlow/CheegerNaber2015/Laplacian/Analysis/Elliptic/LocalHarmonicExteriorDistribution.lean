/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.HarmonicExteriorDistribution

/-! Distributional lower bounds for the original harmonic differential wedge. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology BigOperators
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Integral.Measure Integral.DivergenceTheorem Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The actual original differential wedge has its Ricci/Hessian lower bound as
a distribution, with no exclusion of its rank-loss locus. -/
theorem neg_exterior_norm_isLaplacianLEDistributionalOn_of_contMDiffOn_harmonic
    (g : SmoothRiemannianMetric I M) {k : ℕ} (u : Fin k → M → ℝ)
    {U : Set M} (hU : IsOpen U) (hu : ∀ a, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u a) U)
    (hharm : ∀ a, ∀ x ∈ U, laplacian (LeviCivita g) g (u a) x = 0)
    {L κ : ℝ} (hL0 : 0 ≤ L) (hκ : 0 ≤ κ)
    (hL : ∀ x ∈ U, ∀ a,
      Real.sqrt (g.inner x (gradFun g (u a) x) (gradFun g (u a) x)) ≤ L)
    (hRic : ricciBoundedBelowOn g U (-κ)) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let q : M → ℝ := fun x =>
      letI : NormedSpace ℝ (TangentSpace I x) := inferInstance
      letI : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
      ‖exteriorPower.ιMulti ℝ k (show Fin k → TangentSpace I x →L[ℝ] ℝ from
        fun a => mfderiv I 𝓘(ℝ, ℝ) (u a) x)‖;
    IsLaplacianLEDistributionalOn g (fun x => -q x)
      (fun x => (k : ℝ) * κ * q x +
        L ^ (k - 2) * (k : ℝ) * ∑ a, normSq0S g x 2 (hessTensorAt g (u a) x)) U := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let q : M → ℝ := fun x =>
    letI : NormedSpace ℝ (TangentSpace I x) := inferInstance
    letI : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
    ‖exteriorPower.ιMulti ℝ k (show Fin k → TangentSpace I x →L[ℝ] ℝ from
      fun a => mfderiv I 𝓘(ℝ, ℝ) (u a) x)‖
  have hq0 (x : M) : 0 ≤ q x := by
    let : NormedSpace ℝ (TangentSpace I x) := inferInstance
    let : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
    exact norm_nonneg _
  classical
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have he := contMDiffOn_norm_exterior_mfderiv_sq g u hU hu
  change ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x => q x ^ 2) U at he
  have hqc : ContinuousOn q U := by
    have hh := he.continuousOn.sqrt
    simpa only [Real.sqrt_sq (hq0 _)] using hh
  have hH (a : Fin k) : ContinuousOn (fun x => normSq0S g x 2 (hessTensorAt g (u a) x)) U :=
    fun x hx => (continuousAt_normSq_hessTensorAt_of_contMDiffOn g hU (hu a) hx).continuousWithinAt
  let b := fun x => (k : ℝ) * κ * q x +
    L ^ (k - 2) * (k : ℝ) * ∑ a, normSq0S g x 2 (hessTensorAt g (u a) x)
  have hb : ContinuousOn b U := (continuousOn_const.mul hqc).add
    (continuousOn_const.mul (continuousOn_finsetSum _ (fun a _ => hH a)))
  refine ⟨hU, hqc.neg.locallyIntegrableOn hU.measurableSet,
    hb.locallyIntegrableOn hU.measurableSet, ?_⟩
  intro φ hφc hφU hφ0
  choose F hF hFu using fun a => exists_contMDiff_eq_near_closed_of_contMDiffOn
    (isClosed_tsupport φ) hU hφU (hu a)
  let V := U ∩ ⋂ a, interior {x | F a x = u a x}
  have hV : IsOpen V := hU.inter (isOpen_iInter_of_finite (fun _ => isOpen_interior))
  have hKV : tsupport φ ⊆ V := fun x hx =>
    ⟨hφU hx, mem_iInter.mpr (fun a => mem_interior_iff_mem_nhds.mpr (hFu a x hx))⟩
  have hnear (a : Fin k) {x : M} (hx : x ∈ V) : F a =ᶠ[𝓝 x] u a :=
    mem_interior_iff_mem_nhds.mp (mem_iInter.mp hx.2 a)
  have hgrad (a : Fin k) {x : M} (hx : x ∈ V) :
      gradFun g (F a) x = gradFun g (u a) x := by
    rw [gradFun_def, gradFun_def, (hnear a hx).mfderiv_eq]
    rfl
  have hhess (a : Fin k) {x : M} (hx : x ∈ V) :
      hessTensorAt g (F a) x = hessTensorAt g (u a) x := by
    ext v
    have hv : v = vec2 (I := I) (v 0) (v 1) := by
      funext i
      fin_cases i <;> rfl
    rw [hv, hessTensorAt_apply, hessTensorAt_apply, hessFun_congr g (hnear a hx)]
  have hFharm (a : Fin k) (x : M) (hx : x ∈ V) :
      laplacian (LeviCivita g) g (F a) x = 0 := by
    rw [laplacian_congr_of_eventuallyEq (LeviCivita g) g (hF a).contMDiffAt
      ((hu a).contMDiffAt (hU.mem_nhds hx.1)) (hnear a hx)]
    exact hharm a x hx.1
  have hFL (x : M) (hx : x ∈ V) (a : Fin k) :
      Real.sqrt (g.inner x (gradFun g (F a) x) (gradFun g (F a) x)) ≤ L := by
    rw [hgrad a hx]
    exact hL x hx.1 a
  let qF : M → ℝ := fun x =>
    letI : NormedSpace ℝ (TangentSpace I x) := inferInstance
    letI : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
    ‖exteriorPower.ιMulti ℝ k (show Fin k → TangentSpace I x →L[ℝ] ℝ from
      fun a => mfderiv I 𝓘(ℝ, ℝ) (F a) x)‖
  let bF := fun x => (k : ℝ) * κ * qF x +
    L ^ (k - 2) * (k : ℝ) * ∑ a, normSq0S g x 2 (hessTensorAt g (F a) x)
  have hqeq {x : M} (hx : x ∈ V) : qF x = q x := by
    dsimp only [qF, q]
    congr 1
    congr 1
    funext a
    exact (hnear a hx).mfderiv_eq
  have hbeq {x : M} (hx : x ∈ V) : bF x = b x := by
    simp only [bF, b, hqeq hx, hhess _ hx]
  have hw := neg_harmonic_exterior_norm_isLaplacianLEDistributionalOn
    g F hF hV hFharm hL0 hκ hFL (fun x hx v => hRic x hx.1 v)
  change IsLaplacianLEDistributionalOn g (fun x => -qF x) bF V at hw
  have ht := hw.test_le φ hφc hKV hφ0
  have hl : (fun x => -qF x * ΔG g φ x) = (fun x => -q x * ΔG g φ x) := by
    funext x
    by_cases hx : x ∈ tsupport φ
    · rw [hqeq (hKV hx)]
    · have hz : ΔG g φ x = 0 := by
        change ΔG g ⟨φ, φ.contMDiff⟩ x = 0
        rw [← laplacian_levi_eq g φ.contMDiff x,
          laplacian_congr_of_eventuallyEq (LeviCivita g) g φ.contMDiff.contMDiffAt
            contMDiffAt_const (notMem_tsupport_iff_eventuallyEq.mp hx), laplacian_const]
      simp only [hz, mul_zero]
  have hr : (fun x => bF x * φ x) = (fun x => b x * φ x) := by
    funext x
    by_cases hx : x ∈ tsupport φ
    · rw [hbeq (hKV hx)]
    · rw [image_eq_zero_of_notMem_tsupport hx]
      simp only [mul_zero]
  rwa [hl, hr] at ht
end DifferentialGeometry

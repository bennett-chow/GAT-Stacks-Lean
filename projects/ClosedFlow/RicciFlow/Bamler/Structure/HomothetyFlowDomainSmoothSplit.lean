/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.HomothetyFlowConformalSplit
import RicciFlow.Bamler.Structure.HomothetyFlowCurveUniqueProof
import DifferentialGeometry.External.TauCeti.Geometry.Manifold.IntegralCurve.Flow

/-! # Box 2.18, (Cf-1): the homothety flow domain is open and the flow map is differentiable

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 2.18 (l.750–771), behind l.770.
The target is (Cf-1) `HomothetyFlowDomainSmoothStatement` (`HomothetyFlowConformalSplit.lean`).
Write `W = -2∇f`, `D_τ` (`homothetyFlowDomain`) and `Φ_τ` (`homothetyFlowMap`).

The route goes through the maximal flow of TauCeti (vendored in the foundation):
`isOpen_maximalIntegralCurveFlowDomain` (the domain `{(x, t) : t ∈ J(x)}` of the maximal flow is
open) and `contMDiffOn_maximalIntegralCurve` (the maximal flow is smooth on it). No subdivision of
`[0, τ]` is needed.

* `mem_maximalIntegralCurveInterval_of_isMIntegralCurveOn_Icc` (generic): an integral curve on
  `[0, τ]` from `x` puts `τ` in the maximal interval `J(x)`. Otherwise `b = sup J(x) ≤ τ`, the
  maximal curve equals the given curve on `[0, b)` (uniqueness on `Icc`), so it converges to the
  given curve's value at `b` as `t → b⁻`, against the escape lemma
  `not_mapClusterPt_nhdsLT_maximalIntegralCurve`.
* `homothetyFlowDomain_eq_preimage`: `D_τ = {x : τ ∈ J(x)}` for `τ ≥ 0`.
* `homothetyFlowMap_eq_maximalIntegralCurve`: `Φ_τ = maximalIntegralCurve W · τ` on `D_τ`
  (uniqueness (Hv-1)).
* `homothetyFlowDomainSmooth`: (Cf-1), PROVED.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

section Generic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I 1 M] [BoundarylessManifold I M] [T2Space M]
  {v : (x : M) → TangentSpace I x}

/-- **An integral curve on `[0, τ]` lies inside the maximal interval.** For a `C¹` vector field on
a Hausdorff boundaryless manifold modelled on a finite-dimensional space, if `γ` is an integral
curve of `v` on `[0, τ]` (`τ ≥ 0`) with `γ 0 = x`, then `τ` lies in the maximal interval of
existence of the integral curve through `x`. -/
theorem mem_maximalIntegralCurveInterval_of_isMIntegralCurveOn_Icc
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    {γ : ℝ → M} {x : M} {τ : ℝ} (hτ : 0 ≤ τ) (hγ : IsMIntegralCurveOn γ v (Icc 0 τ))
    (h0 : γ 0 = x) : τ ∈ maximalIntegralCurveInterval v x := by
  have _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  set J := maximalIntegralCurveInterval v x with hJ
  have hJ0 : (0 : ℝ) ∈ J := zero_mem_maximalIntegralCurveInterval (hv x)
  by_contra hτJ
  have hub : ∀ s ∈ J, s ≤ τ := fun s hs ↦ le_of_not_gt fun hlt ↦
    hτJ (ordConnected_maximalIntegralCurveInterval.out hJ0 hs ⟨hτ, hlt.le⟩)
  have hb : IsLUB J (sSup J) := isLUB_csSup ⟨0, hJ0⟩ ⟨τ, hub⟩
  have hbτ : sSup J ≤ τ := csSup_le ⟨0, hJ0⟩ hub
  obtain ⟨-, -, hb0, -⟩ := exists_Ioo_subset_maximalIntegralCurveInterval_of_isLUB hJ0 hb
  have heq : EqOn (maximalIntegralCurve v x) γ (Ioo 0 (sSup J)) := by
    intro s hs
    obtain ⟨s', hs'J, hss', -⟩ := hb.exists_between hs.2
    have hsub : Icc 0 s ⊆ J := fun r hr ↦
      ordConnected_maximalIntegralCurveInterval.out hJ0 hs'J ⟨hr.1, hr.2.trans hss'.le⟩
    refine isMIntegralCurveOn_Icc_eqOn_of_mem hv
      ((isMIntegralCurveOn_maximalIntegralCurve hv).mono hsub)
      (hγ.mono (Icc_subset_Icc_right (hs.2.le.trans hbτ))) ⟨le_rfl, hs.1.le⟩
      (by rw [maximalIntegralCurve_zero hJ0, h0]) ⟨hs.1.le, le_rfl⟩
  have hγb : Tendsto γ (𝓝[<] (sSup J)) (𝓝 (γ (sSup J))) := by
    rw [← nhdsWithin_Ioo_eq_nhdsLT hb0]
    exact (hγ.continuousWithinAt ⟨hb0.le, hbτ⟩).mono
      (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hbτ))
  have hμb : Tendsto (maximalIntegralCurve v x) (𝓝[<] (sSup J)) (𝓝 (γ (sSup J))) := by
    refine hγb.congr' ?_
    rw [← nhdsWithin_Ioo_eq_nhdsLT hb0]
    filter_upwards [self_mem_nhdsWithin] with s hs using (heq hs).symm
  exact not_mapClusterPt_nhdsLT_maximalIntegralCurve hv hJ0 hb (γ (sSup J))
    hμb.mapClusterPt

end Generic

section Homothety

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]

/-- **`D_τ` is the time-`τ` slice of the maximal flow domain** of `W = -2∇f`, for `τ ≥ 0`. -/
theorem homothetyFlowDomain_eq_preimage (g : SmoothRiemannianMetric (𝓡 n) M)
    (f : C^∞⟮𝓡 n, M; ℝ⟯) {τ : ℝ} (hτ : 0 ≤ τ) :
    homothetyFlowDomain g f τ =
      (fun x : M ↦ (x, τ)) ⁻¹'
        TauCeti.maximalIntegralCurveFlowDomain (coneRadialHomothetyField g f) := by
  have hv := (contMDiff_coneRadialHomothetyField g f).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  ext a
  simp only [mem_preimage, TauCeti.mem_maximalIntegralCurveFlowDomain]
  constructor
  · rintro ⟨γ, h0, hγ⟩
    exact mem_maximalIntegralCurveInterval_of_isMIntegralCurveOn_Icc hv hτ hγ h0
  · intro ha
    have hJ0 := zero_mem_maximalIntegralCurveInterval (hv a)
    exact ⟨_, maximalIntegralCurve_zero hJ0, (isMIntegralCurveOn_maximalIntegralCurve hv).mono
      fun s hs ↦ ordConnected_maximalIntegralCurveInterval.out hJ0 ha hs⟩

/-- **On `D_τ`, `Φ_τ` is the time-`τ` maximal flow** of `W = -2∇f` (uniqueness (Hv-1)). -/
theorem homothetyFlowMap_eq_maximalIntegralCurve (g : SmoothRiemannianMetric (𝓡 n) M)
    (f : C^∞⟮𝓡 n, M; ℝ⟯) {τ : ℝ} (hτ : 0 ≤ τ) {a : M} (ha : a ∈ homothetyFlowDomain g f τ) :
    homothetyFlowMap g f τ a = maximalIntegralCurve (coneRadialHomothetyField g f) a τ := by
  have hv := (contMDiff_coneRadialHomothetyField g f).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  rw [homothetyFlowDomain_eq_preimage g f hτ] at ha
  have hJ0 := zero_mem_maximalIntegralCurveInterval (hv a)
  have hμ := (isMIntegralCurveOn_maximalIntegralCurve hv (x := a)).mono
    fun s hs ↦ ordConnected_maximalIntegralCurveInterval.out hJ0 ha hs
  have := homothetyFlowMap_eq_of_isMIntegralCurveOn homothetyFlowCurveUnique g f hτ hμ
  rwa [maximalIntegralCurve_zero hJ0] at this

end Homothety

/-- **(Cf-1) `HomothetyFlowDomainSmoothStatement`, PROVED**: `D_τ` is open and `Φ_τ` is
differentiable on it. `D_τ` is the time-`τ` slice of the open domain of the maximal flow of
`W = -2∇f`, and `Φ_τ` agrees on the open `D_τ` with the smooth time-`τ` maximal flow. -/
theorem homothetyFlowDomainSmooth : HomothetyFlowDomainSmoothStatement := by
  intro n M _ _ _ _ g f τ hτ
  have hv := (contMDiff_coneRadialHomothetyField g f).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  have hFopen := TauCeti.isOpen_maximalIntegralCurveFlowDomain hv
  have hDopen : IsOpen (homothetyFlowDomain g f τ) := by
    rw [homothetyFlowDomain_eq_preimage g f hτ]
    exact hFopen.preimage (continuous_id.prodMk continuous_const)
  refine ⟨hDopen, fun a ha ↦ ?_⟩
  have hsm := TauCeti.contMDiffOn_maximalIntegralCurve (n := 1) le_rfl hv
  have hmem : (a, τ) ∈ TauCeti.maximalIntegralCurveFlowDomain (coneRadialHomothetyField g f) := by
    rw [homothetyFlowDomain_eq_preimage g f hτ] at ha
    exact ha
  have hat := (hsm.contMDiffAt (hFopen.mem_nhds hmem)).comp a
    (contMDiffAt_id.prodMk contMDiffAt_const)
  refine (hat.mdifferentiableAt one_ne_zero).congr_of_eventuallyEq ?_
  filter_upwards [hDopen.mem_nhds ha] with x hx
  exact homothetyFlowMap_eq_maximalIntegralCurve g f hτ hx

end RicciFlow.Bamler.Structure

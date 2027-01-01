/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Analysis.Calculus.Cutoff.Compact
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Gradient
import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification
import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion
import DifferentialGeometry.Geometry.Operator.Laplacian.LocalVossWeyl

/-! A locally smooth gradient with bounded speed admits an actual compactly
supported smooth extension near any prescribed compact subset. Its divergence
there equals the Laplacian of the original function. -/

noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Operator
open DifferentialGeometry Geometry.Operator Geometry.Connection
open DifferentialGeometry.Integral.DivergenceTheorem
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [I.Boundaryless] [T2Space M] in
private theorem gradFun_eventuallyEq_of_eventuallyEq
    (g : SmoothRiemannianMetric I M) {f h : M → ℝ} {x : M}
    (heq : f =ᶠ[𝓝 x] h) :
    (fun y => gradFun g f y) =ᶠ[𝓝 x] (fun y => gradFun g h y) := by
  filter_upwards [heq.eventuallyEq_nhds] with y hy
  simp only [gradFun_def]
  rw [hy.mfderiv_eq]
  congr 1

/-- A smooth field which actually agrees with a gradient near a point has
there the actual geometric Laplacian as its divergence. -/
theorem divergenceG_eq_laplacian_of_gradient_germ
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) {x : M} (hx : x ∈ U)
    (hX : (fun y => X y) =ᶠ[𝓝 x] (fun y => gradFun g f y)) :
    divergenceG g X x = laplacian (LeviCivita g) g f x := by
  obtain ⟨F, hF, hFf⟩ := DifferentialGeometry.exists_smooth_germ hU hx hf
  have hgrad : (fun y => X y) =ᶠ[𝓝 x] (fun y => gradFun g F y) :=
    hX.trans (gradFun_eventuallyEq_of_eventuallyEq g hFf.symm)
  let Y := gradG g ⟨F, hF⟩
  have hXY : (fun y => X y) =ᶠ[𝓝 x] (fun y => Y y) := hgrad
  have hcov := (LeviCivita g).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (X.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
    (Y.contMDiff.contMDiffAt.mdifferentiableAt (by simp)) Filter.univ_mem hXY
  have hdiv : divergenceG g X x = divergenceG g Y x := by
    rw [← divergence_levi_eq g X x, ← divergence_levi_eq g Y x]
    unfold divergence
    exact congrArg (fun A : TangentSpace I x →L[ℝ] TangentSpace I x =>
      LinearMap.trace ℝ (TangentSpace I x) A.toLinearMap) hcov
  rw [hdiv]
  change ΔG g ⟨F, hF⟩ x = _
  rw [← laplacian_levi_eq g hF x]
  exact laplacian_congr_of_eventuallyEq (LeviCivita g) g hF.contMDiffAt
    (hf.contMDiffAt (hU.mem_nhds hx)) hFf

private theorem contMDiffOn_gradient_section
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {U : Set M}
    (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) :
    ContMDiffOn I I.tangent ∞ (fun x => (⟨x, gradFun g f x⟩ : TangentBundle I M)) U := by
  intro x hx
  obtain ⟨F, hF, hFf⟩ := DifferentialGeometry.exists_smooth_germ hU hx hf
  have heq : (fun y => (⟨y, gradFun g f y⟩ : TangentBundle I M)) =ᶠ[𝓝 x]
      (fun y => (⟨y, gradFun g F y⟩ : TangentBundle I M)) := by
    filter_upwards [gradFun_eventuallyEq_of_eventuallyEq g hFf.symm] with y hy
    rw [hy]
  have hs := (gradFun_contMDiff_total_section g hF).contMDiffAt.congr_of_eventuallyEq heq
  exact hs.contMDiffWithinAt

/-- A bounded gradient on an open set extends near a prescribed compact
subset to a compactly supported smooth field with the same speed bound.
The field equals the original gradient on a neighborhood of that subset,
and its divergence there is the original geometric Laplacian. -/
theorem exists_compactly_supported_gradient_field [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {K U : Set M}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) {L : ℝ} (hL : 0 ≤ L)
    (hbound : ∀ x ∈ U, Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x)) ≤ L) :
    ∃ X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯,
      HasCompactSupport X ∧ tsupport (fun x => X x) ⊆ U ∧
      ((fun x => X x) =ᶠ[𝓝ˢ K] (fun x => gradFun g f x)) ∧
      (∀ x, Real.sqrt (g.inner x (X x) (X x)) ≤ L) ∧
      (∀ x ∈ K, divergenceG g X x = laplacian (LeviCivita g) g f x) := by
  obtain ⟨χ, hχ, hc, hone, hsupp, hrange⟩ :=
    Analysis.exists_mfd_bump (I := I) hK hU hKU
  let X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨fun x => χ x • gradFun g f x,
      hχ.contMDiffOn.smul_section_of_tsupport hU hsupp (contMDiffOn_gradient_section g hU hf)⟩
  have hXsupport : tsupport (fun x => X x) ⊆ tsupport χ :=
    tsupport_smul_subset_left χ (fun x => gradFun g f x)
  have hXe : (fun x => X x) =ᶠ[𝓝ˢ K] (fun x => gradFun g f x) := by
    filter_upwards [hone] with x hx
    change χ x • gradFun g f x = _
    rw [hx]
    exact one_smul ℝ _
  refine ⟨X, ?_, hXsupport.trans hsupp, hXe, ?_, ?_⟩
  · exact HasCompactSupport.of_support_subset_isCompact hc
      ((subset_tsupport (fun x => X x)).trans hXsupport)
  · intro x
    by_cases hx : x ∈ tsupport χ
    · change Real.sqrt (g.inner x (χ x • gradFun g f x) (χ x • gradFun g f x)) ≤ L
      rw [Geometry.Riemannian.sqrt_inner_smul]
      have hb : χ x ∈ Icc (0 : ℝ) 1 := hrange ⟨x, rfl⟩
      rw [abs_of_nonneg hb.1]
      exact (mul_le_mul_of_nonneg_right hb.2 (Real.sqrt_nonneg _)).trans
        (by simpa only [one_mul] using hbound x (hsupp hx))
    · change Real.sqrt (g.inner x (χ x • gradFun g f x) (χ x • gradFun g f x)) ≤ L
      rw [image_eq_zero_of_notMem_tsupport hx, zero_smul, map_zero, Real.sqrt_zero]
      exact hL
  · intro x hx
    apply divergenceG_eq_laplacian_of_gradient_germ g X hU hf (hKU hx)
    exact (nhds_le_nhdsSet hx) hXe
end RicciFlow.Geometry.Operator

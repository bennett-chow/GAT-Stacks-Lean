/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.FiniteAdjointPairing

/-!
# Exact finite-regularity duality with a genuine scalar potential
-/

set_option autoImplicit false

noncomputable section
open Bundle Set MeasureTheory
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Analysis.Parabolic
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Geometry.Curvature

/-- The genuine potential-forward-adjoint pairing has equal endpoint integrals.
The scalar factors need only continuous endpoint values, continuous actual
interior time derivatives, and smooth interior spatial slices.
The same actual scalar potential cancels
pointwise with its adjoint term; no sign or boundedness assumption is needed. -/
theorem potential_adjoint_pairing_eq_endpoints_finite
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {a b : ℝ} (hab : a ≤ b) (hKJ : Icc a b ⊆ J)
    (Q u v du dv : ℝ → M → ℝ)
    (hu : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ univ))
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ))
    (hdu : ContinuousOn (Function.uncurry du) (Ioo a b ×ˢ univ))
    (hdv : ContinuousOn (Function.uncurry dv) (Ioo a b ×ˢ univ))
    (hu' : ∀ r ∈ Ioo a b, ∀ x, HasDerivAt (fun s => u s x) (du r x) r)
    (hv' : ∀ r ∈ Ioo a b, ∀ x, HasDerivAt (fun s => v s x) (dv r x) r)
    (hsu : ∀ r ∈ Ioo a b, ContMDiff I 𝓘(ℝ, ℝ) ∞ (u r))
    (hsv : ∀ r ∈ Ioo a b, ContMDiff I 𝓘(ℝ, ℝ) ∞ (v r))
    (hforward : ∀ r ∈ Ioo a b, ∀ x,
      du r x = laplacian (LeviCivita (g r)) (g r) (u r) x - Q r x * u r x)
    (hadjoint : ∀ r ∈ Ioo a b, ∀ x,
      dv r x = -laplacian (LeviCivita (g r)) (g r) (v r) x -
        (1 / 2) * traceTimeDerivMetric I g r x * v r x + Q r x * v r x) :
    (∫ x, u b x * v b x ∂riemannianVolumeMeasure (I := I) (M := M) (g b)) =
      ∫ x, u a x * v a x ∂riemannianVolumeMeasure (I := I) (M := M) (g a) := by
  let F : ℝ → ℝ := fun r => ∫ x, u r x * v r x
    ∂riemannianVolumeMeasure (I := I) (M := M) (g r)
  have hc : ContinuousOn F (Icc a b) := by
    apply continuousOn_integral_riemannianVolumeMeasure_of_compact_support g
      (fun α i j => (chartGramMatrix_joint_contMDiffOn g J hg α i j).continuousOn.mono
        (Set.prod_mono hKJ Subset.rfl)) (fun r x => u r x * v r x) (hu.mul hv)
      isCompact_univ
    intro r _ x hx
    exact False.elim (hx (mem_univ x))
  have hd (r : ℝ) (hr : r ∈ Ioo a b) : HasDerivAt F 0 r := by
    have hsmall : Ioo a b ×ˢ (univ : Set M) ⊆ Icc a b ×ˢ univ :=
      Set.prod_mono Ioo_subset_Icc_self Subset.rfl
    have h := heat_adjoint_pairing_hasDerivAt_finite g isOpen_Ioo
      (hg.mono (hsmall.trans (Set.prod_mono hKJ Subset.rfl))) u v du dv
      (hu.mono hsmall) (hv.mono hsmall) hdu hdv hu' hv' hr (hsu r hr) (hsv r hr)
    apply h.congr_deriv
    apply integral_eq_zero_of_ae
    filter_upwards with x
    rw [hforward r hr x, hadjoint r hr x]
    simp only [Pi.zero_apply]
    ring
  have hdiff : DifferentiableOn ℝ F (interior (Icc a b)) := by
    rw [interior_Icc]
    exact fun r hr => (hd r hr).differentiableAt.differentiableWithinAt
  have hnonneg : ∀ r ∈ interior (Icc a b), 0 ≤ deriv F r := by
    rw [interior_Icc]
    intro r hr
    rw [(hd r hr).deriv]
  have hnonpos : ∀ r ∈ interior (Icc a b), deriv F r ≤ 0 := by
    rw [interior_Icc]
    intro r hr
    rw [(hd r hr).deriv]
  exact le_antisymm ((antitoneOn_of_deriv_nonpos (convex_Icc a b) hc hdiff hnonpos)
    ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab)
    ((monotoneOn_of_deriv_nonneg (convex_Icc a b) hc hdiff hnonneg)
      ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab)

end DifferentialGeometry.Analysis.Parabolic

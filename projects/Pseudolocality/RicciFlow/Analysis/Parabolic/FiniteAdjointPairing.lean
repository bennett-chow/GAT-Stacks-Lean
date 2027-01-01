/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.FiniteVolumeVariation
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.Family
import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification
import DifferentialGeometry.Analysis.Integration.Measure.Family.CompactSupportContinuity

/-!
# Finite time regularity in the actual heat-adjoint pairing

Continuous actual time derivatives and smooth spatial slices suffice for the
genuine signed pairing identity and its closed-interval endpoint equality.
The metric, Laplacians, volume rate and all measures are the original objects.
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

/-- The genuine heat-adjoint pairing needs only continuous actual time
derivatives and smooth spatial slices at the differentiation time. Joint
spacetime smoothness of either scalar factor is not an input. -/
theorem heat_adjoint_pairing_hasDerivAt_finite
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    (u v du dv : ℝ → M → ℝ)
    (hu : ContinuousOn (Function.uncurry u) (J ×ˢ univ))
    (hv : ContinuousOn (Function.uncurry v) (J ×ˢ univ))
    (hdu : ContinuousOn (Function.uncurry du) (J ×ˢ univ))
    (hdv : ContinuousOn (Function.uncurry dv) (J ×ˢ univ))
    (hu' : ∀ r ∈ J, ∀ x, HasDerivAt (fun s => u s x) (du r x) r)
    (hv' : ∀ r ∈ J, ∀ x, HasDerivAt (fun s => v s x) (dv r x) r)
    {t : ℝ} (ht : t ∈ J)
    (hsu : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t))
    (hsv : ContMDiff I 𝓘(ℝ, ℝ) ∞ (v t)) :
    HasDerivAt (fun r => ∫ x, u r x * v r x ∂riemannianVolumeMeasure (I := I) (M := M) (g r))
      (∫ x, (du t x - laplacian (LeviCivita (g t)) (g t) (u t) x) * v t x -
        u t x * (-dv t x - laplacian (LeviCivita (g t)) (g t) (v t) x -
          (1 / 2) * traceTimeDerivMetric I g t x * v t x)
        ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) t := by
  let : IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) (g t)) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g t)
  have hraw := hasDerivAt_integral_riemannianVolume_of_continuous_derivative g hJ hg
    (fun r x => u r x * v r x) (fun r x => du r x * v r x + u r x * dv r x)
    (hu.mul hv) ((hdu.mul hv).add (hu.mul hdv))
    (fun r hr x => (hu' r hr x).mul (hv' r hr x)) ht
  let A : M → ℝ := fun x => du t x * v t x + u t x * dv t x +
    (1 / 2) * traceTimeDerivMetric I g t x * (u t x * v t x)
  let B : M → ℝ := fun x => u t x * ΔG (g t) ⟨v t, hsv⟩ x -
    v t x * ΔG (g t) ⟨u t, hsu⟩ x
  have hgram (α : M) (i j : Fin (Module.finrank ℝ E)) :
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (g p.1) α p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) α).baseSet) :=
    chartGramMatrix_joint_contMDiffOn g J hg α i j
  have htrace0 : ContinuousOn (fun p : ℝ × M => traceTimeDerivMetric I g p.1 p.2)
      (J ×ˢ univ) := continuousOn_traceTimeDerivMetric_of_chartGram_contMDiffOn hJ hgram
  have htrace : Continuous (fun x => traceTimeDerivMetric I g t x) :=
    htrace0.comp_continuous (f := fun x : M => (t, x))
      ((continuous_const (y := t)).prodMk continuous_id) (fun x => ⟨ht, mem_univ x⟩)
  have hcdu : Continuous (du t) := hdu.comp_continuous (f := fun x : M => (t, x))
    ((continuous_const (y := t)).prodMk continuous_id) (fun x => ⟨ht, mem_univ x⟩)
  have hcdv : Continuous (dv t) := hdv.comp_continuous (f := fun x : M => (t, x))
    ((continuous_const (y := t)).prodMk continuous_id) (fun x => ⟨ht, mem_univ x⟩)
  have hA : Integrable A (riemannianVolumeMeasure (I := I) (M := M) (g t)) :=
    (((hcdu.mul hsv.continuous).add (hsu.continuous.mul hcdv)).add
      ((continuous_const.mul htrace).mul
        (hsu.continuous.mul hsv.continuous))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hB : Integrable B (riemannianVolumeMeasure (I := I) (M := M) (g t)) :=
    ((hsu.continuous.mul (Δ_g_contMDiff (g t) ⟨v t, hsv⟩).continuous).sub
      (hsv.continuous.mul
        (Δ_g_contMDiff (g t) ⟨u t, hsu⟩).continuous)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hzero : (∫ x, B x ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) = 0 :=
    integral_smul_laplacian_sub_eq_zero_family g hsu hsv t
  apply hraw.congr_deriv
  calc
    _ = ∫ x, A x ∂riemannianVolumeMeasure (I := I) (M := M) (g t) := rfl
    _ = ∫ x, A x + B x ∂riemannianVolumeMeasure (I := I) (M := M) (g t) := by
      rw [integral_add hA hB, hzero, add_zero]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with x
      rw [laplacian_levi_eq (g t) hsu x, laplacian_levi_eq (g t) hsv x]
      dsimp only [A, B]
      ring

/-- The genuine forward-adjoint pairing has equal endpoint integrals.
The scalar factors need only continuous endpoint values, continuous actual
interior time derivatives, and smooth interior spatial slices. -/
theorem heat_adjoint_pairing_eq_endpoints_finite
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {a b : ℝ} (hab : a ≤ b) (hKJ : Icc a b ⊆ J)
    (u v du dv : ℝ → M → ℝ)
    (hu : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ univ))
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ))
    (hdu : ContinuousOn (Function.uncurry du) (Ioo a b ×ˢ univ))
    (hdv : ContinuousOn (Function.uncurry dv) (Ioo a b ×ˢ univ))
    (hu' : ∀ r ∈ Ioo a b, ∀ x, HasDerivAt (fun s => u s x) (du r x) r)
    (hv' : ∀ r ∈ Ioo a b, ∀ x, HasDerivAt (fun s => v s x) (dv r x) r)
    (hsu : ∀ r ∈ Ioo a b, ContMDiff I 𝓘(ℝ, ℝ) ∞ (u r))
    (hsv : ∀ r ∈ Ioo a b, ContMDiff I 𝓘(ℝ, ℝ) ∞ (v r))
    (hforward : ∀ r ∈ Ioo a b, ∀ x,
      du r x = laplacian (LeviCivita (g r)) (g r) (u r) x)
    (hadjoint : ∀ r ∈ Ioo a b, ∀ x,
      dv r x = -laplacian (LeviCivita (g r)) (g r) (v r) x -
        (1 / 2) * traceTimeDerivMetric I g r x * v r x) :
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

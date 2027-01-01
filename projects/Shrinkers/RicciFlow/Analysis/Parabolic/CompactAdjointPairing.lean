/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Integration.Measure.Family.CompactSupportVariation
import DifferentialGeometry.Geometry.Operator.CutoffSupport
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Green.Identities
import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification

/-!
# Heat-adjoint pairings with a compactly supported test

The ambient manifold and adjoint function can be noncompact and unbounded.
A fixed compact spatial set contains the support of the test throughout an
open time set. Actual evolving Riemannian volume and its trace variation,
compact-support differentiation, and Green's identity give the signed pairing.
No Ricci-flow equation, orientation, positivity or normalization is required.
-/

set_option autoImplicit false

noncomputable section
open Bundle Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] in
private theorem smooth_slice {U : Set ℝ} {t : ℝ} (ht : t ∈ U)
    {f : ℝ → M → ℝ}
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => f p.1 p.2) (U ×ˢ univ)) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (f t) := by
  exact contMDiffOn_univ.mp (hf.comp (contMDiffOn_const.prodMk contMDiffOn_id)
    (s := (univ : Set M)) (fun _ _ => ⟨ht, mem_univ _⟩))

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] in
private theorem time_diff {U : Set ℝ} (hU : IsOpen U) {t : ℝ} (ht : t ∈ U)
    {f : ℝ → M → ℝ}
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => f p.1 p.2) (U ×ˢ univ)) (x : M) :
    DifferentiableAt ℝ (fun r => f r x) t := by
  have h := (hf.contMDiffAt (x := (t, x)) ((hU.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)).comp t
    (contMDiffAt_id.prodMk (contMDiffAt_const (c := x)))
  exact (contMDiffAt_iff_contDiffAt.mp h).differentiableAt (by simp)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem time_derivative_continuous {U : Set ℝ} (hU : IsOpen U)
    {t : ℝ} (ht : t ∈ U) {f : ℝ → M → ℝ}
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => f p.1 p.2) (U ×ˢ univ)) :
    Continuous (fun x => deriv (fun r => f r x) t) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have h := timeDeriv_smoothAt
    (hf.contMDiffAt (x := (t, x)) ((hU.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩))
    (m := (∞ : WithTop ℕ∞)) (by simp)
  exact (h.comp x (contMDiffAt_const.prodMk contMDiffAt_id)).continuousAt

/-- A compactly supported test pairs with the true evolving-measure adjoint
on a possibly noncompact manifold. The adjoint factor needs no support bound. -/
theorem heat_adjoint_pairing_hasDerivAt_of_compact_support
    {U : Set ℝ} (hU : IsOpen U) {t : ℝ} (ht : t ∈ U)
    (g : ℝ → SmoothRiemannianMetric I M)
    (hg : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (g p.1) x₀ p.2 i j)
        (U ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    {u v : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (U ×ˢ univ))
    (hv : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => v p.1 p.2) (U ×ˢ univ))
    {K : Set M} (hK : IsCompact K)
    (hzero : ∀ s ∈ U, ∀ x ∉ K, u s x = 0) :
    HasDerivAt (fun r => ∫ x, u r x * v r x ∂riemannianMeasureFamily g r)
      (∫ x, (deriv (fun r => u r x) t - laplacian (LeviCivita (g t)) (g t) (u t) x) *
        v t x - u t x * (-deriv (fun r => v r x) t -
          laplacian (LeviCivita (g t)) (g t) (v t) x -
          (1 / 2) * traceTimeDerivMetric I g t x * v t x)
        ∂riemannianMeasureFamily g t) t := by
  let : IsFiniteMeasureOnCompacts (riemannianMeasureFamily g t) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts (g t)
  have hsu := smooth_slice ht hu
  have hsv := smooth_slice ht hv
  have huc : HasCompactSupport (u t) := HasCompactSupport.intro hK (hzero t ht)
  have hlc : HasCompactSupport (laplacian (LeviCivita (g t)) (g t) (u t)) := by
    apply huc.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport (u t))
    intro x hx
    by_contra hxu
    exact hx ((laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita (g t)) (g t)
      (notMem_tsupport_iff_eventuallyEq.mp hxu)).1)
  have hdc : HasCompactSupport (fun x => deriv (fun r => u r x) t) := by
    apply HasCompactSupport.intro hK
    intro x hx
    have he : (fun r => u r x) =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) :=
      Filter.mem_of_superset (hU.mem_nhds ht) (fun r hr => hzero r hr x hx)
    rw [he.deriv_eq, deriv_const]
  have hraw := hasDerivAt_integral_riemannianMeasureFamily_of_compact_support
    g hU hg (fun r x => u r x * v r x) ((hu.mul hv).of_le (by simp)) hK
      (fun r hr x hx => by rw [hzero r hr x hx, zero_mul]) ht
  let A : M → ℝ := fun x => deriv (fun r => u r x) t * v t x +
    u t x * deriv (fun r => v r x) t +
    (1 / 2) * traceTimeDerivMetric I g t x * (u t x * v t x)
  let B : M → ℝ := fun x => u t x * ΔG (g t) ⟨v t, hsv⟩ x -
    v t x * ΔG (g t) ⟨u t, hsu⟩ x
  have htrace : Continuous (fun x => traceTimeDerivMetric I g t x) := by
    have hc : ContinuousOn (fun p : ℝ × M => traceTimeDerivMetric I g p.1 p.2)
        (U ×ˢ univ) :=
      continuousOn_traceTimeDerivMetric_of_chartGram_contMDiffOn (g := g) (I := I) hU hg
    exact hc.comp_continuous (f := fun x : M => (t, x))
      (continuous_const.prodMk continuous_id) (fun x => ⟨ht, mem_univ x⟩)
  have hA : Integrable A (riemannianMeasureFamily g t) := by
    apply Continuous.integrable_of_hasCompactSupport _
      ((hdc.mul_right.add huc.mul_right).add huc.mul_right.mul_left)
    exact (((time_derivative_continuous hU ht hu).mul hsv.continuous).add
      (hsu.continuous.mul (time_derivative_continuous hU ht hv))).add
        ((continuous_const.mul htrace).mul (hsu.continuous.mul hsv.continuous))
  have hB : Integrable B (riemannianMeasureFamily g t) := by
    have hΔc : HasCompactSupport (fun x => ΔG (g t) ⟨u t, hsu⟩ x) := by
      have he : (fun x => ΔG (g t) ⟨u t, hsu⟩ x) =
          laplacian (LeviCivita (g t)) (g t) (u t) :=
        funext (fun x => (laplacian_levi_eq (g t) hsu x).symm)
      rw [he]
      exact hlc
    apply Continuous.integrable_of_hasCompactSupport _ (huc.mul_right.sub hΔc.mul_left)
    exact (hsu.continuous.mul (Δ_g_contMDiff (g t) ⟨v t, hsv⟩).continuous).sub
      (hsv.continuous.mul (Δ_g_contMDiff (g t) ⟨u t, hsu⟩).continuous)
  have hzero : (∫ x, B x ∂riemannianMeasureFamily g t) = 0 :=
    green_second_identity_of_hasCompactSupport (g t) hsu hsv (Or.inl huc)
  apply hraw.congr_deriv
  calc
    _ = ∫ x, A x ∂riemannianMeasureFamily g t := by
      apply integral_congr_ae
      filter_upwards with x
      simp only [deriv_fun_mul (time_diff hU ht hu x) (time_diff hU ht hv x), A]
    _ = ∫ x, (A x + B x) ∂riemannianMeasureFamily g t := by
      rw [integral_add hA hB, hzero, add_zero]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with x
      rw [laplacian_levi_eq (g t) hsu x, laplacian_levi_eq (g t) hsv x]
      dsimp only [A, B]
      ring
/-- Differentiate a signed pairing against an actual adjoint heat solution.
No positivity, probability normalization, or kernel existence is assumed. -/
theorem integral_mul_hasDerivAt_of_adjoint_heat_of_compact_support
    {U : Set ℝ} (hU : IsOpen U) {t : ℝ} (ht : t ∈ U)
    (g : ℝ → SmoothRiemannianMetric I M)
    (hg : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (g p.1) x₀ p.2 i j)
        (U ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    {u v : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (U ×ˢ univ))
    (hv : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => v p.1 p.2) (U ×ˢ univ))
    {K : Set M} (hK : IsCompact K)
    (hzero : ∀ s ∈ U, ∀ x ∉ K, u s x = 0)
    (hvadjoint : ∀ x : M, HasDerivAt (fun r => v r x)
      (-laplacian (LeviCivita (g t)) (g t) (v t) x -
        (1 / 2) * traceTimeDerivMetric I g t x * v t x) t) :
    HasDerivAt (fun r => ∫ x, u r x * v r x ∂riemannianMeasureFamily g r)
      (∫ x, (deriv (fun r => u r x) t -
        laplacian (LeviCivita (g t)) (g t) (u t) x) * v t x
        ∂riemannianMeasureFamily g t) t := by
  apply (heat_adjoint_pairing_hasDerivAt_of_compact_support hU ht g hg hu hv hK hzero).congr_deriv
  apply integral_congr_ae
  filter_upwards with x
  rw [(hvadjoint x).deriv]
  ring

end DifferentialGeometry.Analysis.Parabolic

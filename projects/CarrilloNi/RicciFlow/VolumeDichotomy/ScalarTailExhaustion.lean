/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.GaussianExhaustion
import RicciFlow.VolumeDichotomy.LocalizedScalarFlux

/-! # Removing the radial cutoff from a weighted product density

Source: `VolumeDichotomy02.tex`, §3, equation `eq:scalar-cut` and the
paragraph after `eq:partition`.  The exhaustion acts on the explicit product
density. It never assumes integrability of the separate calibration density.
The compact identities and their one boundary error are kept visible.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter
open scoped Topology ContDiff
namespace RicciFlow.VolumeDichotomy

/-- Density-level exhaustion engine. A compact radial identity with one boundary
error passes to the full Gaussian pairing. Only the explicit density and the
three moments of the function being paired are required to be integrable. -/
theorem transposePairing_eq_of_radial_density_exhaustion
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f S W D : X → ℝ) (T : ℝ) (hf : Measurable f)
    (hW : Integrable (fun x => W x * gaussianWeight f T x) μ)
    (hfW : Integrable (fun x => f x * W x * gaussianWeight f T x) μ)
    (hSW : Integrable (fun x => S x * W x * gaussianWeight f T x) μ)
    (hD : Integrable (fun x => D x * gaussianWeight f T x) μ)
    (boundary : ℕ → ℝ)
    (hboundary : Tendsto boundary atTop (𝓝 0))
    (hcompact : ∀ n : ℕ,
      (∫ x, W x * gaussianCutoffTranspose f S gaussianExhaustionCutoff
        (deriv gaussianExhaustionCutoff) (deriv (deriv gaussianExhaustionCutoff))
        T (n+1 : ℕ) x ∂μ) =
      (∫ x, gaussianExhaustionCutoff (f x / (n+1 : ℕ)) *
        (D x * gaussianWeight f T x) ∂μ) + boundary n) :
    transposePairing μ f S W T = ∫ x, D x * gaussianWeight f T x ∂μ := by
  obtain ⟨C, _, hC, hdC, hddC⟩ := gaussianExhaustionCutoff_bounds
  have hleft := (gaussianCutoff_deriv_pairing_tendsto μ f S W T hf hW hfW hSW
    gaussianExhaustionCutoff gaussianExhaustionCutoff.contDiff
    gaussianExhaustionCutoff_zero hC hdC hddC).2
  have hright := (integral_radial_profile_tendsto μ f
    (fun x => D x * gaussianWeight f T x) hf hD gaussianExhaustionCutoff
    (show ContDiff ℝ ∞ (gaussianExhaustionCutoff : ℝ → ℝ) from
      gaussianExhaustionCutoff.contDiff).continuous hC 0).2
  simp only [pow_zero, div_one, gaussianExhaustionCutoff_zero, one_mul] at hright
  have heq : (fun n : ℕ => ∫ x, W x * gaussianCutoffTranspose f S
      gaussianExhaustionCutoff (deriv gaussianExhaustionCutoff)
      (deriv (deriv gaussianExhaustionCutoff)) T (n+1 : ℕ) x ∂μ) =
      (fun n => (∫ x, gaussianExhaustionCutoff (f x / (n+1 : ℕ)) *
        (D x * gaussianWeight f T x) ∂μ) + boundary n) := funext hcompact
  rw [heq] at hleft
  exact tendsto_nhds_unique hleft (by simpa using hright.add hboundary)

/-- The corresponding upper bound needs only a compact upper inequality, and
therefore also accommodates a signed boundary estimate. -/
theorem transposePairing_le_of_radial_density_exhaustion
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f S W D : X → ℝ) (T : ℝ) (hf : Measurable f)
    (hW : Integrable (fun x => W x * gaussianWeight f T x) μ)
    (hfW : Integrable (fun x => f x * W x * gaussianWeight f T x) μ)
    (hSW : Integrable (fun x => S x * W x * gaussianWeight f T x) μ)
    (hD : Integrable (fun x => D x * gaussianWeight f T x) μ)
    (boundary : ℕ → ℝ) (hboundary : Tendsto boundary atTop (𝓝 0))
    (hcompact : ∀ n : ℕ,
      (∫ x, W x * gaussianCutoffTranspose f S gaussianExhaustionCutoff
        (deriv gaussianExhaustionCutoff) (deriv (deriv gaussianExhaustionCutoff))
        T (n+1 : ℕ) x ∂μ) ≤
      (∫ x, gaussianExhaustionCutoff (f x / (n+1 : ℕ)) *
        (D x * gaussianWeight f T x) ∂μ) + boundary n) :
    transposePairing μ f S W T ≤ ∫ x, D x * gaussianWeight f T x ∂μ := by
  obtain ⟨C, _, hC, hdC, hddC⟩ := gaussianExhaustionCutoff_bounds
  have hleft := (gaussianCutoff_deriv_pairing_tendsto μ f S W T hf hW hfW hSW
    gaussianExhaustionCutoff gaussianExhaustionCutoff.contDiff
    gaussianExhaustionCutoff_zero hC hdC hddC).2
  have hright := (integral_radial_profile_tendsto μ f
    (fun x => D x * gaussianWeight f T x) hf hD gaussianExhaustionCutoff
    (show ContDiff ℝ ∞ (gaussianExhaustionCutoff : ℝ → ℝ) from
      gaussianExhaustionCutoff.contDiff).continuous hC 0).2
  simp only [pow_zero, div_one, gaussianExhaustionCutoff_zero, one_mul] at hright
  apply le_of_tendsto_of_tendsto hleft (show Tendsto _ atTop
    (𝓝 (∫ x, D x * gaussianWeight f T x ∂μ)) from by
      simpa using hright.add hboundary)
  exact Filter.Eventually.of_forall fun n => by
    simpa only [Nat.cast_add, Nat.cast_one] using hcompact n

section Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Compact weighted flux integration by parts. In particular, the only
boundary term is the contraction of the cutoff gradient with the given flux. -/
theorem integral_cutoff_gaussianWeightedDivergence
    (g : SmoothRiemannianMetric I M) (f χ : C^∞⟮I, M; ℝ⟯) (T : ℝ)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hχ : HasCompactSupport (χ : M → ℝ))
    (hB : Integrable (fun x => g.inner x (gradientFun g χ x) (X x) *
      gaussianWeight (f : M → ℝ) T x)
      (riemannianVolumeMeasure (I := I) (M := M) g)) :
    Integrable (fun x => χ x * gaussianWeightedDivergence g f T X x *
      gaussianWeight (f : M → ℝ) T x)
      (riemannianVolumeMeasure (I := I) (M := M) g) ∧
    (∫ x, χ x * gaussianWeightedDivergence g f T X x *
      gaussianWeight (f : M → ℝ) T x
      ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
    -(∫ x, g.inner x (gradientFun g χ x) (X x) *
      gaussianWeight (f : M → ℝ) T x
      ∂(riemannianVolumeMeasure (I := I) (M := M) g)) := by
  let Y := smoothSmul (χ : M → ℝ) χ.contMDiff X
  obtain ⟨hi, hz⟩ := integral_gaussianWeightedDivergence_eq_zero g f T Y hχ.smul_right
  have he (x : M) : gaussianWeightedDivergence g f T Y x *
      gaussianWeight (f : M → ℝ) T x =
      χ x * gaussianWeightedDivergence g f T X x * gaussianWeight (f : M → ℝ) T x +
      g.inner x (gradientFun g χ x) (X x) * gaussianWeight (f : M → ℝ) T x := by
    have hx := divergence_g_eq_leviCivita_divergence_of_isInteriorPoint g X
      (BoundarylessManifold.isInteriorPoint (I := I) (x := x))
    have hy := divergence_g_eq_leviCivita_divergence_of_isInteriorPoint g Y
      (BoundarylessManifold.isInteriorPoint (I := I) (x := x))
    dsimp only [gaussianWeightedDivergence]
    rw [LeviCivita_eq_leviCivitaConnectionOfMetric, ← hy, ← hx]
    rw [show divergenceG g Y x = χ x * divergenceG g X x +
      tangentSectionAction X (χ : M → ℝ) x from
        divergence_g_smoothSmul g (χ : M → ℝ) χ.contMDiff X x]
    rw [tangentSectionAction_eq_inner_grad_g]
    change (χ x * divergenceG g X x + g.inner x (X x) (gradFun g χ x) -
      T⁻¹ * g.inner x (gradFun g f x) (χ x • X x)) * _ = _
    simp only [map_smul, smul_eq_mul]
    rw [g.symm x (X x) (gradFun g χ x)]
    have hg (u : M → ℝ) : gradientFun g u x = gradFun g u x := by
      unfold gradientFun gradFun
      congr 1
    rw [hg, hg]
    ring
  have hmain : Integrable (fun x => χ x * gaussianWeightedDivergence g f T X x *
      gaussianWeight (f : M → ℝ) T x)
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
    apply (hi.sub hB).congr
    filter_upwards with x
    dsimp only [Pi.sub_apply]
    rw [he]
    ring
  refine ⟨hmain, ?_⟩
  simp_rw [he] at hz
  rw [integral_add hmain hB] at hz
  exact eq_neg_of_add_eq_zero_left hz

end Manifold
end RicciFlow.VolumeDichotomy

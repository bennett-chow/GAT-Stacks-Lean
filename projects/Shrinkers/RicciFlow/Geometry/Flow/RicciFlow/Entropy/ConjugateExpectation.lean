/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Variation.Flow
import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Potential.GradientIdentities
import RicciFlow.Analysis.Parabolic.AdjointPairing

/-! # Backward expectation and weighted trace identities

Actual Ricci flow, actual conjugate PDE and canonical moving volume. The reference
real T is unrestricted; all derivative assertions are at regular interior times.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.PDE.RicciFlow
namespace DifferentialGeometry.PDE.RicciFlow.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
/-- Backward expectation differentiation for an actual conjugate density. -/
theorem reverse_conjugate_integral_hasDerivAt
    {D Dr : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (T : ℝ) (u : ℝ → M → ℝ)
    (hu : IsHeatPotOn Dr (reverseFamily (flowG S) T)
      (fun r x => -S.scalar (T - r) x) u)
    {U : Set ℝ} (hU : IsOpen U) (hUr : U ⊆ Dr.regular)
    (hUT : ∀ r ∈ U, T - r ∈ D.regular) {s : ℝ} (hs : s ∈ U)
    (w : ℝ → M → ℝ)
    (hw : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun p : ℝ × M => w p.1 p.2) (U ×ˢ univ)) :
    HasDerivAt (fun r => ∫ x, u r x * w r x
      ∂riemannianVolumeMeasure (I := I) (M := M) ((reverseFamily (flowG S) T).metric r))
      (∫ x, u s x * (deriv (fun r => w r x) s +
        laplacianAt (reverseFamily (flowG S) T) s (w s) x)
        ∂riemannianVolumeMeasure (I := I) (M := M) ((reverseFamily (flowG S) T).metric s)) s := by
  let G := reverseFamily (flowG S) T
  have hgram (x₀ : M) (i j : Fin (Module.finrank ℝ E)) :=
    revGram_smooth hS T hUT x₀ i j
  have h := heat_adjoint_pairing_hasDerivAt hU hs G.metric hgram
    (hu.jointSmooth.mono (prod_mono hUr Subset.rfl)) hw
  apply h.congr_deriv
  apply integral_congr_ae
  filter_upwards with x
  have htrace := revTrace_eq hS T s (hUT s hs) x
  change traceTimeDerivMetric I G.metric s x = 2 * S.scalar (T - s) x at htrace
  rw [(hu.equation s (hUr hs) x).deriv, htrace]
  change (laplacianAt G s (u s) x + -S.scalar (T - s) x * u s x -
    laplacianAt G s (u s) x) * w s x - u s x *
    (-deriv (fun r => w r x) s - laplacianAt G s (w s) x -
      1 / 2 * (2 * S.scalar (T - s) x) * w s x) = _
  ring

/-- The logarithmic potential has the exact density-weighted trace identity. -/
theorem integral_density_laplacian_potential
    (g : SmoothRiemannianMetric I M) (n : ℕ) {tau : ℝ} (htau : 0 < tau)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hpos : ∀ x, 0 < u x)
    (hf : ContMDiff I 𝓘(ℝ) ∞ (perelmanPotential n tau u)) :
    (∫ x, u x * laplacian (LeviCivita g) g (perelmanPotential n tau u) x
      ∂riemannianVolumeMeasure (I := I) (M := M) g) =
    ∫ x, u x * g.inner x (gradientFun g (perelmanPotential n tau u) x)
      (gradientFun g (perelmanPotential n tau u) x) ∂riemannianVolumeMeasure (I := I) (M := M) g :=
        by
  let f := perelmanPotential n tau u
  have hd : perelmanDensity n tau f = u := density_potential n u htau hpos
  have hg (x : M) : gradientFun g u x = -u x • gradientFun g f x := by
    simpa only [hd] using density_grad g n tau f x
  have hh := green_first_integral_inner_grad_eq_neg_integral_smul_laplacian
    g hu hf (HasCompactSupport.of_compactSpace _)
  have hgrad (x : M) :
      g.inner x ((gradG g ⟨u, hu⟩ : ContMDiffSection I E ∞ (TangentSpace I)) x)
        ((gradG g ⟨f, hf⟩ : ContMDiffSection I E ∞ (TangentSpace I)) x) =
      -(u x * g.inner x (gradientFun g f x) (gradientFun g f x)) := by
    change g.inner x (gradientFun g u x) (gradientFun g f x) = _
    rw [hg]
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  have he : (fun x => g.inner x ((gradG g ⟨u, hu⟩ : ContMDiffSection I E ∞ (TangentSpace I)) x)
      ((gradG g ⟨f, hf⟩ : ContMDiffSection I E ∞ (TangentSpace I)) x)) =
      (fun x => -(u x * g.inner x (gradientFun g f x) (gradientFun g f x))) := funext hgrad
  rw [he] at hh
  rw [integral_neg] at hh
  simpa only [laplacian_levi_eq g hf] using neg_injective hh.symm

end DifferentialGeometry.PDE.RicciFlow.Entropy

/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Elliptic.RegularExhaustionH1
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.NoncompactLocalSmoothPoisson

/-!
# Weak gradients and local smooth Poisson representatives for the generator

Every element of the actual exhaustion generator domain has a finite-energy
weak gradient, whose compact-test pairing equals minus the generator pairing.
If its generator has a smooth scalar representative on an open set, local
elliptic regularity gives smooth representatives of the original element
satisfying the actual geometric Laplace equation there. Smoothness of general
heat orbits is not assumed or concluded.
-/
noncomputable section
open Manifold Set Function TopologicalSpace Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open DifferentialGeometry.Topology.Morse
open _root_.MeasureTheory
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.L2
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Laplacian.WithBoundary
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Tensor0SBundle
variable {m : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ (MorseModel (m + 1)) H)
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable (g : SmoothRiemannianMetric I M)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
open DifferentialGeometry.Integral.DivergenceTheorem

theorem regularExhaustionGenerator_weakGradient
    (u : (regularExhaustionGenerator I g).domain) :
    ∃ G : ∀ x : M, TangentSpace I x,
      HasWeakRiemannianGradLp g (u : Lp ℝ 2 (riemannianVolumeMeasure I M g)) G ∧
      MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2 (riemannianVolumeMeasure I M g) ∧
      ∀ φ : compactlySupportedSmoothFunctions I M,
        (∫ x, g.inner x (G x) (gradFun g φ.val x) ∂riemannianVolumeMeasure I M g) =
          -(∫ x, regularExhaustionGenerator I g u x * φ.val x ∂riemannianVolumeMeasure I M g) := by
  obtain ⟨v, hv, _⟩ := regularExhaustionGenerator_exists_H1 I g u
  obtain ⟨G, hG, hn, _⟩ := tensorH1_exists_weak_gradient_noncompact g v
  rw [hv] at hG
  refine ⟨G, hG, hn, ?_⟩
  intro φ
  have hp := hG.pairing_eq (gradG g φ.val) (hasCompactSupport_grad_g g φ.val φ.property)
  change (∫ x, g.inner x (G x) (gradFun g φ.val x) ∂riemannianVolumeMeasure I M g) =
    -(∫ x, (u : Lp ℝ 2 (riemannianVolumeMeasure I M g)) x * ΔG g φ.val x
      ∂riemannianVolumeMeasure I M g) at hp
  rw [hp]
  exact congrArg Neg.neg (regularExhaustionGenerator_weak_laplacian I g u φ.val φ.property).symm

theorem regularExhaustionGenerator_local_smooth
    (u : (regularExhaustionGenerator I g).domain) (F : M → ℝ)
    (hF : (regularExhaustionGenerator I g u : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g] F)
    {D : Set M} (hD : IsOpen D) (hFs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ F D)
    {x : M} (hx : x ∈ D) :
    ∃ (U : Set M) (w : M → ℝ), IsOpen U ∧ x ∈ U ∧ U ⊆ D ∧
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ w U ∧
      w =ᵐ[(riemannianVolumeMeasure I M g).restrict U]
        (u : Lp ℝ 2 (riemannianVolumeMeasure I M g)) ∧
      ∀ z ∈ U, laplacian (DifferentialGeometry.Geometry.Connection.LeviCivita g) g w z = F z := by
  obtain ⟨G, hG, hGn, hw⟩ := regularExhaustionGenerator_weakGradient I g u
  have hFm : MemLp F 2 (riemannianVolumeMeasure I M g) :=
    (memLp_congr_ae hF).mp (_root_.MeasureTheory.Lp.memLp (regularExhaustionGenerator I g u))
  have hweak (φ : compactlySupportedSmoothFunctions I M)
      (_hφ : tsupport (φ.val : M → ℝ) ⊆ D) :
      (∫ x, g.inner x (G x) (gradFun g φ.val x) ∂riemannianVolumeMeasure I M g) =
        ∫ x, (-F x) * φ.val x ∂riemannianVolumeMeasure I M g := by
    rw [hw]
    have hi : (∫ x, regularExhaustionGenerator I g u x * φ.val x
        ∂riemannianVolumeMeasure I M g) =
        ∫ x, F x * φ.val x ∂riemannianVolumeMeasure I M g :=
      integral_congr_ae (hF.mono fun x hx => congrArg (fun z => z * φ.val x) hx)
    rw [hi]
    simp only [neg_mul, integral_neg]
  let : NeZero (Module.finrank ℝ (MorseModel (m + 1))) :=
    ⟨by simp [MorseModel]⟩
  obtain ⟨U, w, hU, hxU, hUD, hws, hwu, heq⟩ :=
    hG.exists_local_smooth_poisson
      (_root_.MeasureTheory.Lp.memLp (u : Lp ℝ 2 (riemannianVolumeMeasure I M g)))
      hGn hFm.neg hD hFs.neg hweak hx
  exact ⟨U, w, hU, hxU, hUD, hws, hwu, fun z hz => by simpa using heq z hz⟩
end DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet

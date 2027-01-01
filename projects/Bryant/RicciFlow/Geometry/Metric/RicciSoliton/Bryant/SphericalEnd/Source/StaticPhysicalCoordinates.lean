/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticCancelDrift
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticKernelMinimality

/-! # Ordinary heat coordinates for the same physical metric flow

Compose the actual coordinates with the negative-time drift action. The
transition probabilities are unchanged on the metric-flow slices. The moving
test calculation removes their first-order generator in the new coordinates.
-/
open Set Filter MeasureTheory Bamler MetricFlow
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection
open scoped Topology ENNReal Manifold ContDiff
namespace BryantBlueprint.SphericalEnd.HeatTranslation
noncomputable section
universe u v
variable {X : Type u} [TopologicalSpace X] {F : MetricFlow.{v} (Iio (0 : ℝ))}
  {sm : (X → ℝ) → Prop} {Δ D : (X → ℝ) → X → ℝ}

/-- The metric-flow time slices have the same carrier as before. -/
def counterCoordinates (A : HeatTranslation sm Δ D) (e : SliceCoordinates X F) :
    SliceCoordinates X F := fun t => (A.map (-(t : ℝ))).trans (e t)

private theorem kernelCounter_eq (A : HeatTranslation sm Δ D) (e : SliceCoordinates X F)
    (s t : Iio (0 : ℝ)) (hst : s ≤ t) (φ : X → ℝ) (x : X) :
    kernelEvolutionIn (A.counterCoordinates e) s φ t x =
      kernelEvolutionIn e s (φ ∘ A.map s) t (A.map (-(t : ℝ)) x) := by
  have h : (t : ℝ) ∈ Iio 0 ∧ (s : ℝ) ≤ t := ⟨t.property, hst⟩
  unfold kernelEvolutionIn
  rw [dite_eq_left h, dite_eq_left h]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  change φ ((A.map (-(s : ℝ))).symm ((e s).symm y)) = φ (A.map s ((e s).symm y))
  rw [A.inv, neg_neg]

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  (e : SliceCoordinates X F) (A : HeatTranslation (ContMDiff I 𝓘(ℝ, ℝ) ∞) Δ D)
  {d : Iio (0 : ℝ) → X → X → ℝ≥0∞}
  (he : IsGeometricPresentation e d (ContMDiff I 𝓘(ℝ, ℝ) ∞) (fun _ φ x => Δ φ x + D φ x))

include he in
/-- Exact identification of the entire kernel evolution after countertranslation. -/
theorem counterCoordinates_solves (s t : Iio (0 : ℝ)) (hst : s < t)
    (hJ : Icc (s : ℝ) t ⊆ Iio 0) {φ : X → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ)
    (hK : HasCompactSupport φ) (hn : ∀ y, 0 ≤ φ y) :
    HeatSolutionOn (ContMDiff I 𝓘(ℝ, ℝ) ∞) (fun _ => Δ) s t φ
      (kernelEvolutionIn (A.counterCoordinates e) s φ) := by
  let _ : MeasurableSpace X := borel X
  let _ : BorelSpace X := ⟨rfl⟩
  let S := Icc (s : ℝ) t
  let w := kernelEvolutionIn (A.counterCoordinates e) s φ
  let u := kernelEvolutionIn e s (φ ∘ A.map s)
  let P := fun (a r : ℝ) => kernelEvolutionIn e s (φ ∘ A.map a) r
  have hu := he.solves s t hst hJ _ (A.smooth s φ hφ) (hK.comp_homeomorph (A.map s))
    (fun y => hn _)
  have hw (τ : ℝ) (hτ : τ ∈ S) (x : X) : w τ x = u τ (A.map (-τ) x) :=
    kernelCounter_eq A e s ⟨τ, hJ hτ⟩ hτ.1 φ x
  have hP (τ : ℝ) (hτ : τ ∈ S) : w τ = P ((s : ℝ) - τ) τ := by
    funext x
    rw [hw τ hτ]
    dsimp only [u, P]
    rw [← A.kernel_comp e he (-τ) s t hst hJ (A.smooth s φ hφ)
      (hK.comp_homeomorph (A.map s)) (fun y => hn _) hτ x]
    have HE : (φ ∘ A.map s) ∘ A.map (-τ) = φ ∘ A.map ((s : ℝ) - τ) :=
      funext fun y => congrArg φ (A.add s (-τ) y)
    rw [HE]
  have hmap : Continuous (fun z : ℝ × X => (z.1, A.map (-z.1) z.2)) :=
    continuous_fst.prodMk (A.continuous.comp (continuous_fst.neg.prodMk continuous_snd))
  refine ⟨(hu.1.comp hmap.continuousOn (fun z hz => ⟨hz.1, mem_univ _⟩)).congr
    (fun z hz => hw z.1 hz.1 z.2), kernelEvolutionIn_initial _ s φ, ?_⟩
  intro τ hτ
  have hs := Ioc_subset_Icc_self hτ
  have hψ := he.solves s t hst hJ _ (A.smooth ((s : ℝ) - τ) φ hφ)
    (hK.comp_homeomorph (A.map _)) (fun y => hn _)
  change ContMDiff I 𝓘(ℝ, ℝ) ∞ (w τ) ∧ ∀ x,
    HasDerivWithinAt (fun r => w r x) (Δ (w τ) x) S τ
  rw [hP τ hs]
  refine ⟨(hψ.2.2 τ hτ).1, fun x => ?_⟩
  have H := (A.hasDerivAt_countertranslated_kernel e he s hφ hK hn ⟨hτ.1, hJ hs⟩ x).hasDerivWithinAt
    (s := S)
  exact H.congr (fun z hz => congrFun (hP z hz) x) (congrFun (hP τ hs) x)

end
end BryantBlueprint.SphericalEnd.HeatTranslation

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityHormanderEuclidean
import RicciFlow.VolumeDichotomy.WeylFourierAdjoint

/-! # Integrability and complex testing for arbitrary locally integrable heat solutions -/

noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates
open scoped ContDiff Topology
namespace RicciFlow.VolumeDichotomy.ParabolicFourier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
local notation "X" => ℝ × E
local notation "Idx" => Fin (Module.finrank ℝ E)
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
local notation "μ" => Measure.prod (volume : Measure ℝ) (modelHaar (E := E))

theorem dir_tsupport {V Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (v : Z) (f : Z → V) :
    tsupport (dir v f) ⊆ tsupport f :=
  tsupport_fderiv_apply_subset ℝ v

theorem adjoint_tsupport (A : X → Matrix Idx Idx ℝ) (β : X → Idx → ℝ) (φ : X → ℂ) :
    tsupport (adjoint A β φ) ⊆ tsupport φ := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro p hp
  by_contra hh
  have h1 (v : X) (b : X → ℝ) : dir v (fun z => (b z : ℂ)*φ z) p = 0 :=
    image_eq_zero_of_notMem_tsupport
      (fun h => hh (tsupport_mul_subset_right (dir_tsupport _ _ h)))
  have h2 (v w : X) (b : X → ℝ) : dir v (dir w (fun z => (b z : ℂ)*φ z)) p = 0 :=
    image_eq_zero_of_notMem_tsupport
      (fun h => hh (tsupport_mul_subset_right (dir_tsupport _ _ (dir_tsupport _ _ h))))
  have ht : dir (1,0) φ p = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hh (dir_tsupport _ _ h))
  exact hp (by simp [adjoint, h1, h2, ht])

theorem adjoint_smoothOn {Ω : Set X} (hΩ : IsOpen Ω)
    {A : X → Matrix Idx Idx ℝ} {β : X → Idx → ℝ} {φ : X → ℂ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun p => A p i j) Ω)
    (hβ : ∀ i, ContDiffOn ℝ ∞ (fun p => β p i) Ω) (hφ : ContDiffOn ℝ ∞ φ Ω) :
    ContDiffOn ℝ ∞ (adjoint A β φ) Ω := by
  apply ContDiffOn.sub _ (dir_smoothOn hΩ hφ _)
  apply ContDiffOn.sub
  · exact (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      dir_smoothOn hΩ (dir_smoothOn hΩ
        ((Complex.ofRealCLM.contDiff.comp_contDiffOn (hA i j)).mul hφ) _) _).neg
  · exact ContDiffOn.sum fun k _ => dir_smoothOn hΩ
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn (hβ k)).mul hφ) _

theorem integrable_test {Ω K : Set X} (hK : IsCompact K) (hsub : K ⊆ Ω)
    {u : X → ℝ} (hu : LocallyIntegrableOn u Ω μ) {a : X → ℂ}
    (ha : ContinuousOn a K) (hs : tsupport a ⊆ K) :
    Integrable (fun p => (u p : ℂ) * a p) μ := by
  have hs' : support (fun p => (u p : ℂ) * a p) ⊆ K :=
    (support_mul_subset_right ..).trans ((subset_tsupport a).trans hs)
  apply (integrableOn_iff_integrable_of_support_subset hs').mp
  simpa only [Complex.real_smul] using
    (hu.integrableOn_compact_subset hsub hK).smul_continuousOn ha hK

/-- The real distributional equation annihilates every compactly supported complex test. -/
theorem integral_adjoint_eq_zero {Ω : Set X} (hΩ : IsOpen Ω)
    {A : X → Matrix Idx Idx ℝ} {β : X → Idx → ℝ} {u : X → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun p => A p i j) Ω)
    (hβ : ∀ i, ContDiffOn ℝ ∞ (fun p => β p i) Ω)
    (hu : RegularityHormanderEuclideanEquation A β u Ω) {φ : X → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω) :
    (∫ z in Ω, (u z : ℂ) * adjoint A β φ z ∂μ) = 0 := by
  have hi := (integrable_test hc hs hu.1
    ((adjoint_smoothOn hΩ hA hβ hφ.contDiffOn).continuousOn.mono hs)
    (adjoint_tsupport A β φ)).integrableOn (s := Ω)
  have hproj (L : ℂ →L[ℝ] ℝ) :
      L (∫ z in Ω, (u z : ℂ) * adjoint A β φ z ∂μ) = 0 := by
    rw [← L.integral_comp_comm hi]
    have hs' : tsupport (fun z => L (φ z)) ⊆ tsupport φ :=
      tsupport_comp_subset (map_zero L) φ
    refine (setIntegral_congr_fun hΩ.measurableSet fun z hz => ?_).trans
      (hu.2 _ (L.contDiff.comp hφ) (hc.of_isClosed_subset (isClosed_tsupport _) hs') (hs'.trans hs))
    change L ((u z : ℂ) * adjoint A β φ z) =
      u z * positiveSourceIshiiEuclideanAdjoint A β (fun p => L (φ p)) z
    rw [← adjoint_linear L hΩ hz hA hβ hφ]
    simpa only [Complex.real_smul, smul_eq_mul] using L.map_smul (u z) (adjoint A β φ z)
  exact Complex.ext (hproj Complex.reCLM) (hproj Complex.imCLM)

end RicciFlow.VolumeDichotomy.ParabolicFourier

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedPotentialTransition
import RicciFlow.VolumeDichotomy.GaussianExhaustion

/-! # The true signed correction on the fixed potential collar -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual normalized shrinker potential makes the fixed collar compact. -/
theorem signedPotentialTransition_isCompact [ConnectedSpace M]
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    (F : ℝ) : IsCompact {x | F ≤ f x ∧ f x ≤ F + 1} := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; decide⟩
  have hp := normalizedGradientRicciSoliton_potential_tendsto_cocompact_atTop hn
  obtain ⟨K,hK,hout⟩ := mem_cocompact.mp (hp.eventually_gt_atTop (F + 1))
  apply hK.of_isClosed_subset
    ((isClosed_le continuous_const f.contMDiff.continuous).inter
      (isClosed_le f.contMDiff.continuous continuous_const))
  intro x hx
  by_contra hh
  have := hout hh
  change F + 1 < f x at this
  exact (not_lt_of_ge hx.2) this

/-- The compact part of the actual correction on the inner cutoff collar.
The correction already contains χ=smoothTransition(f−F); this extra factor
1−χ confines it to F≤f≤F + 1. -/
def signedPotentialTransitionPiece (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (h J : ℝ → ℝ)
    (P A α ρ δ F ε : ℝ) (x : M) : ℝ :=
  (1 - Real.smoothTransition (f x - F)) * signedGlobalCorrection g f h J P A α ρ δ F ε x

omit [SigmaCompactSpace M] in
theorem signedPotentialTransitionPiece_support
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (h J : ℝ → ℝ) (P A α ρ δ F ε : ℝ) :
    Function.support (signedPotentialTransitionPiece g f h J P A α ρ δ F ε) ⊆
      {x | F ≤ f x ∧ f x ≤ F + 1} := by
  intro x hx
  constructor
  · by_contra hh
    have hz := signedGlobalCorrection_eq_zero g f h J P A α ρ δ F ε x
      (Or.inr (le_of_lt (lt_of_not_ge hh)))
    exact hx (by simp only [signedPotentialTransitionPiece,hz,mul_zero])
  · by_contra hh
    have hone := Real.smoothTransition.one_of_one_le
      (show 1 ≤ f x - F by linarith [lt_of_not_ge hh])
    exact hx (by simp only [signedPotentialTransitionPiece,hone,sub_self,zero_mul])

/-- The inner annulus contributes O(1), uniformly in T≥4 and in every
positive regularization in the prescribed interval. The hypotheses are only
smoothness and the value bound of the actual global correction, both supplied
by its existing geometric producers; no derivative bound is assumed. -/
theorem signedPotentialTransitionPiece_uniform_bound
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    (h J : ℝ → ℝ) (P A α ρ δ F : ℝ)
    (hK : IsCompact {x | F ≤ f x ∧ f x ≤ F + 1})
    (hsmooth : ∀ ε ∈ Ioc 0 δ,
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (signedGlobalCorrection g f h J P A α ρ δ F ε))
    {B : ℝ} (hB : 0 ≤ B)
    (hsize : ∀ ε ∈ Ioc 0 δ, ∀ x, F ≤ f x → f x ≤ F + 1 →
      |signedGlobalCorrection g f h J P A α ρ δ F ε x| ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Ioc 0 δ, ∀ T : ℝ, 4 ≤ T →
      ∃ u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯,
        (u : M → ℝ) = signedPotentialTransitionPiece g f h J P A α ρ δ F ε ∧
        HasCompactSupport (u : M → ℝ) ∧
        |∫ x, calibrationOperator g f u x * gaussianWeight (f : M → ℝ) T x
          ∂(riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g)| ≤ C := by
  obtain ⟨D,hD,hbound⟩ := compact_calibration_gaussian_uniform_bound g f hn hdim hK
  refine ⟨D * B,mul_nonneg hD hB,?_⟩
  intro ε hε T hT
  let χ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ :=
    ⟨fun x => Real.smoothTransition (f x - F),
      Real.smoothTransition.contDiff.contMDiff.comp (f.contMDiff.sub contMDiff_const)⟩
  let V : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ :=
    ⟨signedGlobalCorrection g f h J P A α ρ δ F ε,hsmooth ε hε⟩
  let u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ := (1 - χ) * V
  have he : (u : M → ℝ) = signedPotentialTransitionPiece g f h J P A α ρ δ F ε := rfl
  have hs : Function.support (u : M → ℝ) ⊆ {x | F ≤ f x ∧ f x ≤ F + 1} := by
    rw [he]
    exact signedPotentialTransitionPiece_support g f h J P A α ρ δ F ε
  refine ⟨u,he,HasCompactSupport.of_support_subset_isCompact hK hs,?_⟩
  apply hbound u B T hB hT hs
  intro x hx
  change |(1 - Real.smoothTransition (f x - F)) * V x| ≤ B
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _))]
  have hχ : 0 ≤ Real.smoothTransition (f x - F) := Real.smoothTransition.nonneg _
  exact (mul_le_mul_of_nonneg_right (by linarith :
    1 - Real.smoothTransition (f x - F) ≤ 1) (abs_nonneg _)).trans
      (by rw [one_mul]
          change |signedGlobalCorrection g f h J P A α ρ δ F ε x| ≤ B
          exact hsize ε hε x hx.1 hx.2)

end RicciFlow.VolumeDichotomy

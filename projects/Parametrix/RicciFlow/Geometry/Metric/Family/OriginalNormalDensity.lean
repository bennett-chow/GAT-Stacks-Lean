/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.ModelChangeNormal
import RicciFlow.Analysis.Integration.Measure.NormalBallIntegration
import RicciFlow.Geometry.Manifold.CompactChartDerivatives

/-! # One genuine normal-density atlas in the original normed manifold model -/

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open RicciFlow.Geometry.Metric RicciFlow.Geometry.Exponential
namespace RicciFlow.Geometry.Metric.Family
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace F := borel F
private local instance : BorelSpace F := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (e : E ≃L[ℝ] F) : (I.transContinuousLinearEquiv e).Boundaryless :=
  boundaryless_modelChange e

/-- All geometric fields concern the original exponential and its actual
Gram determinant. The radius and frame are retained through every consumer. -/
structure OriginalNormalDensityFrame
    (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (g : ℝ → SmoothRiemannianMetric I M)
    (f : Fin (Module.finrank ℝ F) → ∀ p : ℝ × M, TangentSpace I p.2)
    (U : Set (ℝ × M)) (r : ℝ) : Prop where
  frame_smooth : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod I) I.tangent ∞
    (fun p => (⟨p.2, f i p⟩ : TangentBundle I M)) U
  orthonormal : ∀ p ∈ U, ∀ i j,
    (g p.1).inner p.2 (f i p) (f j p) = if i = j then 1 else 0
  map_smooth : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, F)) I ∞
    (fun q : (ℝ × M) × F => originalNormalMap b f g q.1 q.2) (U ×ˢ Metric.ball 0 r)
  density_smooth : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, F)) 𝓘(ℝ, ℝ) ∞
    (fun q : (ℝ × M) × F => originalNormalDensity b f g q.1 q.2) (U ×ˢ Metric.ball 0 r)
  density_pos : ∀ p ∈ U, ∀ v ∈ Metric.ball 0 r, 0 < originalNormalDensity b f g p v
  density_zero : ∀ p ∈ U, originalNormalDensity b f g p 0 = 1
  normal_inverse : ∀ p ∈ U, ∃ Ψ : PartialDiffeomorph 𝓘(ℝ, F) I F M ∞,
    Ψ.source = Metric.ball 0 r ∧ Ψ.target = riemannianBallOf (g p.1) p.2 r ∧
    Ψ.toFun = originalNormalMap b f g p
  image_ball : ∀ p ∈ U, originalNormalMap b f g p '' Metric.ball 0 r =
    riemannianBallOf (g p.1) p.2 r
  map_volume : ∀ p ∈ U, ∀ S : Set F, MeasurableSet S → S ⊆ Metric.ball 0 r →
    Measure.map (originalNormalMap b f g p)
      ((volume.restrict S).withDensity
        (fun v => ENNReal.ofReal (originalNormalDensity b f g p v))) =
    (riemannianVolumeMeasure (I := I) (M := M) (g p.1)).restrict
      (originalNormalMap b f g p '' S)

variable [CompactSpace M]

/-- A smooth actual compact metric family supplies one positive normal radius
and local original orthonormal frames with their actual exponential density.
No inner product is required on the original model and no global frame is chosen. -/
theorem exists_original_normal_density_atlas (e : E ≃L[ℝ] F)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {C : Set (ℝ × M)} (hC : IsCompact C) (hCJ : C ⊆ J ×ˢ univ) :
    ∃ V : Set (ℝ × M), IsOpen V ∧ C ⊆ V ∧ V ⊆ J ×ˢ univ ∧
      ∃ r : ℝ, 0 < r ∧ ∀ p₀ ∈ V,
      ∃ U : Set (ℝ × M), IsOpen U ∧ p₀ ∈ U ∧ U ⊆ V ∧
      ∃ f : Fin (Module.finrank ℝ F) → ∀ p : ℝ × M, TangentSpace I p.2,
        OriginalNormalDensityFrame b g f U r := by
  let : NeZero (Module.finrank ℝ F) := ⟨by
    rw [← e.toLinearEquiv.finrank_eq]
    exact NeZero.ne _⟩
  let G := fun t => modelChangeMetric e (g t)
  obtain ⟨V, hV, hCV, hVJ, r, hr, hlocal⟩ :=
    exists_uniform_normal_density_atlas b G hJ
      (fun t _ => RiemannianMetricComplete.of_compact (G t))
      (modelChangeMetric_contMDiffOn e g J hg) hC hCJ
  refine ⟨V, hV, hCV, hVJ, r, hr, ?_⟩
  intro p₀ hp₀
  obtain ⟨U, hU, hpU, hUV, f, hf, horth, hY, hD, hpos, hzero, hinv, himage, hmap⟩ :=
    hlocal p₀ hp₀
  have heq := originalNormalDensity_eqOn_modelChange e b f g hU hY
  have hball (p : ℝ × M) : riemannianBallOf (G p.1) p.2 r =
      riemannianBallOf (g p.1) p.2 r := by
    ext y
    simp only [riemannianBallOf, G, modelChangeMetric_edist]
  refine ⟨U, hU, hpU, hUV, originalNormalFrame e f, ?_⟩
  refine ⟨originalNormalFrame_contMDiffOn e f hf, ?_,
    originalNormalMap_contMDiffOn e b f g hY,
    originalNormalDensity_contMDiffOn e b f g hU hY hD, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp i j
    rw [originalNormalFrame_inner]
    exact horth p hp i j
  · intro p hp v hv
    have he : originalNormalDensity b (originalNormalFrame e f) g p v =
        normalCoordinateDensity b f G p v := heq (x := (p, v)) ⟨hp, hv⟩
    rw [he]
    exact hpos p hp v hv
  · intro p hp
    exact (heq (x := (p, 0)) ⟨hp, Metric.mem_ball_self hr⟩).trans (hzero p hp)
  · intro p hp
    obtain ⟨Ψ, hS, hT, hΨ⟩ := hinv p hp
    let Φ := (e.toTransContinuousLinearEquiv (n := ∞) I M).symm
    let Θ := Ψ.trans Φ.toPartialDiffeomorph
    refine ⟨Θ, ?_, ?_, ?_⟩
    · change Ψ.source ∩ Ψ ⁻¹' univ = _
      simpa only [preimage_univ, inter_univ] using hS
    · change univ ∩ Ψ.target = _
      simpa only [univ_inter] using hT.trans (hball p)
    · change (Φ : M → M) ∘ (Ψ : F → M) = _
      change Ψ.toFun = _
      rw [hΨ, originalNormalMap_modelChange]
  · intro p hp
    rw [originalNormalMap_modelChange]
    exact (himage p hp).trans (hball p)
  · intro p hp S hS hSr
    rw [originalNormalMap_modelChange]
    have hμ : (volume.restrict S).withDensity
        (fun v => ENNReal.ofReal (originalNormalDensity b (originalNormalFrame e f) g p v)) =
        (volume.restrict S).withDensity
          (fun v => ENNReal.ofReal (normalCoordinateDensity b f G p v)) := by
      apply withDensity_congr_ae
      filter_upwards [ae_restrict_mem hS] with v hv
      exact congrArg ENNReal.ofReal (heq (x := (p, v)) ⟨hp, hSr hv⟩)
    rw [hμ, ← modelChangeMetric_volume e (g p.1)]
    exact hmap p hp S hS hSr

/-- The Euclidean source and its linear realization can be constructed from
the dimension alone. The conclusion retains only actual original normal maps. -/
theorem exists_euclidean_normal_density_atlas
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {C : Set (ℝ × M)} (hC : IsCompact C) (hCJ : C ⊆ J ×ˢ univ) :
    let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
    let b := stdOrthonormalBasis ℝ F
    ∃ V : Set (ℝ × M), IsOpen V ∧ C ⊆ V ∧ V ⊆ J ×ˢ univ ∧
      ∃ r : ℝ, 0 < r ∧ ∀ p₀ ∈ V,
      ∃ U : Set (ℝ × M), IsOpen U ∧ p₀ ∈ U ∧ U ⊆ V ∧
      ∃ f : Fin (Module.finrank ℝ F) → ∀ p : ℝ × M, TangentSpace I p.2,
        OriginalNormalDensityFrame b g f U r := by
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let e : E ≃L[ℝ] F := ContinuousLinearEquiv.ofFinrankEq (by simp [F])
  exact exists_original_normal_density_atlas e (stdOrthonormalBasis ℝ F) g hJ hg hC hCJ

end RicciFlow.Geometry.Metric.Family

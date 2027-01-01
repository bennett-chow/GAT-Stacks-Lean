/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.LocalHarmonicExteriorJordanNormalized

/-! Vanishing normalized higher-wedge variation on varying manifolds. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- On varying original open harmonic domains, actual whole-domain Jordan
measures have vanishing normalized total variation when the supplied cutoff
bounds are uniform and the Gram, Hessian and Ricci errors tend to zero. -/
theorem exists_jordan_measures_harmonic_exterior_normalized_variation_tendsto_zero
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i)) (k : ℕ) (u : ∀ i, Fin k → M i → ℝ)
    (U : ∀ i, TopologicalSpace.Opens (M i)) (K A : ∀ i, Set (M i))
    (hAopen : ∀ i, IsOpen (A i))
    (hu : ∀ i a, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u i a) (U i))
    (hharm : ∀ i a, ∀ x ∈ U i, laplacian (LeviCivita (g i)) (g i) (u i a) x = 0)
    {L D V : ℝ} (hL0 : 0 ≤ L) (hD : 0 ≤ D)
    (κ ε τ : ℕ → ℝ) (hκ : ∀ i, 0 ≤ κ i) (hε : ∀ i, 0 ≤ ε i) (hτ : ∀ i, 0 ≤ τ i)
    (hκlim : Tendsto κ atTop (𝓝 0)) (hεlim : Tendsto ε atTop (𝓝 0))
    (hτlim : Tendsto τ atTop (𝓝 0))
    (hL : ∀ i, ∀ x ∈ U i, ∀ a,
      Real.sqrt ((g i).inner x (gradFun (g i) (u i a) x) (gradFun (g i) (u i a) x)) ≤ L)
    (hRic : ∀ i, Geometry.Riemannian.VolumeComparison.ricciBoundedBelowOn (g i) (U i) (-κ i))
    (η : ∀ i, C^∞⟮I, M i; ℝ⟯) (hK : ∀ i, IsCompact (K i)) (hKU : ∀ i, K i ⊆ U i)
    (hηK : ∀ i, tsupport (η i : M i → ℝ) ⊆ K i)
    (hη0 : ∀ i x, 0 ≤ η i x) (hη1 : ∀ i x, η i x ≤ 1)
    (hηone : ∀ i, EqOn (η i : M i → ℝ) (fun _ => 1) (A i))
    (hΔ : ∀ i, ∀ x ∈ K i, |ΔG (g i) (η i) x| ≤ D) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    letI : ∀ i, SigmaCompactSpace (U i) := fun i => isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I (U i).isOpen)
    letI : ∀ i, MeasurableSpace (U i) := fun i => borel (U i)
    let μ := fun i => riemannianVolumeMeasure I (M i) (g i)
    (∀ i, 0 < (μ i).real (A i)) →
    (∀ i, (μ i).real (K i) ≤ V * (μ i).real (A i)) →
    (∀ i, (∫ x in K i, |Matrix.det (Matrix.of fun a b : Fin k =>
      (g i).inner x (gradFun (g i) (u i a) x) (gradFun (g i) (u i b) x)) - 1| ∂μ i) ≤
      ε i * (μ i).real (K i)) →
    (∀ i, (∫ x in K i, ∑ a, normSq0S (g i) x 2 (hessTensorAt (g i) (u i a) x) ∂μ i) ≤
      τ i * (μ i).real (K i)) →
    let q := fun i (x : M i) =>
      letI : RiemannianBundle (TangentSpace I : M i → Type _) := ⟨(g i).toRiemannianMetric⟩
      letI : NormedSpace ℝ (TangentSpace I x) := inferInstance
      letI : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
      ‖exteriorPower.ιMulti ℝ k (show Fin k → TangentSpace I x →L[ℝ] ℝ from
        fun a => mfderiv I 𝓘(ℝ, ℝ) (u i a) x)‖;
    ∃ P N : ∀ i, Measure (U i),
      (∀ i, (P i).Regular ∧ (N i).Regular ∧
        IsFiniteMeasureOnCompacts (P i) ∧ IsFiniteMeasureOnCompacts (N i) ∧ P i ⟂ₘ N i ∧
        N i ≪ riemannianVolumeMeasure I (U i) ((g i).restrictOpen (U i)) ∧
        (N i).singularPart (riemannianVolumeMeasure I (U i) ((g i).restrictOpen (U i))) = 0 ∧
        (P i).singularPart (riemannianVolumeMeasure I (U i) ((g i).restrictOpen (U i)))
          (frontier {x : U i | q i (x : M i) = 0})ᶜ = 0 ∧
        ∀ φ : C^∞⟮I, U i; ℝ⟯, HasCompactSupport (φ : U i → ℝ) →
          (∫ x : U i, q i (x : M i) * ΔG ((g i).restrictOpen (U i)) φ x
            ∂riemannianVolumeMeasure I (U i) ((g i).restrictOpen (U i))) =
              (∫ x, φ x ∂P i) - ∫ x, φ x ∂N i) ∧
      Tendsto (fun i => ((P i + N i) ((Subtype.val : U i → M i) ⁻¹' A i)).toReal /
        (μ i).real (A i)) atTop (𝓝 0) := by
  classical
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  let : ∀ i, SigmaCompactSpace (U i) := fun i => isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I (U i).isOpen)
  let : ∀ i, MeasurableSpace (U i) := fun i => borel (U i)
  let : ∀ i, BorelSpace (U i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hApos hvol hgram hhess
  have hh (i : ℕ) := exists_locallyFinite_jordan_harmonic_exterior_on_open_normalized_variation_le
    (g i) (U i) (u i) (hu i) (hharm i) hL0 (hκ i) (hL i) (hRic i) (η i)
    (hK i) (hKU i) (hηK i) (hη0 i) (hη1 i) (hΔ i) (hgram i) (hhess i)
    (hAopen i) (hηone i) (hApos i) (hvol i) hD (hε i) (hτ i)
  choose P N hPr hNr hPf hNf hPN hN hNs hPs hmass ht using hh
  refine ⟨P, N, fun i => ⟨hPr i, hNr i, hPf i, hNf i, hPN i, ?_, hNs i, hPs i, ht i⟩, ?_⟩
  · exact (Measure.absolutelyContinuous_of_le (hN i)).trans
      (withDensity_absolutelyContinuous _ _)
  · apply squeeze_zero (fun i => div_nonneg ENNReal.toReal_nonneg measureReal_nonneg) hmass
    simpa only [mul_zero, zero_mul, add_zero, zero_add] using
      (tendsto_const_nhds (x := V)).mul
        (((hεlim.const_mul D).add
          ((hκlim.const_mul (2 * (k : ℝ))).mul (hεlim.const_add 1))).add
          (hτlim.const_mul (2 * L ^ (k - 2) * (k : ℝ))))
end DifferentialGeometry

/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison in a fixed semipositive background.
-/
import CompactTestTrace
import ResolutionVolumeChange
import SmoothMeansRestriction

/-! # The prescribed restart on a full-volume common open

The time equation lives on Ω. The normalized trace can be given on a
different resolution. The spatial mean assumption concerns only smooth
tests for the single form A + B on the compact common resolution.
-/

noncomputable section
open Bundle Manifold ComplexManifold ComplexManifold.PotentialCurrent Set MeasureTheory Filter
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (Ω : TopologicalSpace.Opens M) : MeasurableSpace Ω := borel Ω
private local instance (Ω : TopologicalSpace.Opens M) : BorelSpace Ω := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)

open FCapacityCanonicalApproximation
open DifferentialGeometry.DifferentialForm (pullback)
/-- Shorten the lifetime at a proper time without changing the equation. -/
theorem positive_shorten {S : Type*} [TopologicalSpace S] [ChartedSpace E S]
    [IsManifold 𝓘(ℂ, E) ∞ S] [T2Space S] [SigmaCompactSpace S]
    {T L : ℝ} (ht : T ≤ L) {A χ : Form E S 2} :
    letI : MeasurableSpace S := borel S
    ∀ {μ : Measure S} {φ : ℝ → C^∞⟮II, S; ℝ⟯} {g : ℝ → SmoothRiemannianMetric II S},
    PositiveSolution L A χ μ φ g → PositiveSolution T A χ μ φ g := by
  intro _ _ _ sol
  have sub : Ioo 0 T ⊆ Ioo 0 L := Ioo_subset_Ioo_right ht
  exact ⟨sol.1.mono (fun _ h => ⟨sub h.1, h.2⟩),
    fun a c ha hac hc => sol.2.1 a c ha hac (hc.trans_le ht),
    fun t h => sol.2.2.1 t (sub h), fun t h => sol.2.2.2 t (sub h)⟩

variable {N : Type} [TopologicalSpace N] [ChartedSpace E N]
    [IsManifold 𝓘(ℂ, E) ∞ N] [T2Space N] [SigmaCompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

set_option maxHeartbeats 1800000 in
-- The three volumes belong to different manifolds and share the same complex model.
/-- The same normalized scalar solution on Ω has a uniform trace on Ω.
Only the initial value needs a continuous extension in this proof. -/
theorem regular_trace_application (h : SmoothRiemannianMetric II M)
    (hh : CanonicalKahlerPotential.IsKahler h)
    (Ω : TopologicalSpace.Opens M) [SigmaCompactSpace Ω]
    (A B : Form E M 2) (ha : IsClosedReal11 A) (hb : IsClosedReal11 B)
    (hA : ∀ x, SemiposAt A x) (hB : ∀ x, SemiposAt B x)
    {T L : ℝ} (hT : 0 < T) (ht : T < L) (χ : Form E Ω 2) (b₁ : C^∞⟮II, M; ℝ⟯)
    (ℓ : C^∞⟮II, Ω; ℝ⟯) (hk : ∀ z : ℝ, IsCompact {x | z ≤ ℓ x}) (hn : ∀ x, ℓ x ≤ 0)
    {μ : Measure Ω} {φ : ℝ → C^∞⟮II, Ω; ℝ⟯} {g : ℝ → SmoothRiemannianMetric II Ω}
    {U : M → ℝ} (hU : Continuous U)
    (h₀ : SmoothRiemannianMetric II N) (D : TopologicalSpace.Opens N)
    (e : Ω ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ D) {G : ℝ → N → ℝ} {U₀ : N → ℝ}
    (he : ∀ t ∈ Ioo 0 T, ∀ x, φ t x = G t (e x))
    (hu : ∀ x : Ω, U x = U₀ (e x))
    (trace : Tendsto (fun t => eLpNorm (G t - U₀) 1 (riemannianVolumeMeasure II N h₀))
      (𝓝[>] 0) (𝓝 0))
    (hnull : riemannianVolumeMeasure II M h (Ω : Set M)ᶜ = 0)
    (means : GlobalSmoothMeans (riemannianVolumeMeasure II M h) (A + B)) :
    let i := (Subtype.val : Ω → M)
    let R := fun w : Form E M 2 => pullback i contMDiff_subtype_val w
    R B = R A - (2 * T) • ((-(1 / 2 : ℝ)) • χ) +
      manifoldDdc J (b₁ ∘ i) (b₁.contMDiff.comp contMDiff_subtype_val) →
    (∀ x, SemiposAt (manifoldDdc J ℓ ℓ.contMDiff + (1 : ℝ) • R B) x) →
    PositiveSolution L (R A) χ μ φ g →
    ∃ ε : ℝ → ℝ, Tendsto ε (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x : Ω, |φ t x - U x| ≤ ε t := by
  intro i R hend hpole sol
  let ν := riemannianVolumeMeasure II Ω (h.restrictOpen Ω)
  let νM := riemannianVolumeMeasure II M h
  let : IsFiniteMeasure νM := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace h
  let : νM.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure h
  let : IsFiniteMeasure ν := (open_volume_measure h Ω).1
  have full : ∀ᵐ x ∂νM, x ∈ Ω := ae_iff.mpr hnull
  have hd : Dense (Ω : Set M) := Measure.dense_of_ae full
  have hmap : ν.map i = νM := by
    unfold ν i
    rw [map_riemannianVolumeMeasure_restrictOpen h Ω]
    exact Measure.restrict_eq_self_of_ae_mem full
  have tr : TendstoInMeasure ν (fun t x => φ t x) (𝓝[>] 0) (U ∘ i) :=
    prescribed_resolution_trace (h.restrictOpen Ω) h₀ D e hT
      (fun t _ => (φ t).contMDiff.continuous) he hu trace
  exact compact_test_trace h hh Ω hd A B ha hb hA hB hT χ b₁ ℓ hk hn hU hend hpole
    (positive_shorten ht.le sol) tr (smooth_means_restriction Ω hnull hmap means)

end MMPCheck
end

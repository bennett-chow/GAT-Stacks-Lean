/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted use of smooth spatial averages for the given solution.
-/
import RegularApproximation
import RegularAverageLimit
import RegularUniform

/-! # It suffices to average smooth functions on the compact resolution

The centers are regular. The neighborhoods which give a uniform
bound on the averaging densities cover the compact resolution,
including its deleted points.
-/

noncomputable section
open Bundle Filter Manifold ComplexManifold ComplexManifold.PotentialCurrent Set MeasureTheory
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.DifferentialForm (pullback)
open FCapacityCanonicalApproximation
open scoped Manifold ContDiff Topology

namespace MMPCheck
attribute [local instance] ComplexManifold.realIsManifold
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
local notation "II" => 𝓘(ℝ, E)
private local instance (Ω : TopologicalSpace.Opens M) : MeasurableSpace Ω := borel Ω
private local instance (Ω : TopologicalSpace.Opens M) : BorelSpace Ω := ⟨rfl⟩

/-- One probability measure per regular center tests every smooth
potential with the prescribed lower bound for its complex Hessian. -/
def SmoothMeans (Ω : TopologicalSpace.Opens M) (ν : Measure Ω) (H : Form E M 2) : Prop :=
  ∀ y : M, ∃ q : M → ℝ, ContinuousAt q y ∧
    ∀ O ∈ 𝓝 y, ∃ W ∈ 𝓝 y, ∃ K : ℝ, 0 < K ∧
      ∀ x : Ω, x.val ∈ W → ∃ σ : Measure Ω, IsProbabilityMeasure σ ∧
        (∀ D : Set Ω, σ.real D ≤ K * ν.real D) ∧ (∀ᵐ z ∂σ, z.val ∈ O) ∧
        Integrable (fun z : Ω => q z) σ ∧
        ∀ w : C^∞⟮II, M; ℝ⟯, IsSemipositive11 (H + manifoldDdc J w w.contMDiff) →
          w x + q x ≤ ∫ z : Ω, w z + q z ∂σ

/-- No extension or modulus of continuity at the deleted points is
needed for the time-dependent potentials. -/
theorem regular_means (h : SmoothRiemannianMetric II M)
    (hh : CanonicalKahlerPotential.IsKahler h)
    (Ω : TopologicalSpace.Opens M) [SigmaCompactSpace Ω] (hd : Dense (Ω : Set M))
    {ν : Measure Ω} (H : Form E M 2) (hc : IsClosedReal11 H) (averages : SmoothMeans Ω ν H)
    (L : C^∞⟮II, Ω; ℝ⟯) (hn : ∀ x, L x ≤ 0) (hk : ∀ z : ℝ, IsCompact {x | z ≤ L x})
    (F : ℝ → C^∞⟮II, Ω; ℝ⟯) {T : ℝ} (hT : 0 < T)
    (bound : ∀ t ∈ Ioo 0 T, ∃ C : ℝ, ∀ x, |F t x| ≤ C) :
    let A := pullback (Subtype.val : Ω → M) contMDiff_subtype_val H
    (∀ x, SemiposAt A x) →
    (∀ x, SemiposAt (A + manifoldDdc J L L.contMDiff) x) →
    (∀ t ∈ Ioo 0 T, ∀ x, SemiposAt (A + manifoldDdc J (F t) (F t).contMDiff) x) →
    HasCorrectedMeans (𝓝[>] 0) (Subtype.val : Ω → M) ν (fun t _ x => F t x) := by
  intro A ha hl hf y
  obtain ⟨q, hq, hav⟩ := averages y
  refine ⟨q, hq, ?_⟩
  intro O hO
  obtain ⟨W, hW, K, hK, hw⟩ := hav O hO
  refine ⟨W, hW, K, hK, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hT] with t ht
  intro _ x hx
  obtain ⟨σ, hp, hσ, ho, hqi, hm⟩ := hw x hx
  obtain ⟨C, hC⟩ := bound t ht
  have h₀ : 0 ≤ C := (abs_nonneg _).trans (hC x)
  obtain ⟨d, w, hw', lim⟩ := regular_approximation h hh Ω hd H hc (F t) L h₀ hC hn hk
    ha (hf t ht) hl
  have hi : Integrable (fun z => F t z) σ :=
    Integrable.of_bound (F t).contMDiff.continuous.aestronglyMeasurable C
      (ae_of_all _ fun z => by simpa only [Real.norm_eq_abs] using hC z)
  refine ⟨σ, hp, hσ, ho, hi, hqi, ?_⟩
  exact regular_average_limit (u := fun a z => w a z.val) (d := d) (C := C + 2)
    x hi hqi (fun a _ => ((w a).contMDiff.continuous.comp continuous_subtype_val).measurable)
    (fun a h' => (hw' a h').1) lim (fun a h' => hm (w a) (hw' a h').2)

end MMPCheck
end

/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison in a fixed semipositive background.
-/
import OpenBackground
import ShiftedOpenTrace
import AffineMajorant


noncomputable section
open Bundle Manifold ComplexManifold ComplexManifold.PotentialCurrent Set MeasureTheory Filter
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (Ω : TopologicalSpace.Opens M) : MeasurableSpace Ω := borel Ω
private local instance (Ω : TopologicalSpace.Opens M) : BorelSpace Ω := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)

open FCapacityCanonicalApproximation
open DifferentialGeometry.DifferentialForm (pullback)
open private closed_add from RicciFlow.Analysis.Complex.LocalPotentialEnergyConvergence

set_option maxHeartbeats 1500000 in
-- The endpoint correction is restricted and used both in the pole and in the shifted potential.
/-- Uniform trace on the actual open, testing only smooth functions
on the compact resolution with respect to the fixed form A + B. -/
theorem compact_test_trace (h : SmoothRiemannianMetric II M)
    (hh : CanonicalKahlerPotential.IsKahler h)
    (Ω : TopologicalSpace.Opens M) [SigmaCompactSpace Ω] (hd : Dense (Ω : Set M))
    (A B : Form E M 2) (ha : IsClosedReal11 A) (hb : IsClosedReal11 B)
    (hA : ∀ x, SemiposAt A x) (hB : ∀ x, SemiposAt B x)
    {T : ℝ} (hT : 0 < T) (χ : Form E Ω 2) (b₁ : C^∞⟮II, M; ℝ⟯)
    (ℓ : C^∞⟮II, Ω; ℝ⟯) (hk : ∀ z : ℝ, IsCompact {x | z ≤ ℓ x}) (hn : ∀ x, ℓ x ≤ 0)
    {μ : Measure Ω} {φ : ℝ → C^∞⟮II, Ω; ℝ⟯} {g : ℝ → SmoothRiemannianMetric II Ω}
    {U : M → ℝ} (hU : Continuous U) :
    let i := (Subtype.val : Ω → M)
    let R := fun w : Form E M 2 => pullback i contMDiff_subtype_val w
    let ν := riemannianVolumeMeasure II Ω (h.restrictOpen Ω)
    R B = R A - (2 * T) • ((-(1 / 2 : ℝ)) • χ) +
      manifoldDdc J (b₁ ∘ i) (b₁.contMDiff.comp contMDiff_subtype_val) →
    (∀ x, SemiposAt (manifoldDdc J ℓ ℓ.contMDiff + (1 : ℝ) • R B) x) →
    PositiveSolution T (R A) χ μ φ g →
    TendstoInMeasure ν (fun t x => φ t x) (𝓝[>] 0) (U ∘ i) →
    SmoothMeans Ω ν (A + B) →
    ∃ ε : ℝ → ℝ, Tendsto ε (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x : Ω, |φ t x - U x| ≤ ε t := by
  intro i R ν hend hpole sol trace means
  let b : C^∞⟮II, Ω; ℝ⟯ := ⟨b₁ ∘ i, b₁.contMDiff.comp contMDiff_subtype_val⟩
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn b₁.contMDiff.continuous.continuousOn
  have bound (x : Ω) : |b x| ≤ C := by
    change |b₁ x.val| ≤ C
    simpa only [Real.norm_eq_abs] using hC x.val (mem_univ _)
  have ha' := open_semipos Ω hA
  have hb' := open_semipos Ω hB
  have poles := positive_poles_of_resolution Ω hT ha' b₁ hend ℓ hk hn hpole
  have he : R B = R A + T • χ + manifoldDdc J b b.contMDiff := by
    rw [smul_smul, show (2 * T) * (-(1 / 2 : ℝ)) = -T by ring,
      neg_smul, sub_neg_eq_add] at hend
    exact hend
  have hmaj := affine_majorant ha' hb' b he ℓ hpole φ (positive_form Ω sol)
  have hslab := affine_slab_shift (F := fun t x => φ t x) hT bound sol.2.1
  have hbound (t : ℝ) (ht : t ∈ Ioo 0 T) : ∃ K : ℝ, ∀ x, |affineShift T b φ t x| ≤ K := by
    obtain ⟨K, hK⟩ := hslab t t ht.1 le_rfl ht.2
    refine ⟨K, fun x => ?_⟩
    rw [affineShift_apply]
    exact hK t ⟨le_rfl, le_rfl⟩ x
  have hav := regular_means h hh Ω hd (A + B) (closed_add _ _ ha hb) means
    ℓ hn hk (affineShift T b φ) hT hbound
  dsimp only at hav
  rw [DifferentialGeometry.DifferentialForm.pullback_add] at hav
  have hv := hav hmaj.1 hmaj.2.1 hmaj.2.2
  obtain ⟨hfin, hopen⟩ := open_volume_measure h Ω
  apply shifted_open_trace hT sol poles i continuous_subtype_val hU trace b
    b.contMDiff.continuous bound
  simpa only [affineShift_apply] using hv

end MMPCheck
end

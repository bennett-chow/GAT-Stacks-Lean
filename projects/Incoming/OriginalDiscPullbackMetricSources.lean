/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Pullback.Coefficients
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPullbackMetric
import OriginalDiscVolumeRatioSources

/-! # Original metric coefficients on the regular open -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
open DifferentialGeometry.Geometry
variable [T2Space M]

/-- Keep the ambient reference coefficients on the open
manifold and use the original transition on every overlap
of restricted charts, including charts centered off the open. -/
def nativeDiscRestrictedFramesContract (h : SmoothRiemannianMetric II M) : Prop :=
  ∀ (Ω : TopologicalSpace.Opens M) (hn : Nonempty Ω)
    (c : OpenPartialHomeomorph M E), c ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M →
    let S := c.subtypeRestr hn
    S ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ Ω ∧
    S.target = c.target ∩ c.symm ⁻¹' (Ω : Set M) ∧
    EqOn (pullbackMetricCoefficients (h.restrictOpen Ω) S.symm)
      (pullbackMetricCoefficients h c.symm) S.target ∧
    ∀ e : OpenPartialHomeomorph M E, e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M →
      ∀ p : Ω, (p : M) ∈ c.source → (p : M) ∈ e.source →
      let φ := e ∘ c.symm
      let T := e.subtypeRestr hn
      DifferentiableAt ℂ φ (c p) ∧ ∀ g : SmoothRiemannianMetric II Ω, ∀ v w,
        pullbackMetricCoefficients g S.symm (c p) v w =
          pullbackMetricCoefficients g T.symm (e p)
            (fderiv ℂ φ (c p) v) (fderiv ℂ φ (c p) w)

omit [FiniteDimensional ℂ E] [T2Space M] in
private lemma restricted_atlas (Ω : TopologicalSpace.Opens M) (hn : Nonempty Ω)
    (c : OpenPartialHomeomorph M E) (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) :
    c.subtypeRestr hn ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ Ω := by
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · change ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (c ∘ (Subtype.val : Ω → M))
      (c.subtypeRestr hn).source
    exact (contMDiffOn_of_mem_maximalAtlas hc).comp
      (contMDiff_subtype_val (U := Ω)).contMDiffOn
      (fun x hx => by simpa only [c.subtypeRestr_source hn] using hx)
  intro z hz
  apply (ContMDiffWithinAt.subtypeVal_comp_iff Ω (c.subtypeRestr hn).symm
    (c.subtypeRestr hn).target z).mp
  apply ((contMDiffOn_symm_of_mem_maximalAtlas hc).mono
    (c.subtypeRestr_target_subset hn)).congr (fun w hw => c.subtypeRestr_symm_apply hn hw) z hz

/-- Identify the full coefficient, including mixed entries.
On an overlap, equality of the inverse chart germs gives
the original transition derivative in both slots. -/
theorem native_disc_restricted_frames (h : SmoothRiemannianMetric II M) :
    nativeDiscRestrictedFramesContract h := by
  intro Ω hn c hc S
  have hs := restricted_atlas Ω hn c hc
  refine ⟨hs, ?_, ?_, ?_⟩
  · ext z
    constructor
    · intro hz
      refine ⟨c.subtypeRestr_target_subset hn hz, ?_⟩
      change c.symm z ∈ Ω
      rw [← c.subtypeRestr_symm_apply hn hz]
      exact (S.symm z).property
    rintro ⟨hz, hu⟩
    let x : Ω := ⟨c.symm z, hu⟩
    have h₀ := c.map_subtype_source (s := Ω) hn (x := x) (c.map_target hz)
    change c (c.symm z) ∈ S.target at h₀
    rwa [c.right_inv hz] at h₀
  · intro z hz
    have he : (Subtype.val : Ω → M) ∘ S.symm =ᶠ[𝓝 z] c.symm :=
      (c.subtypeRestr_symm_eqOn hn).symm.eventuallyEq_of_mem (S.open_target.mem_nhds hz)
    have hd := (native_disc_pullback_metric (h.restrictOpen Ω) S hs).1
    have hd' := mfderiv_comp z (hasMFDerivAt_subtype_val (I := II) Ω (S.symm z)).mdifferentiableAt
      (hd.mdifferentiableAt_symm hz)
    have hh : (mfderiv II II S.symm z : E →L[ℝ] E) = mfderiv II II c.symm z := by
      rw [he.mfderiv_eq, mfderiv_subtype_val] at hd'
      exact hd'.symm
    change (h.inner ((S.symm z : Ω) : M) : E →L[ℝ] E →L[ℝ] ℝ).bilinearComp
        (mfderiv II II S.symm z) (mfderiv II II S.symm z) =
      (h.inner (c.symm z) : E →L[ℝ] E →L[ℝ] ℝ).bilinearComp
        (mfderiv II II c.symm z) (mfderiv II II c.symm z)
    rw [hh, show (S.symm z : M) = c.symm z from he.eq_of_nhds]
  intro e he p hp hp' φ T
  have hpS : p ∈ S.source := by
    rw [show S.source = Subtype.val ⁻¹' c.source from c.subtypeRestr_source hn]
    exact hp
  have hpT : p ∈ T.source := by
    rw [show T.source = Subtype.val ⁻¹' e.source from e.subtypeRestr_source hn]
    exact hp'
  have heq : (T ∘ S.symm) =ᶠ[𝓝 (c p)] φ := by
    filter_upwards [S.open_target.mem_nhds (S.map_source hpS)] with y hy
    exact congrArg e (c.subtypeRestr_symm_apply hn hy)
  refine ⟨((native_disc_pullback_metric h c hc).2.2.2 e he p hp hp').1, ?_⟩
  intro g v w
  have hT := restricted_atlas Ω hn e he
  have h₀ := ((native_disc_pullback_metric g S hs).2.2.2 T hT p hpS hpT).2 v w
  rw [← heq.fderiv_eq (𝕜 := ℂ)]
  exact h₀

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_restricted_frames))

end DifferentialGeometry.PDE.RicciFlow
end

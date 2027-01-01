/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.CurvatureVolume.BufferedSelection
import RicciFlow.Pseudolocality.CurvatureVolume.CompleteFinitePole
import RicciFlow.Pseudolocality.CurvatureVolume.IsoperimetricTimeBound
import RicciFlow.Pseudolocality.CurvatureVolume.BufferedMoving
import RicciFlow.Pseudolocality.CurvatureVolume.StandardModelAdapter
import RicciFlow.Pseudolocality.CurvatureVolume.ClosedStaticReduction

/-!
# Complete initial-ball curvature control reduced to an explicit static bridge

The static bridge below is an explicit modular premise. It asserts
almost-Euclidean isoperimetry and a scalar lower bound from unit curvature and
noncollapsing. The theorem in this file proves the subsequent parabolic
argument, conditional on that explicitly named static result. It is not an
unconditional curvature-volume pseudolocality provider.
-/
set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry.Flow
open scoped Manifold ContDiff ENNReal
universe u
namespace RicciFlow.Pseudolocality

/-- Static comparison contract, with its radius chosen before geometry.
Its producer is supplied by EuclideanStaticReduction and EuclideanC1. -/
def CompleteCurvatureVolumeInitialGeometryBridge (n : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ r : ℝ, 0 < r ∧
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
      [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M) (p : M),
      RiemannianMetricComplete g → InitialCurvatureVolume g p 1 (1 / 2) →
      ∀ q ∈ riemannianBallOf g p (1 / 4), InitialGeometry g q r δ

/-- The parabolic part of complete curvature-volume pseudolocality. Its only
external theorem premise is the displayed static geometry bridge. The fixed
initial ball has the exponential buffer needed by the eventual moving ball. -/
theorem complete_initial_ball_control_of_static_bridge
    {n : ℕ} (hn : 2 ≤ n) (hbridge : CompleteCurvatureVolumeInitialGeometryBridge.{u} n) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
        [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
        [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
        (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M)
        (p : M) (T : ℝ), 0 < T → T ≤ ε ^ 2 → IsRicciFlowOn g (Icc 0 T) →
        (∀ t ∈ Icc 0 T, RiemannianMetricComplete (g t)) →
        UniformCurvatureBound g (Icc 0 T) → InitialCurvatureVolume (g 0) p 1 (1 / 2) →
        ∀ t ∈ Icc 0 T, ∀ x ∈ riemannianBallOf (g 0) p
          (Real.exp ((n : ℝ) ^ 2) * ε), curvatureNorm (g t) x ≤ 1 / ε ^ 2 := by
  obtain ⟨δ, e, hδ, hδ1, he, _, htime⟩ :=
    complete_time_curvature_bound_of_initial_isoperimetry hn (by norm_num : (0 : ℝ) < 1)
  obtain ⟨r, hr, hgeom⟩ := hbridge δ hδ hδ1
  obtain ⟨Csq, hCsq, hsq⟩ := Analysis.CutoffProfile.exists_deriv_sq
  let β := Real.exp ((n : ℝ) ^ 2)
  have hβ : 0 < β := Real.exp_pos _
  have hb : 0 < min 1 (min (1 / (8 * β)) (e * r)) := by positivity
  obtain ⟨w, hw, hε, hεb, hsmall⟩ := exists_finite_selection_scale n Csq hb
  let ε := finiteSelectionScale n w
  have hε1 : ε ≤ 1 := hεb.trans (min_le_left _ _)
  have hεβ : ε ≤ 1 / (8 * β) :=
    hεb.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεer : ε ≤ e * r :=
    hεb.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hβε : β * ε ≤ 1 / 8 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 8 * β)).mp hεβ
    nlinarith only [hh]
  refine ⟨ε, hε, hε1, ?_⟩
  intro M _ _ _ _ _ _ g p T hT hTε hg hcomplete hbound hi t ht x hx
  have hunit : ∀ y ∈ riemannianBallOf (g 0) p 1, curvatureNorm (g 0) y ≤ 1 := by
    simpa only [one_pow, div_one] using hi.1
  have hx8 : x ∈ riemannianBallOf (g 0) p (1 / 8) :=
    riemannianBallOf_mono _ _ hβε hx
  have hx1 : x ∈ riemannianBallOf (g 0) p 1 :=
    riemannianBallOf_mono _ _ (by norm_num : (1 / 8 : ℝ) ≤ 1) hx8
  have hthreshold : 1 ≤ 1 / ε ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hε)).mpr
    nlinarith
  by_contra! hbad
  have htpos : 0 < t := by
    rcases eq_or_lt_of_le ht.1 with heq | hpos
    · subst t
      exact False.elim ((not_lt_of_ge ((hunit x hx1).trans hthreshold)) hbad)
    · exact hpos
  obtain ⟨τ, hτ, q, hq, hQε, hinit, hcap⟩ :=
    exists_buffered_initial_curvature_pole hbound hε hε1 p x ⟨htpos, ht.2⟩ hx8 hbad hunit
  let Q := curvatureNorm (g τ) q
  have hQ : 0 < Q := (by positivity : 0 < 1 / ε ^ 2).trans hQε
  have hτT : τ ≤ T := hτ.2.trans ht.2
  have hshort : T ≤ (e * r) ^ 2 :=
    hTε.trans (pow_le_pow_left₀ hε.le hεer 2)
  have hQT : Q * τ ≤ 1 := by
    simpa only [mul_comm] using
      htime M g q r T hr hT hshort hg hcomplete hbound
        (hgeom M (g 0) p (hcomplete 0 ⟨le_rfl, hT.le⟩) hi q hq) τ ⟨hτ.1, hτT⟩
  let : NeZero n := ⟨by omega⟩
  have hbuf : 2 * w ≤ Real.exp (-((n : ℝ) ^ 2 * 4)) * (1 / (16 * ε)) := by
    dsimp only [ε]
    convert (finiteSelectionScale_buffer n (by linarith : 0 < w)).le using 1
    ring_nf
  apply false_of_complete_selected_initial_curvature_cylinder hτ.1
    (hg.mono (fun s hs => ⟨hs.1, hs.2.trans hτT⟩))
    (fun s hs => hcomplete s ⟨hs.1, hs.2.trans hτT⟩) q hQ hε hQε.le hQT hw hCsq hsq
  · simpa only [finrank_euclideanSpace_fin] using hbuf
  · simpa only [finrank_euclideanSpace_fin] using hsmall
  · exact hcap
  · exact hinit
  · rfl

/-- The full standard-model complete target follows from the explicit static
bridge. This is a conditional reduction, not a completed provider theorem. -/
theorem standard_complete_curvature_volume_of_static_bridge
    {n : ℕ} (hn : 2 ≤ n) (hbridge : CompleteCurvatureVolumeInitialGeometryBridge.{u} n) :
    StandardCompleteCurvatureVolumePseudolocality.{u} n := by
  obtain ⟨ε, hε, hε1, hcontrol⟩ := complete_initial_ball_control_of_static_bridge hn hbridge
  refine ⟨ε, 1 / 2, hε, hε1, by norm_num, by norm_num, ?_⟩
  intro M _ _ _ _ _ _ g p a T r hT hr hg hcomplete hbound hi
  let c := r⁻¹ ^ 2
  have hc : 0 < c := sq_pos_of_pos (inv_pos.mpr hr)
  let ĝ := fun s => scaleMetric c hc (g (a + s / c))
  have hrad : Real.sqrt c * r = 1 := by
    rw [Real.sqrt_sq (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne']
  have hg' : IsRicciFlowOn ĝ (Icc 0 (c * T)) :=
    (hg.parabolic c hc a).mono (parabolic_closed_slab_subset hc)
  have hi' : InitialCurvatureVolume (ĝ 0) p 1 (1 / 2) := by
    simpa only [ĝ, zero_div, add_zero, hrad] using hi.scaleMetric c hc
  let b := min (c * T) (ε ^ 2)
  have hb : 0 < b := lt_min (mul_pos hc hT) (sq_pos_of_pos hε)
  have hgb : IsRicciFlowOn ĝ (Icc 0 b) :=
    hg'.mono (fun s hs => ⟨hs.1, hs.2.trans (min_le_left _ _)⟩)
  have hdom := parabolic_closed_slab_subset (a := a) (T := T) hc
  have hcomplete' : ∀ s ∈ Icc 0 b, RiemannianMetricComplete (ĝ s) := by
    intro s hs
    exact (hcomplete _ (hdom ⟨hs.1, hs.2.trans (min_le_left _ _)⟩)).scaleMetric c hc
  obtain ⟨C, hC, hCb⟩ := hbound.parabolic c hc a
  have hbound' : UniformCurvatureBound ĝ (Icc 0 b) :=
    ⟨C, hC, fun s hs x => hCb s (hdom ⟨hs.1, hs.2.trans (min_le_left _ _)⟩) x⟩
  have hcap := hcontrol M ĝ p b hb (min_le_right _ _) hgb hcomplete' hbound' hi'
  have hest : CurvatureVolumeEstimate ĝ p 0 (c * T) 1 ε :=
    curvatureVolumeEstimate_of_buffered_initial_cap (mul_pos hc hT) hε hgb p
      (by simpa only [finrank_euclideanSpace_fin] using hcap)
  apply curvatureVolumeEstimate_of_parabolic c hc
  simpa only [hrad] using hest

/-- General models are transported only after the standard-model parabolic
argument. The static bridge premise is retained visibly; Theorems supplies its proved producer. -/
theorem complete_curvature_volume_of_static_bridge
    {n : ℕ} (hn : 2 ≤ n) (hbridge : CompleteCurvatureVolumeInitialGeometryBridge.{u} n) :
    CompleteCurvatureVolumePseudolocality.{u} n :=
  completeCurvatureVolumePseudolocality_of_standard
    (standard_complete_curvature_volume_of_static_bridge hn hbridge)

/-- The complete static bridge specializes to closed initial metrics using
actual compactness-derived completeness. -/
theorem closed_initial_geometry_bridge_of_complete {n : ℕ}
    (h : CompleteCurvatureVolumeInitialGeometryBridge.{u} n) :
    ClosedCurvatureVolumeInitialGeometryBridge.{u} n := by
  intro δ hδ hδ1
  obtain ⟨r, hr, hh⟩ := h δ hδ hδ1
  refine ⟨r, hr, ?_⟩
  intro M _ _ _ _ _ _ g p hi q hq
  exact hh M g p (RiemannianMetricComplete.of_compact g) hi q hq

end RicciFlow.Pseudolocality

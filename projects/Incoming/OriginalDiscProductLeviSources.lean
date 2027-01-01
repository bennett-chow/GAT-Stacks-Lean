/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscProductLevi
import OriginalDiscScaleActionSources

/-! # Levi bound from the given adapted patches -/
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
open DifferentialGeometry.DifferentialForm
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
local notation "Sc" => C^∞⟮II, M; ℝ⟯

/-- The same adapted chart that controls the energy also gives
a lower Levi bound on its entire represented set. -/
def nativeDiscPatchLeviContract (L : Sc) : Prop :=
  ∀ (h : SmoothRiemannianMetric II M) (Θ : Form E M 2) (n : ℕ) (V : Set M),
    Module.finrank ℂ E = n + 2 → CanonicalKahlerPotential.IsKahler h →
    nativeDiscAdaptedPatch L h Θ n V →
      ∃ C : ℝ, And (0 ≤ C) (∀ p ∈ V, ∀ v : TangentSpace II p,
        0 ≤ (manifoldDdc J (-L) (-L).contMDiff + C • canonicalFundamentalForm h) p
          ![v, J p v])

open private contDiffOn_inner from RicciFlow.Analysis.Complex.KahlerEnergyNormalization
open private patch_J from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscAdaptedPatch

private lemma compact_levi {n : ℕ} {Ω : TopologicalSpace.Opens (Model (n + 1))}
    (g : LocalMetric n Ω) (u : Model (n + 1) → ℝ) (hu : ContDiffOn ℝ ∞ u Ω)
    (K : Set (Model (n + 1))) (hk : IsCompact K) (hi : K ⊆ (Ω : Set (Model (n + 1)))) :
    ∃ C : ℝ, And (0 ≤ C) (∀ x ∈ K, ∀ v : Model (n + 1),
      0 ≤ ddC u x ![v, complexJ (n + 1) v] + C * g.inner x v v) := by
  let G : Model (n + 1) → Model (n + 1) →L[ℝ] Model (n + 1) →L[ℝ] ℝ := fun x => g.inner x
  let H := fderiv ℝ (fderiv ℝ u)
  let P (x v : Model (n + 1)) := ddC u x ![v, complexJ (n + 1) v]
  let A := K ×ˢ Metric.sphere (0 : Model (n + 1)) 1
  have hA : IsCompact A := hk.prod (isCompact_sphere _ _)
  have hi' : MapsTo Prod.fst A (Ω : Set (Model (n + 1))) := fun _ hy => hi hy.1
  have hG : ContinuousOn (fun z => G z.1 z.2 z.2) A := by
    have hc : ContinuousOn G Ω := (contDiffOn_inner g).continuousOn
    exact ((hc.comp continuous_fst.continuousOn hi').clm_apply
      continuous_snd.continuousOn).clm_apply continuous_snd.continuousOn
  have hH : ContinuousOn H Ω :=
    ((hu.fderiv_of_isOpen Ω.isOpen (m := ∞) (by simp)).fderiv_of_isOpen Ω.isOpen
      (m := ∞) (by simp)).continuousOn
  have hP : ContinuousOn (fun z => P z.1 z.2) A := by
    simp only [P, ddC_complex_diagonal]
    have h := hH.comp continuous_fst.continuousOn hi'
    have hw := ((complexJ (n + 1)).continuous.comp continuous_snd).continuousOn (s := A)
    have hv := continuous_snd.continuousOn (s := A)
    exact (((h.clm_apply hv).clm_apply hv).add
      ((h.clm_apply hw).clm_apply hw)).div_const 2
  have hg (z) (hz : z ∈ A) : 0 < G z.1 z.2 z.2 := by
    apply g.pos z.1 (hi hz.1)
    intro h
    exact (Metric.ne_of_mem_sphere hz.2 one_ne_zero) h
  obtain ⟨B, hb⟩ := hA.exists_bound_of_continuousOn (hP.div hG fun z hz => (hg z hz).ne')
  let C := max B 0
  refine ⟨C, le_max_right _ _, ?_⟩
  intro x hx v
  by_cases hv : v = 0
  · change 0 ≤ P x v + C * G x v v
    rw [hv]
    unfold P
    rw [ddC_complex_diagonal]
    simp
  let c := ‖v‖⁻¹
  have hc : 0 < c := by dsimp only [c]; positivity
  have hmem : (x, c • v) ∈ A := by
    refine ⟨hx, Metric.mem_sphere.mpr ?_⟩
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hc.le]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)
  have hb' : -(P x (c • v) / G x (c • v) (c • v)) ≤ C :=
    (neg_le_abs _).trans ((hb _ hmem).trans (le_max_left _ _))
  rw [← neg_div] at hb'
  have hl := (div_le_iff₀ (hg _ hmem)).mp hb'
  have hscale : P x (c • v) = c ^ 2 * P x v := by
    simp only [P, ddC_complex_diagonal, map_smul, _root_.smul_apply, smul_eq_mul]
    ring
  change -P x (c • v) ≤ C * G x (c • v) (c • v) at hl
  rw [hscale] at hl
  simp only [map_smul, _root_.smul_apply, smul_eq_mul] at hl
  change 0 ≤ P x v + C * G x v v
  apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos hc)
  linarith only [hl]

private lemma chart_onto {n : ℕ} {Ω : TopologicalSpace.Opens (Model (n + 1))}
    (g : LocalMetric n Ω) (x : Model (n + 1)) (hx : x ∈ (Ω : Set (Model (n + 1))))
    (hd : Module.finrank ℂ E = n + 1) (h : SmoothRiemannianMetric II M) (p : M)
    (e : Model (n + 1) →L[ℝ] TangentSpace II p)
    (hb : ∀ v w, g.inner x v w = h.inner p (e v) (e w)) :
    Function.Surjective e := by
  have hdim : Module.finrank ℝ (Model (n + 1)) = Module.finrank ℝ (TangentSpace II p) := by
    change Module.finrank ℝ (Model (n + 1)) = Module.finrank ℝ E
    rw [finrank_real_of_complex, finrank_real_of_complex, hd, finrank_euclideanSpace_fin]
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := e.toLinearMap) hdim).mp
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  by_contra hn
  have hp := g.pos x hx v hn
  change e v = 0 at hv
  erw [hb v v, hv] at hp
  simp at hp

/-- Use the smooth factor on the full compact subball before
restricting the bound to the points of the divisor complement. -/
theorem native_disc_patch_levi (L : Sc) : nativeDiscPatchLeviContract L := by
  intro h Θ n V hd hh data
  obtain ⟨r, hr, rest⟩ := data
  let Ω : TopologicalSpace.Opens (Model (n + 2)) := ⟨Metric.ball 0 (2 * r), Metric.isOpen_ball⟩
  obtain ⟨g, F, s, q, ψ, _, _, hq, hp, _, hchart, hcov⟩ := rest
  let u := fun z => Real.log (q z) - 1
  have hu : ContDiffOn ℝ ∞ u Ω := (hq.log (fun z hz => (hp z hz).ne')).sub contDiffOn_const
  have hi : Metric.closedBall (0 : Model (n + 2)) r ⊆ (Ω : Set (Model (n + 2))) :=
    fun _ hx => Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt (by linarith))
  obtain ⟨C, hc, hbound⟩ := compact_levi g u hu _ (isCompact_closedBall _ _) hi
  refine ⟨C, hc, ?_⟩
  intro p hp' w
  obtain ⟨x, hx, hs, rfl⟩ := hcov p hp'
  obtain ⟨hψ, hb, _, _⟩ := hchart x (hi hx) hs
  let e : Model (n + 2) →L[ℝ] TangentSpace II (ψ x) := mfderiv 𝓘(ℝ, Model (n + 2)) II ψ x
  obtain ⟨v, rfl⟩ := chart_onto g x (hi hx) hd h (ψ x) e hb w
  have hw := native_disc_product_levi L n Ω s q ψ hq hp
    (fun y hy hys => ⟨(hchart y hy hys).1, (hchart y hy hys).2.2.2⟩)
    x (hi hx) hs v (complexJ (n + 2) v)
  have hj : e (complexJ (n + 2) v) = J (ψ x) (e v) := patch_J ψ x hψ v
  change manifoldDdc J (-L) (-L).contMDiff (ψ x) ![e v, e (complexJ (n + 2) v)] = _ at hw
  rw [hj] at hw
  change 0 ≤ manifoldDdc J (-L) (-L).contMDiff (ψ x) ![e v, J (ψ x) (e v)] +
    C * canonicalFundamentalForm h (ψ x) ![e v, J (ψ x) (e v)]
  rw [hw, canonicalFundamentalForm_apply h hh.1, hh.1]
  have hle := hbound x hx v
  erw [hb v v] at hle
  exact hle

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_patch_levi))

end DifferentialGeometry.PDE.RicciFlow
end

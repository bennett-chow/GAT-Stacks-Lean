/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscProductLevi

/-! # Reference comparisons on a finite divisor cover -/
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

/-- The endpoint comparison follows from the same chart
fields. Local Levi estimates on the patches suffice. -/
def nativeDiscCoverFormsContract (L : Sc) : Prop :=
  ∀ (h : SmoothRiemannianMetric II M) (Θ : Form E M 2) (n : ℕ),
    let B := canonicalFundamentalForm h
    let Q := manifoldDdc J (-L) (-L).contMDiff
    Module.finrank ℂ E = n + 2 → CanonicalKahlerPotential.IsKahler h → IsClosedReal11 Θ →
    ∀ {ι : Type*} [Fintype ι] (V : ι → Set M), (∀ p, ∃ i, p ∈ V i) →
      (∀ i, nativeDiscAdaptedPatch L h Θ n (V i)) →
      (∀ i, ∃ C : ℝ, And (0 ≤ C) (∀ p ∈ V i, ∀ v : TangentSpace II p,
        0 ≤ (Q + C • B) p ![v, J p v])) →
      ∃ C H : ℝ, (0 ≤ C) ∧ (0 ≤ H) ∧ IsSemipositive11 (Q + C • B) ∧
        IsSemipositive11 (H • B - Θ)

open private contDiffOn_inner from RicciFlow.Analysis.Complex.KahlerEnergyNormalization
open private hermitian_reference from RicciFlow.Geometry.Flow.RicciFlow.NativePhysicalTraceMass
open private ddc_closed from RicciFlow.Analysis.Complex.LocalPotentialVolumeConvergence

private lemma endpoint_ratio {n : ℕ} {Ω : TopologicalSpace.Opens (Model (n + 1))}
    (g : LocalMetric n Ω) (F : Semipositive.Field n) (hF : SemipositiveGeometry Ω F)
    (K : Set (Model (n + 1))) (hk : IsCompact K) (hi : K ⊆ (Ω : Set (Model (n + 1)))) :
    ∃ C : ℝ, And (0 ≤ C) (∀ x ∈ K, ∀ v : Model (n + 1), F x v v ≤ C * g.inner x v v) := by
  let G : Model (n + 1) → Model (n + 1) →L[ℝ] Model (n + 1) →L[ℝ] ℝ := fun x => g.inner x
  let A := K ×ˢ Metric.sphere (0 : Model (n + 1)) 1
  have hA : IsCompact A := hk.prod (isCompact_sphere _ _)
  have hi' : MapsTo Prod.fst A (Ω : Set (Model (n + 1))) := fun _ hy => hi hy.1
  have hG : ContinuousOn (fun z => G z.1 z.2 z.2) A := by
    have hc : ContinuousOn G Ω := (contDiffOn_inner g).continuousOn
    exact ((hc.comp continuous_fst.continuousOn hi').clm_apply
      continuous_snd.continuousOn).clm_apply continuous_snd.continuousOn
  have hP : ContinuousOn (fun z => F z.1 z.2 z.2) A :=
    ((hF.1.continuousOn.comp continuous_fst.continuousOn hi').clm_apply
      continuous_snd.continuousOn).clm_apply continuous_snd.continuousOn
  have hg (z) (hz : z ∈ A) : 0 < G z.1 z.2 z.2 := by
    apply g.pos z.1 (hi hz.1)
    intro h
    exact (Metric.ne_of_mem_sphere hz.2 one_ne_zero) h
  obtain ⟨B, hb⟩ := hA.exists_bound_of_continuousOn (hP.div hG fun z hz => (hg z hz).ne')
  let C := max B 0
  refine ⟨C, le_max_right _ _, ?_⟩
  intro x hx v
  by_cases hv : v = 0
  · change F x v v ≤ C * G x v v
    simp [hv]
  let c := ‖v‖⁻¹
  have hc : 0 < c := by dsimp only [c]; positivity
  have hmem : (x, c • v) ∈ A := by
    refine ⟨hx, Metric.mem_sphere.mpr ?_⟩
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hc.le]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)
  have hb' : F x (c • v) (c • v) / G x (c • v) (c • v) ≤ C :=
    (le_abs_self _).trans ((hb _ hmem).trans (le_max_left _ _))
  have hl := (div_le_iff₀ (hg _ hmem)).mp hb'
  change F x v v ≤ C * G x v v
  change F x (c • v) (c • v) ≤ C * G x (c • v) (c • v) at hl
  simp only [map_smul, _root_.smul_apply, smul_eq_mul] at hl
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hc)).mp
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

private lemma endpoint_local (L : Sc) (h : SmoothRiemannianMetric II M) (Θ : Form E M 2)
    (n : ℕ) (V : Set M) (hd : Module.finrank ℂ E = n + 2)
    (hh : CanonicalKahlerPotential.IsKahler h) (data : nativeDiscAdaptedPatch L h Θ n V) :
    ∃ H : ℝ, And (0 ≤ H) (∀ p ∈ V, ∀ v : TangentSpace II p,
      Θ p ![v, J p v] ≤ H * canonicalFundamentalForm h p ![v, J p v]) := by
  obtain ⟨r, hr, rest⟩ := data
  let Ω : TopologicalSpace.Opens (Model (n + 2)) := ⟨Metric.ball 0 (2 * r), Metric.isOpen_ball⟩
  obtain ⟨g, F, s, q, ψ, _, hF, _, _, _, hchart, hcov⟩ := rest
  have hi : Metric.closedBall (0 : Model (n + 2)) r ⊆ (Ω : Set (Model (n + 2))) :=
    fun _ hx => Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt (by linarith))
  obtain ⟨H, hc, hbound⟩ := endpoint_ratio g F hF _ (isCompact_closedBall _ _) hi
  refine ⟨H, hc, ?_⟩
  intro p hp w
  obtain ⟨x, hx, hs, rfl⟩ := hcov p hp
  obtain ⟨_, hb, ht, _⟩ := hchart x (hi hx) hs
  let e : Model (n + 2) →L[ℝ] TangentSpace II (ψ x) := mfderiv 𝓘(ℝ, Model (n + 2)) II ψ x
  obtain ⟨v, rfl⟩ := chart_onto g x (hi hx) hd h (ψ x) e hb w
  rw [canonicalFundamentalForm_apply h hh.1, hh.1]
  have hle := hbound x hx v
  erw [ht v v, hb v v] at hle
  exact hle

/-- Use sums of nonnegative local constants for both comparisons.
No selection of a preferred chart as a function of the point is needed. -/
theorem native_disc_cover_forms (L : Sc) : nativeDiscCoverFormsContract L := by
  intro h Θ n B Q hd hh ht ι _ V hc hv hl
  choose C hC hlev using hl
  choose H hH hup using fun i => endpoint_local L h Θ n (V i) hd hh (hv i)
  have hb : IsSemipositive11 B := hermitian_reference h hh.1
  have hq : IsClosedReal11 Q := ddc_closed (-L)
  refine ⟨∑ i, C i, ∑ i, H i, Finset.sum_nonneg (fun i _ => hC i),
    Finset.sum_nonneg (fun i _ => hH i), ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro x v w
    change Q x ![J x v, J x w] + (∑ i, C i) * B x ![J x v, J x w] =
      Q x ![v, w] + (∑ i, C i) * B x ![v, w]
    rw [hq.2, hb.1]
  · intro x v
    obtain ⟨i, hi⟩ := hc x
    have hm := Finset.single_le_sum (f := C) (fun j _ => hC j) (Finset.mem_univ i)
    exact (hlev i x hi v).trans
      (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hm (hb.2 x v)))
  · intro x v w
    rw [sub_eq_add_neg, ← neg_one_smul ℝ Θ]
    change (∑ i, H i) * B x ![J x v, J x w] + (-1) * Θ x ![J x v, J x w] =
      (∑ i, H i) * B x ![v, w] + (-1) * Θ x ![v, w]
    rw [ht.2, hb.1]
  intro x v
  obtain ⟨i, hi⟩ := hc x
  have hm := Finset.single_le_sum (f := H) (fun j _ => hH j) (Finset.mem_univ i)
  rw [sub_eq_add_neg, ← neg_one_smul ℝ Θ]
  change 0 ≤ (∑ i, H i) * B x ![v, J x v] + (-1) * Θ x ![v, J x v]
  rw [neg_one_mul, ← sub_eq_add_neg]
  exact sub_nonneg.mpr ((hup i x hi v).trans (mul_le_mul_of_nonneg_right hm (hb.2 x v)))

end DifferentialGeometry.PDE.RicciFlow
end

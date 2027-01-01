/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SolitonAxialTranslation

/-! # Global injectivity and metric of the flow extension of a regular level -/
noncomputable section
open Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace BryantBlueprint.SteadyTranslation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
  (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
  (hc : RiemannianMetricComplete (I := I) g) (hs : gradientRicciSoliton g f 0)
local notation "Φ" => canonicalFlowDiffeomorph g f 0 hc hs
local notation "G" => canonicalMetricFamily g f 0 hc hs

/-- A noncritical gradient orbit stays noncritical at every finite physical time,
and the potential strictly increases throughout its entire orbit. -/
theorem strictMono_orbit (x : M) (hx : gradFun g f x ≠ 0) :
    StrictMono (fun r : ℝ => f (Φ r x)) := by
  apply strictMono_of_deriv_pos
  intro r
  have hnon : gradFun g f (Φ r x) ≠ 0 := by
    rw [← map_gradient g f hc hs r x]
    exact fun h => hx (((Φ r).mfderivToContinuousLinearEquiv (by simp) x).injective
      (h.trans (map_zero _).symm))
  have h := canonicalPotential_hasDerivAt g f 0 hc hs (t := r) (by simp [canonicalTimeDomain]) x
  have hp : canonicalFlowParameter 0 = id := funext fun _ => canonicalFlowParameter_of_zero
  simp only [canonicalPotential, ContMDiffMap.comp_apply] at h
  rw [hp] at h
  have he : canonicalFlowMap g f 0 hc hs r x = Φ r x :=
    (canonicalFlowDiffeomorph_apply _ _ _ _ _ _ _).symm
  change HasDerivAt (fun t : ℝ => f (Φ t x)) _ r at h
  rw [h.deriv, zero_mul, sub_zero, div_one, one_mul, id_eq, he]
  exact g.pos _ _ hnon

/-- An arbitrary injectively marked regular level extends injectively along the
whole axis by the physical steady flow. The level's other components and distant
critical points do not enter the argument. -/
theorem injective_translated_level {L : Type*} (i : L → M) (hi : Function.Injective i)
    {c : ℝ} (hlevel : ∀ z, f (i z) = c) (hreg : ∀ z, gradFun g f (i z) ≠ 0)
    {d : ℝ} (hd : 0 < d) :
    Function.Injective (fun q : ℝ × L => Φ (q.1 / d) (i q.2)) := by
  rintro ⟨s,z⟩ ⟨t,w⟩ he
  change Φ (s / d) (i z) = Φ (t / d) (i w) at he
  have ho := congrArg (Φ (-(t / d))) he
  rw [action, action, add_neg_cancel, canonicalFlowDiffeomorph_zero] at ho
  have hp : f (Φ (s / d + -(t / d)) (i z)) = f (Φ 0 (i z)) := by
    rw [ho, canonicalFlowDiffeomorph_zero]
    change f (i w) = f (i z)
    rw [hlevel, hlevel]
  have ht := (strictMono_orbit g f hc hs (i z) (hreg z)).injective hp
  have hst : s = t := by
    have hdiv : s / d = t / d := by linarith
    exact (div_left_inj' hd.ne').mp hdiv
  subst t
  exact Prod.ext rfl (hi ((Φ (s / d)).injective he))

/-- Joint smoothness of the actual complete steady action at all physical times. -/
theorem smooth_action : ContMDiff (𝓘(ℝ).prod I) I ∞ (fun q : ℝ × M => Φ q.1 q.2) := by
  intro q
  have h := canonicalFlowMap_contMDiffAt g f 0 hc hs (t := q.1) (by simp [canonicalTimeDomain]) q.2
  have hp : canonicalFlowParameter 0 = id := funext fun _ => canonicalFlowParameter_of_zero
  rw [hp] at h
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ =>
    canonicalFlowDiffeomorph_apply _ _ _ _ _ _ _)

variable {E' H' L : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace L] [ChartedSpace H' L]

/-- All differential components of the translated tube, in physical variables. -/
theorem mfderiv_translated_level (i : L → M) (hi : ContMDiff J I ∞ i) (d s : ℝ) (z : L)
    (a : ℝ) (v : TangentSpace J z) :
    mfderiv (𝓘(ℝ).prod J) I (fun q : ℝ × L => Φ (q.1 / d) (i q.2)) (s,z) (a,v) =
      mfderiv I I (Φ (s / d)) (i z) (mfderiv J I i z v) +
        (a / d) • gradFun g f (Φ (s / d) (i z)) := by
  let φ := fun q : ℝ × L => Φ (q.1 / d) (i q.2)
  have hτ : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (fun t : ℝ => t / d) := (contDiff_id.div_const d).contMDiff
  have hcφ : ContMDiff (𝓘(ℝ).prod J) I ∞ φ :=
    (smooth_action g f hc hs).comp ((hτ.comp contMDiff_fst).prodMk (hi.comp contMDiff_snd))
  have hτ' := ((hasDerivAt_id s).div_const d).hasFDerivAt.hasMFDerivAt
  have hax := (orbit_hasMFDerivAt g f hc hs (s / d) (i z)).comp s hτ'
  have hsp := mfderiv_comp z ((Φ (s / d)).contMDiff.mdifferentiable (by simp) (i z))
    (hi.mdifferentiable (by simp) z)
  change mfderiv _ _ φ (s,z) (a,v) = _
  erw [mfderiv_prod_eq_add_comp (hcφ.mdifferentiable (by simp) (s,z))]
  change mfderiv 𝓘(ℝ) I (fun r : ℝ => Φ (r / d) (i z)) s a +
    mfderiv J I (fun y => Φ (s / d) (i y)) z v = _
  erw [hax.mfderiv, hsp, add_comm]
  change _ + (a * (1 / d)) • gradFun g f (Φ (s / d) (i z)) = _
  rw [mul_one_div]
  rfl

/-- The full pullback metric of the actual injective translated tube is read on the
original leaf with axial speed `d⁻¹ ∇f` and canonical parabolic time `d*s`. -/
theorem translated_level_metric (i : L → M) (hi : ContMDiff J I ∞ i)
    {d : ℝ} (hd : 0 < d) (s : ℝ) (z : L) (a b : ℝ) (v w : TangentSpace J z) :
    let φ := fun q : ℝ × L => Φ (q.1 / d) (i q.2)
    d ^ 2 * g.inner (φ (s,z))
      (mfderiv (𝓘(ℝ).prod J) I φ (s,z) (a,v))
      (mfderiv (𝓘(ℝ).prod J) I φ (s,z) (b,w)) =
    d ^ 2 * (G ((d * s) / d ^ 2)).inner (i z)
      (mfderiv J I i z v + (a / d) • gradFun g f (i z))
      (mfderiv J I i z w + (b / d) • gradFun g f (i z)) := by
  dsimp only
  rw [mfderiv_translated_level g f hc hs i hi, mfderiv_translated_level g f hc hs i hi]
  exact translated_inner g f hc hs hd s (i z) _ _ a b

end BryantBlueprint.SteadyTranslation

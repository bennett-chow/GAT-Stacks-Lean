import RicciFlow.CheegerNaber2015.FourManifold.RadialFlow.Cutoff
import RicciFlow.CheegerNaber2015.Slicing.Coverage.FlowHit
import Mathlib.Analysis.ODE.ExistUnique

/-! Exact evolution of the marked radial potential for positive and negative flow times. -/
noncomputable section
open Set Manifold TopologicalSpace Metric Filter Function Bundle
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.FourManifold
open Analysis.ODE Geometry.Operator
local notation "E" => EuclideanSpace ℝ (Fin 4)

/-- Uniqueness for a cutoff scalar equation recovers the uncut exponential between any
two times for which that exponential stays on the prescribed plateau. -/
theorem radial_scalar_eq_exp {β h : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β)
    (hR : ∀ s, h s ∈ Icc 0 16)
    (hh : ∀ s, HasDerivAt h (2 * β (h s) * h s) s) {a c t : ℝ}
    (hK : Icc a c ⊆ Icc 0 16) (hone : EqOn β 1 (Icc a c))
    (hband : ∀ s ∈ uIcc 0 t, Real.exp (2 * s) * h 0 ∈ Icc a c) :
    h t = Real.exp (2 * t) * h 0 := by
  let G := fun s : ℝ => Real.exp (2 * s) * h 0
  let V := fun w : ℝ => 2 * β w * w
  have hV : ContDiff ℝ 1 V := (contDiff_const.mul (hβ.of_le (by simp))).mul contDiff_id
  obtain ⟨L,hL⟩ := hV.contDiffOn.exists_lipschitzOnWith (s := Icc (0 : ℝ) 16)
    (by simp) (convex_Icc ..) isCompact_Icc
  have hG (s : ℝ) : HasDerivAt G (2 * G s) s := by
    convert (((hasDerivAt_id s).const_mul 2).exp.mul_const (h 0)) using 1
    all_goals simp [G, mul_comm] <;> ring
  have hGe (s : ℝ) (hs : s ∈ uIcc 0 t) : HasDerivAt G (V (G s)) s := by
    have he : β (G s) = 1 := hone (hband s hs)
    simpa only [V,he,mul_one] using hG s
  have h0 : h 0 = G 0 := by simp [G]
  rcases le_total 0 t with ht | ht
  · rw [uIcc_of_le ht] at hband hGe
    exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => V) (s := fun _ => Icc 0 16)
      (fun _ _ => hL) (fun s _ => (hh s).continuousAt.continuousWithinAt)
      (fun s _ => (hh s).hasDerivWithinAt) (fun s _ => hR s)
      (fun s _ => (hG s).continuousAt.continuousWithinAt)
      (fun s hs => (hGe s ⟨hs.1,hs.2.le⟩).hasDerivWithinAt)
      (fun s hs => hK (hband s ⟨hs.1,hs.2.le⟩)) h0 ⟨ht,le_rfl⟩
  · rw [uIcc_of_ge ht] at hband hGe
    exact ODE_solution_unique_of_mem_Icc_left (v := fun _ => V) (s := fun _ => Icc 0 16)
      (fun _ _ => hL) (fun s _ => (hh s).continuousAt.continuousWithinAt)
      (fun s _ => (hh s).hasDerivWithinAt) (fun s _ => hR s)
      (fun s _ => (hG s).continuousAt.continuousWithinAt)
      (fun s hs => (hGe s ⟨hs.1.le,hs.2⟩).hasDerivWithinAt)
      (fun s hs => hK (hband s ⟨hs.1.le,hs.2⟩)) h0 ⟨le_rfl,ht⟩

variable {Y : Type*} [MetricSpace Y] {b : Y}

/-- The actual squared ambient radius under the cutoff dilation flow is multiplied by
the exponential at every time whose model trajectory stays in the plateau. -/
theorem SmoothRadialRegion.radialPotential_curveAt (S : SmoothRadialRegion b)
    {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) {a c : ℝ}
    (ha : 0 ≤ a) (hc : c ≤ 16) (hone : β =ᶠ[𝓝ˢ (Icc a c)] 1) :
    letI := S.atlas
    letI := S.manifold
    ∀ (X : Cₛ^∞⟮𝓡 4; E, (TangentSpace (𝓡 4) : puncturedFourBall b → Type _)⟯)
      (_hX : ∀ x, X x = (β (radialPotential b x) / 2) • gradFun S.metric (radialPotential b) x)
      (H : ∀ x, ∃ γ : ℝ → puncturedFourBall b, γ 0 = x ∧ IsMIntegralCurve γ X)
      (x : puncturedFourBall b) (t : ℝ),
      (∀ s ∈ uIcc 0 t, Real.exp (2 * s) * radialPotential b x ∈ Icc a c) →
      radialPotential b (curveAt X H x t) = Real.exp (2 * t) * radialPotential b x := by
  let := S.atlas
  let := S.manifold
  intro X hX H x t hband
  let f := radialPotential b
  let γ := curveAt X H x
  let h := f ∘ γ
  have hzero : h 0 = f x := congrArg f (curveAt_zero X H x)
  change h t = Real.exp (2 * t) * f x
  rw [← hzero]
  apply radial_scalar_eq_exp (h := h) hβ _ _ (Icc_subset_Icc ha hc)
    (fun z hz => (eventually_nhdsSet_iff_forall.mp hone z hz).self_of_nhds)
  · simpa only [hzero] using hband
  · intro s
    have hle := (γ s).property.2
    change dist (γ s).val b < 4 at hle
    change 0 ≤ dist (γ s).val b ^ 2 ∧ dist (γ s).val b ^ 2 ≤ 16
    exact ⟨sq_nonneg _,by nlinarith [dist_nonneg (x := (γ s).val) (y := b)]⟩
  · intro s
    have hd := hasDerivAt_comp_integralCurve_of_mdifferentiableAt (t := s)
      (curveAt_integralCurve X H x) (S.smooth.mdifferentiable (by simp) (γ s))
    change HasDerivAt h (mfderiv (𝓡 4) 𝓘(ℝ) f (γ s) (X (γ s))) s at hd
    rw [hX,map_smul,← inner_gradFun] at hd
    change HasDerivAt h ((β (h s) / 2) * normGradSqFun S.metric f (γ s)) s at hd
    rw [S.gradient_eq] at hd
    convert hd using 1
    change 2 * β (h s) * h s = β (h s) / 2 * (4 * h s)
    ring

end DifferentialGeometry.FourManifold

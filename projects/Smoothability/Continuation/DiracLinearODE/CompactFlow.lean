import TauCeti.Analysis.ODE.InitialCondition
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! # Smooth solution families near a compact integral curve

A single compactly supported extension of the original field agrees near the whole
reference trajectory. Its actual global flow supplies one jointly smooth family at all
orders. Compactness gives a common neighborhood of initial values where the family solves
the original equation throughout the retained closed interval.
-/

noncomputable section
open Set Filter
open scoped ContDiff Topology NNReal

namespace ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem contDiff_infty_globalSolution [CompleteSpace E]
    (v : E → E) {C : ℝ≥0} (hv : LipschitzWith C v) (hvs : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun p : E × ℝ => globalSolution v hv p.1 p.2) := by
  apply contDiff_infty.mpr
  intro n
  apply (contDiff_globalSolution n v hv (hvs.of_le (by simp))).of_le
  exact_mod_cast (Nat.le_succ n)

/-- A smooth vector field admits a jointly smooth family of solutions near any supplied
compact integral curve. The initial time lies inside the reference interval. The family
solves the original equation on a common neighborhood of initial values, including actual
two-sided derivatives at both endpoints, and agrees with the reference curve there. -/
theorem exists_contDiff_solution_family_on_Icc [FiniteDimensional ℝ E]
    {v : E → E} {U : Set E} (hU : IsOpen U) (hv : ContDiffOn ℝ ∞ v U)
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b) {γ : ℝ → E}
    (hγ : ContinuousOn γ (Icc a b))
    (hγ' : ∀ t ∈ Ioo a b, HasDerivAt γ (v (γ t)) t)
    (hγU : MapsTo γ (Icc a b) U) :
    ∃ Φ : E → ℝ → E, ∃ V : Set E,
      IsOpen V ∧ γ t₀ ∈ V ∧
      ContDiff ℝ ∞ (fun p : E × ℝ => Φ p.1 p.2) ∧
      (∀ y, Φ y t₀ = y) ∧
      (∀ t ∈ Icc a b, Φ (γ t₀) t = γ t) ∧
      ∀ y ∈ V, ∀ t ∈ Icc a b,
        Φ y t ∈ U ∧ HasDerivAt (Φ y) (v (Φ y t)) t := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨g, hg, hgc, _, hgv⟩ := hv.exists_contDiff_eventuallyEq_on_isCompact
    (isCompact_Icc.image_of_continuousOn hγ) hU hγU.image_subset
  obtain ⟨C, hC⟩ := hg.lipschitzWith_of_hasCompactSupport hgc (by simp)
  let Φ := fun y t => globalSolution g hC y (t - t₀)
  have hΦ : ContDiff ℝ ∞ (fun p : E × ℝ => Φ p.1 p.2) :=
    (contDiff_infty_globalSolution g hC hg).comp
      (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))
  have hΦ₀ (y : E) : Φ y t₀ = y := by
    simp only [Φ, sub_self, globalSolution_zero]
  have hΦ' (y : E) (t : ℝ) : HasDerivAt (Φ y) (g (Φ y t)) t :=
    (hasDerivAt_globalSolution g hC y (t - t₀)).comp_sub_const t t₀
  have hreference : EqOn (Φ (γ t₀)) γ (Icc a b) := by
    apply ODE_solution_unique_of_mem_Icc (v := fun _ z => g z) (s := fun _ => univ)
      (fun _ _ => hC.lipschitzOnWith) ht₀
      ((hΦ.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn)
      (fun t _ => hΦ' (γ t₀) t) (fun _ _ => mem_univ _) hγ _
      (fun _ _ => mem_univ _) (hΦ₀ (γ t₀))
    intro t ht
    rw [(hgv (γ t) (mem_image_of_mem γ (Ioo_subset_Icc_self ht))).eq_of_nhds]
    exact hγ' t ht
  have hnear : ∀ᶠ y in 𝓝 (γ t₀), ∀ t ∈ Icc a b,
      Φ y t ∈ U ∧ g (Φ y t) = v (Φ y t) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have htarget : ∀ᶠ z in 𝓝 (γ t), z ∈ U ∧ g z = v z := by
      filter_upwards [hU.mem_nhds (hγU ht), hgv (γ t) (mem_image_of_mem γ ht)]
        with z hz hzg
      exact ⟨hz, hzg⟩
    have htends : Tendsto (fun p : E × ℝ => Φ p.1 p.2) (𝓝 (γ t₀, t)) (𝓝 (γ t)) := by
      simpa only [hreference ht] using hΦ.continuous.continuousAt.tendsto (x := (γ t₀, t))
    exact htends.eventually htarget
  obtain ⟨V, hVsub, hV, hV₀⟩ := mem_nhds_iff.mp hnear
  refine ⟨Φ, V, hV, hV₀, hΦ, hΦ₀, hreference, ?_⟩
  intro y hy t ht
  have h := hVsub hy t ht
  exact ⟨h.1, h.2 ▸ hΦ' y t⟩

end ODE

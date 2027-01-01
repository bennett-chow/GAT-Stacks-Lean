/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.WeightedShell
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.FluxCoefficients

/-! # Radial transport with exterior weighted data

Each source and flux can have its own decay exponent and its own compact cutoff.
Finite minima give a common positive exponent. Neighborhood agreement on a tail
preserves the derivatives entering the radial equation there.
-/

noncomputable section
open Filter Function Metric MeasureTheory Set
open scoped ContDiff Topology

namespace BryantBlueprint
local notation "L∞" => comap (norm : Euc 4 → ℝ) atTop

/-- Reduction of the exponential weight preserves absolute integrability globally
or on any restricted measure. -/
theorem integrable_weight_mono {μ : Measure (Euc 4)} {u : Euc 4 → ℝ} {a b : ℝ}
    (hi : Integrable (fun x => Real.exp (b * ‖x‖) * |u x|) μ) (hab : a ≤ b) :
    Integrable (fun x => Real.exp (a * ‖x‖) * |u x|) μ := by
  let F (x : Euc 4) := Real.exp ((a - b) * ‖x‖)
  have hF : Continuous F := (continuous_const.mul continuous_norm).rexp
  have h := hi.bdd_mul (c := 1) hF.aestronglyMeasurable (.of_forall fun x => by
    change ‖Real.exp _‖ ≤ 1
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hab) (norm_nonneg _)))
  exact h.congr (.of_forall fun x => by
    dsimp only [F]
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring)

/-- A common positive exponent can be chosen before replacing the compact-side
values of a finite family of weighted errors. -/
theorem WeightedShell.global_at_smaller_weight {μ : Measure (Euc 4)} {u : Euc 4 → ℝ}
    (h : WeightedShell μ u) :
    ∃ b > 0, ∀ a ≤ b, ∃ v : Euc 4 → ℝ, v =ᶠ[L∞] u ∧
      Integrable (fun x => Real.exp (a * ‖x‖) * |v x|) μ := by
  obtain ⟨b, hb, v, hv, hI⟩ := h.exists_global_representative
  exact ⟨b, hb, fun _ ha => ⟨v, hv, integrable_weight_mono hI ha⟩⟩

theorem WeightedShell.congr {μ : Measure (Euc 4)} {u v : Euc 4 → ℝ} (hu : WeightedShell μ u)
    (he : u =ᶠ[L∞] v) : WeightedShell μ v := by
  obtain ⟨b, hb, S, hs⟩ := hu
  obtain ⟨T, hT⟩ := eventually_on_exterior he
  let R := max S T
  have hV : MeasurableSet {x : Euc 4 | R < ‖x‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  refine ⟨b, hb, R, (hs.mono_set (fun _ hx => (le_max_left S T).trans_lt hx)).congr_fun ?_ hV⟩
  intro x hx
  dsimp only
  rw [hT x ((le_max_right S T).trans_lt hx)]

theorem WeightedShell.add {μ : Measure (Euc 4)} {u v : Euc 4 → ℝ}
    (hu : WeightedShell μ u) (hv : WeightedShell μ v)
    (hcont : ∀ᶠ x in L∞, ContinuousAt (fun y => u y + v y) x) :
    WeightedShell μ (fun x => u x + v x) := by
  obtain ⟨b, hb, S, hs⟩ := hu
  obtain ⟨c, hc, T, ht⟩ := hv
  obtain ⟨Q, hQ⟩ := eventually_on_exterior hcont
  let a := min b c
  let R := max (max S T) Q
  let V := {x : Euc 4 | R < ‖x‖}
  have hV : IsOpen V := isOpen_lt continuous_const continuous_norm
  have hU := integrable_weight_mono (hs.mono_set (show V ⊆ _ from fun _ hx =>
    ((le_max_left S T).trans (le_max_left ..)).trans_lt hx)) (min_le_left b c)
  have hW := integrable_weight_mono (ht.mono_set (show V ⊆ _ from fun _ hx =>
    ((le_max_right S T).trans (le_max_left ..)).trans_lt hx)) (min_le_right b c)
  refine ⟨a, lt_min hb hc, R, (hU.add hW).mono' ?_ (.of_forall fun y => ?_)⟩
  · apply ContinuousOn.aestronglyMeasurable _ hV.measurableSet
    intro y hy
    exact (((continuous_const.mul continuous_norm).rexp.continuousAt).mul
      (hQ y ((le_max_right _ _).trans_lt hy)).abs).continuousWithinAt
  · rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))]
    change _ ≤ Real.exp (a * ‖y‖) * |u y| + Real.exp (a * ‖y‖) * |v y|
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (Real.exp_pos _).le

theorem WeightedShell.neg {μ : Measure (Euc 4)} {u : Euc 4 → ℝ} (h : WeightedShell μ u) :
    WeightedShell μ (fun x => -u x) := by
  obtain ⟨b, hb, S, hi⟩ := h
  exact ⟨b, hb, S, by simpa only [abs_neg] using hi⟩

theorem WeightedShell.finsetSum {ι : Type*} (s : Finset ι) (u : ι → Euc 4 → ℝ)
    {μ : Measure (Euc 4)} (hi : ∀ i ∈ s, WeightedShell μ (u i))
    (hs : ∀ i ∈ s, ∀ᶠ x in L∞, ContinuousAt (u i) x) :
    WeightedShell μ (fun x => ∑ i ∈ s, u i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, 0, by simp⟩
  | @insert i s his ih =>
    have h₂ := ih (fun j hj => hi j (Finset.mem_insert_of_mem hj))
      (fun j hj => hs j (Finset.mem_insert_of_mem hj))
    simp only [Finset.sum_insert his]
    apply (hi i (Finset.mem_insert_self ..)).add h₂
    filter_upwards [hs i (Finset.mem_insert_self ..), (Filter.eventually_all_finset s).2
      (fun j hj => hs j (Finset.mem_insert_of_mem hj))] with x hx hy
    exact hx.add (tendsto_finsetSum s hy)

/-- Distributional order-one control from an Euler equation which holds only on
the end, with exponentially integrable forcing and fluxes there. -/
theorem shellDistributionDecay_of_exteriorEuler {n : ℕ} (v : Fin n → Euc 4)
    {u H : Euc 4 → ℝ} {L : Fin n → Euc 4 → ℝ}
    (hH : WeightedShell volume H) (hL : ∀ i, WeightedShell volume (L i))
    (hu : ∀ᶠ x in L∞, ContDiffAt ℝ ∞ u x) (hHc : ∀ᶠ x in L∞, ContinuousAt H x)
    (hLc : ∀ i, ∀ᶠ x in L∞, ContDiffAt ℝ ∞ (L i) x)
    (he : ∀ᶠ x in L∞, fderiv ℝ u x x = H x + ∑ i, fderiv ℝ (L i) x (v i))
    (hlim : Tendsto u L∞ (𝓝 0)) : ShellDistributionDecay volume norm u 1 := by
  classical
  obtain ⟨b₀, hb₀, H'⟩ := hH.global_at_smaller_weight
  choose b hb L' using fun i => (hL i).global_at_smaller_weight
  have hcommon (s : Finset (Fin n)) : ∃ a > 0, a ≤ b₀ ∧ ∀ i ∈ s, a ≤ b i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨b₀, hb₀, le_rfl, by simp⟩
    | @insert i s _ ih =>
      obtain ⟨a, ha, ha₀, hh⟩ := ih
      exact ⟨min a (b i), lt_min ha (hb i), (min_le_left ..).trans ha₀, fun j hj =>
        (Finset.mem_insert.mp hj).elim (fun hj' => hj' ▸ min_le_right ..)
          (fun hj' => (min_le_left ..).trans (hh j hj'))⟩
  obtain ⟨a, ha, hab₀, hab⟩ := hcommon Finset.univ
  obtain ⟨F, hF, hiF⟩ := H' a hab₀
  choose Q hQ hiQ using fun i => L' i a (hab i (Finset.mem_univ _))
  have hf' := eventually_nhds_of_exterior hF
  have hq' : ∀ᶠ x in L∞, ∀ i : Fin n, Q i =ᶠ[𝓝 x] L i :=
    Filter.eventually_all.mpr fun i => eventually_nhds_of_exterior (hQ i)
  have hgt := eventually_on_exterior (hu.and (hHc.and (he.and (hf'.and
    (hq'.and (Filter.eventually_all.mpr hLc))))))
  obtain ⟨S, hS⟩ := hgt
  apply shellDistributionDecay_of_euler_divergence v ha hiF hiQ (S := S)
    (fun y hy => (hS y hy).1) _ _ _ hlim
  · intro y hy
    obtain ⟨_, hfc, _, hf, _⟩ := hS y hy
    exact hfc.congr_of_eventuallyEq hf
  · intro i y hy
    obtain ⟨_, _, _, _, hq, hc⟩ := hS y hy
    exact (hc i).congr_of_eventuallyEq (hq i)
  · intro y hy
    obtain ⟨_, _, hh, hf, hq, _⟩ := hS y hy
    rw [hf.self_of_nhds]
    exact hh.trans (congrArg (H y + ·) (Finset.sum_congr rfl fun i _ =>
      congrArg (fun P : Euc 4 →L[ℝ] ℝ => P (v i)) (hq i).fderiv_eq.symm))

end BryantBlueprint

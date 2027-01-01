/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueJointSmooth

/-! # The static transition from a regular chart of `R` to an atlas member

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31, journal
9.21), proof l.6018–6186, and Claim 9.12.1.

`lrgl_static_transition`: near a point `c(y₀, σ₀)` of `W_K` with `σ₀` interior to the times of a
regular chart `c` of `R`, the transition from `c` to the lift `K'` of the limit chart `K.lim` is
`(y, σ) ↦ (χ y, σ)` for one smooth local diffeomorphism `χ` on a neighbourhood `U` of `y₀` and all
times `σ` of an open interval `O ∋ σ₀`, and `χ` pulls `K.lim.metric σ` back to `c.metric σ` at
every `σ ∈ O`.

*Proof.* `R` is `H`-concentrated, so its slice transitions are time independent
(`IsHConcentrated.transitionsTimeIndependent`); the transition at `σ₀` is a smooth local
diffeomorphism (`RegularChart.exists_sliceTransition_isometry`), and at each `σ ∈ O` it agrees
near `y` with the isometric slice transition at time `σ` (injectivity of `K'.toSpaceTime`), as in
`RegularChart.compatible_toRegularPartChart_of_transitionsTimeIndependent`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The static transition to an atlas member.** Near `c(y₀, σ₀) ∈ W_K`, `σ₀` interior to the
times of `c`, the chart `c` of `R` is `(y, σ) ↦ K'(χ y, σ)` for a smooth local diffeomorphism `χ`
on `U ∋ y₀` and all `σ` in an open `O ∋ σ₀` of common window times, and `χ` is an isometry from
`c.metric σ` to `K.lim.metric σ` for every `σ ∈ O`. -/
theorem lrgl_static_transition [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) {a : ℝ} {M : ℕ} {τ : ℕ → ℕ}
    (K : ConvergenceChart (fun o => limitRowWindow Z φ R M a (o.map τ))
      ((limitRowWindowCorrespondence Z φ R C M a).reindex (Option.map τ)) (∅ ∩ Ioo a 0))
    (c : R.flow.RegularChart) {y₀ : c.Carrier} {σ₀ : ℝ} (hσint : σ₀ ∈ interior c.times)
    (hx : ∀ h : σ₀ ∈ c.times, c.toSpaceTime (y₀, ⟨σ₀, h⟩) ∈ lrglChartDom K) :
    c.dim = K.lim.dim ∧ ∃ (χ : c.Carrier → K.lim.Carrier) (U : Set c.Carrier) (O : Set ℝ),
      IsOpen U ∧ y₀ ∈ U ∧ IsOpen O ∧ σ₀ ∈ O ∧ O ⊆ c.times ∧ O ⊆ K.lim.times ∧
      O ⊆ Ioo a 0 ∧ IsLocalDiffeomorphOn (𝓡 c.dim) (𝓡 K.lim.dim) ∞ χ U ∧
      (∀ y ∈ U, ∀ σ ∈ O, ∀ (h1 : σ ∈ c.times) (h2 : σ ∈ K.lim.times),
        (R.flow.restrictSpaceTimeEquiv inter_subset_right
          (K.lim.toSpaceTime (χ y, ⟨σ, h2⟩))).val = c.toSpaceTime (y, ⟨σ, h1⟩)) ∧
      ∀ y ∈ U, ∀ σ ∈ O, ∀ v w : TangentSpace (𝓡 c.dim) y,
        (K.lim.metric σ).inner (χ y) (mfderiv (𝓡 c.dim) (𝓡 K.lim.dim) χ y v)
          (mfderiv (𝓡 c.dim) (𝓡 K.lim.dim) χ y w) = (c.metric σ).inner y v w := by
  have hR : R.times = Iic 0 := hZ.2.1
  have hmem : ∀ r : ℝ, r ≤ 0 → r ∈ R.times := fun r h => by rw [hR]; exact h
  have hopen : IsOpen (Subtype.val ⁻¹' ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times) :
      Set R.times) := by
    have he : (Subtype.val ⁻¹' ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times) : Set R.times) =
        {t : R.times | a < (t : ℝ)} ∩ {t : R.times | (t : ℝ) < 0} := by
      ext t
      exact ⟨fun h => ⟨h.1.2.1, h.1.2.2⟩,
        fun h => ⟨⟨(show (t : ℝ) < 0 from h.2).le, h.1, h.2⟩, t.2⟩⟩
    rw [he]
    exact (isOpen_lt continuous_const continuous_subtype_val).inter
      (isOpen_lt continuous_subtype_val continuous_const)
  have hJc : ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times).OrdConnected :=
    (ordConnected_Iic.inter ordConnected_Ioo).inter (by rw [hR]; exact ordConnected_Iic)
  have hleft : ∀ t : ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times : Set ℝ),
      IsLeftAccumulationTime ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times) t := by
    intro t
    have h1 : a < (t : ℝ) := t.2.1.2.1
    have h2 : (t : ℝ) < 0 := t.2.1.2.2
    refine isLeftAccumulationTime_of_ordConnected hJc t ⟨⟨(a + t) / 2, ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩, ?_⟩
    · exact show (a + t) / 2 ≤ 0 by linarith
    · linarith
    · linarith
    · exact hmem _ (by linarith)
    · exact show (a + t) / 2 < (t : ℝ) by linarith
  let K' : R.flow.RegularChart :=
    RegularChart.liftTimeRestrictionOfLeftAccumulation (F := R.flow)
      (hJI := inter_subset_right) K.lim hopen hleft
  have hH : R.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)) :=
    (hZ.2.2.2.1 (Iic 0) Subset.rfl).concentrated
  have hσ₀ : σ₀ ∈ c.times := interior_subset hσint
  obtain ⟨hsw, p₀, hp₀⟩ := hx hσ₀
  have hp₀s : ((p₀.2 : K.lim.times) : ℝ) = σ₀ := congrArg (fun w => (w.time : ℝ)) hp₀
  have htK : σ₀ ∈ K.lim.times := hp₀s ▸ p₀.2.2
  have hK'0 : K'.toSpaceTime (p₀.1, ⟨σ₀, htK⟩) = c.toSpaceTime (y₀, ⟨σ₀, hσ₀⟩) := by
    have hq : (p₀.1, (⟨σ₀, htK⟩ : K.lim.times)) = p₀ := Prod.ext rfl (Subtype.ext hp₀s.symm)
    change (R.flow.restrictSpaceTimeEquiv inter_subset_right
      (K.lim.toSpaceTime (p₀.1, ⟨σ₀, htK⟩))).val = _
    rw [hq, hp₀]
    rfl
  have hσneg : σ₀ < 0 := hsw.2
  have hIic : R.times ∈ 𝓝 σ₀ := by rw [hR]; exact Iic_mem_nhds hσneg
  have hK'w : K'.times ∈ 𝓝[R.times] σ₀ :=
    limitRowChartTimesNhd Y Z hlim φ R C hZ K' σ₀ htK hσneg ⟨p₀.1⟩
  have hKn : K.lim.times ∈ 𝓝 σ₀ := by
    rw [nhdsWithin_eq_nhds.2 hIic] at hK'w
    exact hK'w
  have hcn : c.times ∈ 𝓝 σ₀ := mem_interior_iff_mem_nhds.1 hσint
  obtain ⟨χ, U₁, hU₁, J, hJ, hχ⟩ := hH.transitionsTimeIndependent c K' y₀ p₀.1 σ₀
    ⟨hσ₀, mem_nhdsWithin_of_mem_nhds hcn⟩ ⟨htK, mem_nhdsWithin_of_mem_nhds hKn⟩ hK'0.symm
  obtain ⟨hdim, χ', U', hU', hy₀U', -, hχ', hχ'd, -⟩ :=
    RegularChart.exists_sliceTransition_isometry c K' hσ₀ htK hK'0.symm
  have hJ0 : {s : ℝ | s ∈ R.times → s ∈ J} ∈ 𝓝 σ₀ := by
    rw [mem_nhdsWithin_iff_eventually] at hJ
    exact hJ
  set O : Set ℝ := interior ({s : ℝ | s ∈ R.times → s ∈ J} ∩ c.times ∩ K.lim.times ∩ Ioo a 0)
    with hOdef
  have hσO : σ₀ ∈ O := mem_interior_iff_mem_nhds.2
    (inter_mem (inter_mem (inter_mem hJ0 hcn) hKn) (isOpen_Ioo.mem_nhds hsw))
  have hOsub : O ⊆ {s : ℝ | s ∈ R.times → s ∈ J} ∩ c.times ∩ K.lim.times ∩ Ioo a 0 :=
    interior_subset
  set U : Set c.Carrier := interior U₁ ∩ U' with hUdef
  have hUo : IsOpen U := isOpen_interior.inter hU'
  have hy₀U : y₀ ∈ U := ⟨mem_interior_iff_mem_nhds.2 hU₁, hy₀U'⟩
  have hUsub : U ⊆ U₁ ∩ U' := fun y hy => ⟨interior_subset hy.1, hy.2⟩
  -- the transition at `σ₀` agrees with the time-independent one
  have hagree : ∀ y ∈ U, χ y = χ' y := by
    intro y hy
    have h0 := hχ y (hUsub hy).1 σ₀ hσ₀ htK (mem_of_mem_nhds hJ0 (c.times_subset hσ₀))
    exact congrArg Prod.fst (K'.injective_toSpaceTime (h0.symm.trans (hχ' y (hUsub hy).2)))
  have hform : ∀ y ∈ U, ∀ σ ∈ O, ∀ (h1 : σ ∈ c.times) (h2 : σ ∈ K.lim.times),
      c.toSpaceTime (y, ⟨σ, h1⟩) = K'.toSpaceTime (χ' y, ⟨σ, h2⟩) := by
    intro y hy σ hσ h1 h2
    rw [← hagree y hy]
    exact hχ y (hUsub hy).1 σ h1 h2 ((hOsub hσ).1.1.1 (c.times_subset h1))
  refine ⟨hdim, χ', U, O, hUo, hy₀U, isOpen_interior, hσO, fun s hs => (hOsub hs).1.1.2,
    fun s hs => (hOsub hs).1.2, fun s hs => (hOsub hs).2,
    fun y => hχ'd ⟨y.1, (hUsub y.2).2⟩, fun y hy σ hσ h1 h2 => (hform y hy σ hσ h1 h2).symm, ?_⟩
  intro y hy σ hσ v w
  have h1 : σ ∈ c.times := (hOsub hσ).1.1.2
  have h2 : σ ∈ K.lim.times := (hOsub hσ).1.2
  obtain ⟨-, χs, Us, hUs, hyUs, hχsy, hχs, -, hisos⟩ :=
    RegularChart.exists_sliceTransition_isometry c K' h1 h2 (hform y hy σ hσ h1 h2)
  have hev : χ' =ᶠ[𝓝 y] χs := by
    filter_upwards [hUo.mem_nhds hy, hUs.mem_nhds hyUs] with b hbU hbUs
    have h := (hform b hbU σ hσ h1 h2).symm.trans (hχs b hbUs)
    exact congrArg Prod.fst (K'.injective_toSpaceTime h)
  have hmv : mfderiv (𝓡 c.dim) (𝓡 K'.dim) χ' y v = mfderiv (𝓡 c.dim) (𝓡 K'.dim) χs y v := by
    rw [hev.mfderiv_eq]
    rfl
  have hmw : mfderiv (𝓡 c.dim) (𝓡 K'.dim) χ' y w = mfderiv (𝓡 c.dim) (𝓡 K'.dim) χs y w := by
    rw [hev.mfderiv_eq]
    rfl
  have h := hisos y hyUs v w
  rw [hχsy] at h
  change (K'.metric σ).inner (χ' y) (mfderiv (𝓡 c.dim) (𝓡 K'.dim) χ' y v)
    (mfderiv (𝓡 c.dim) (𝓡 K'.dim) χ' y w) = _
  rw [hmv, hmw]
  exact h

end RicciFlow.Bamler.Structure

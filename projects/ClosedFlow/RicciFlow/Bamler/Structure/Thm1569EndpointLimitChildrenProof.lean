/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569EndpointLimitProof
import RicciFlow.Bamler.Structure.Thm1569SlabRadiusFlowLineEntryProof
import RicciFlow.Bamler.Structure.Thm1569ContinuationProof
import RicciFlow.Bamler.Structure.Thm1560LimitRadiusProof
import RicciFlow.Bamler.Structure.Thm1560SmallScaleNashUnguardedProof

/-! # Theorem 15.69, `hEnd`: the left and right endpoint children, over named children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69 (TeX l.5581), proof
paragraph "Next, suppose that `Δ ≥ 3`" (l.5722–5725) with Claim 15.65 (l.5512–5523).

The children `Thm1569EndpointLimitLeftStatement'` (E-L) and `Thm1569EndpointLimitRightStatement'`
(E-R) of `Thm1569EndpointLimitProof.lean` are proved here over:

* (EL-rad) `Thm1569SlabRadiusNashFloorStatement'` (new): Theorem 15.45(b) for the slab radius
  `r̃` on the limit, `𝒩_z(r²) ≥ -ε₀ ⇒ r̃(z) ≥ ε₀ r`.
* (FL-ab) `Thm1569SlabRadiusBackwardExistenceStatement'` (existing, J599/J609; reduced to (r1c)):
  flow lines of `∂_𝔱 - ∇f` exist backward for a uniform time where `r̃ ≥ r` and `f ≤ F₀`.
* (ER-fwd) `Thm1569SlabRadiusForwardExistenceStatement'` (new): the forward twin of (FL-ab).
  It carries the forward (`T*`) half of `Lem_tdrrm` (g) and the no-early-death argument
  (l.5515–5519); (E-R) needs it, (E-L) does not.

## Glue (proved here)

Take `r̃` from the proved selection `thm1560_exists_slabWindowRadius`, `ε₀` from (EL-rad) and
`a` from the entropy floor at `ε₀`. For `σ ∈ J` away from `0`, `r := √(a|σ|)` gives
`r̃(γ σ) ≥ ε₀ √(a|σ|) ≥ ε₀ ρ > 0`. `f` is constant along `γ` (CT-F, proved
`thm1569FlowLinePotentialConst'`). (FL-ab) (resp. (ER-fwd)) at a time `t ∈ J` within `δ` of
`σ*` gives a flow line `η` through `γ t` on an open interval containing `σ*`; it agrees with `γ`
on `J ∩ dom η` (uniqueness, proved `thm1569_flowLine_eqOn`) and is continuous at `σ*`
(`thm1569IsFlowLine_continuousAt`), so `γ σ → η σ* ∈ ℛ`, `𝔱(η σ*) = σ*`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The children -/

variable (E) in
/-- **Child (EL-rad): Theorem 15.45(b) for the slab radius on the limit** (Bamler III,
`Thm_NN_in_limit` (b), l.5245–5256, with the remark l.5259: the null condition holds at
`Δ ≥ 3`). For every slab radius `r̃` selected along `φ ∘ ψ` (`Thm1560IsSlabWindowRadius`) there
is `ε₀ > 0` such that every point `z` at a negative time with `𝒩_z(r²) ≥ -ε₀` has
`r̃(z) ≥ ε₀ r`.

*Why true.* Take `ε₀` of 15.45(b)' (the binder, proved as `thm1545b'`). Work in a far-tail window
`(a, 0)`, `a < 𝔱(z) - r²` (`IsLimitRowSlabLimit.exists_setting_restrict`) of `(φ ∘ ψ,
thm1528SubseqCorrespondence)`, with the rows `limitRowWindowNashSupportRow'` (pole time `0`).
`SelbrWindowConv` (the second clause of `Thm1560IsSlabWindowRadius`) is exactly the radius
hypothesis of 15.45(b)' for `R := r̃ ∘ restrictSpaceTimeEquiv` (as in
`thm1560WindowRadius_of_children`). The null condition is `thm1560WindowNull_three` (proved;
`CSR(n, Δ) ⇒ CSR(n, 3)` by `CanonicalSplittingRegularity.mono_delta`), and `𝒩_z(r²)` is the same
in the window (`limitPointedNashRestrict`). No `(g)`-type statement, no `T*`. Est. 100–160 lines
(cf. step 2 of `thm1560LocalSurvival_of_children`). -/
def Thm1569SlabRadiusNashFloorStatement' (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Thm1545bStatement'.{u} E → Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (ψ : ℕ → ℕ) (Rad : R.flow.SpaceTime → ℝ≥0∞), Thm1560IsSlabWindowRadius Z φ R C ψ Rad →
        ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ z : R.flow.SpaceTime, (z.time : ℝ) < 0 → ∀ r : ℝ, 0 < r →
          -ε₀ ≤ limitPointedNash R.flow n z (r ^ 2) → ENNReal.ofReal (ε₀ * r) ≤ Rad z

variable (E) in
/-- **Child (ER-fwd): uniform forward existence of flow lines of `∂_𝔱 - ∇f` where `r̃ ≥ r`**
(Bamler III, l.5725 with Claim 15.65, l.5512–5523, and l.5515–5519). The forward twin of (FL-ab)
`Thm1569SlabRadiusBackwardExistenceStatement'`: for every `r > 0`, window `a ≤ 𝔱 ≤ b < 0` and
level `F₀` there is `δ > 0` such that through every regular `z` with `a ≤ 𝔱(z) ≤ b`,
`r̃(z) ≥ r` and `f(z) ≤ F₀` passes a flow line of `∂_𝔱 - ∇f` on
`(𝔱(z) - ε, 𝔱(z) + δ) ⊆ (-∞, 0)` for some `ε > 0`.

*Why true.* The proved `thm1560SlabRadiusFiniteUnscathed` (Thm1560RowGeometryClosed.lean:28)
gives, for `r' < r̃(z)`, `T ∈ (0, r'²]` with `P°(z; r', -r'², T)` unscathed and, if `T < r'²`
and `𝔱(z) + T < 0`, the death of every worldline of `P°` at `𝔱(z) + T`. The death is ruled out
by (15.71) (`Thm1569KernelIdentity`: the dilation `τ∂_𝔱 - τ∇f` transports `K(x''; ·)`) and the
strong maximum principle (`regularPartHeatKernel_pos`), as in l.5515–5519 and
`Thm1560NoEarlyDeathStatement`; so `T ≥ min(r'², -b)`. On the forward part the curvature bound of
(FL-a)/(r1c) and `τ|∇f|² ≤ f - W` (`thm1569PotentialGradientSqBound'`, `f ≤ F₀` along flow
lines by CT-F, `τ ≥ -b`) bound the speed, and the proved `chartGradientFlowUniform` gives `δ`.
**This child uses FORWARD SURVIVAL**: the `T*` part of `Lem_tdrrm` (g) (here from the proved
hypothesis-free `thm1560SlabRadiusFiniteUnscathed`, with its death clause) plus no-early-death;
(E-R) cannot avoid it, since backward neighbourhoods of `γ σ`, `σ < σ*`, never reach time `σ*`.
Est. 300–450 lines; split first (no-early-death for `∂_𝔱 - ∇f`; forward chart bound; ODE). -/
def Thm1569SlabRadiusForwardExistenceStatement' (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow n x₀ → Thm1569ScalarEq R.flow n x₀ W →
        Thm1569KernelIdentity R.flow n x₀ →
        ∀ (ψ : ℕ → ℕ) (Rad : R.flow.SpaceTime → ℝ≥0∞), Thm1560IsSlabWindowRadius Z φ R C ψ Rad →
          ∀ r : ℝ, 0 < r → ∀ a b F₀ : ℝ, b < 0 → ∃ δ : ℝ, 0 < δ ∧
            ∀ z ∈ R.flow.regularPart, a ≤ (z.time : ℝ) → (z.time : ℝ) ≤ b →
              ENNReal.ofReal r ≤ Rad z → thm1569Potential R.flow n x₀ z ≤ F₀ →
              ∃ ε : ℝ, 0 < ε ∧ ∃ η : ℝ → R.flow.SpaceTime, η z.time = z ∧
                Ioo ((z.time : ℝ) - ε) (z.time + δ) ⊆ Iio 0 ∧
                Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) η
                  (Ioo ((z.time : ℝ) - ε) (z.time + δ))

/-! ## Glue -/

/-- **Limit at an endpoint from a flow line through it.** If `η` is a flow line on an open
interval `K ∋ σ*` (`σ* < 0`) agreeing with `γ` on `J ∩ K`, then `γ σ → η σ*` as `σ → σ*` in `J`. -/
theorem thm1569_tendsto_of_flowLine_eqOn {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (hT : R.times = Iic 0) {f : R.flow.SpaceTime → ℝ} {γ η : ℝ → R.flow.SpaceTime}
    {J K : Set ℝ} (hK : IsOpen K) (hη : Thm1569IsFlowLine R.flow f η K) {σs : ℝ} (hσK : σs ∈ K)
    (hneg : σs < 0) (hJK : EqOn γ η (J ∩ K)) : Tendsto γ (𝓝[J] σs) (𝓝 (η σs)) := by
  have hcont : ContinuousAt η σs := thm1569IsFlowLine_continuousAt hT hη hσK hneg
  refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hK.mem_nhds hσK)] with σ hσJ hσK'
  exact (hJK ⟨hσJ, hσK'⟩).symm

/-- **(E-L) over (EL-rad) and (FL-ab)**: the left endpoint limit. -/
theorem thm1569EndpointLimitLeft'_of_children {n Δ : ℕ}
    (hrad : Thm1569SlabRadiusNashFloorStatement'.{u} E n Δ)
    (hB : Thm1569SlabRadiusBackwardExistenceStatement'.{u} E n Δ) :
    Thm1569EndpointLimitLeftStatement'.{u} E n Δ := by
  intro _ h1545 hn hCS h3 Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc hK J γ hJo hJc hJs hfl
    hfloor σs hcl hneg hside
  have hT : R.times = Iic 0 := hZ.2.1
  have hI' : R.times.OrdConnected := by rw [hT]; exact ordConnected_Iic
  have hIn' : R.times.Nontrivial := by
    rw [hT]; exact ⟨-1, mem_Iic.2 (by norm_num), 0, mem_Iic.2 le_rfl, by norm_num⟩
  have hcompat' : ∀ c₁ c₂ : R.flow.RegularChart,
      c₁.toRegularPartChart.Compatible c₂.toRegularPartChart :=
    RegularChart.compatible_toRegularPartChart_of_transitionsTimeIndependent
      (transitionsTimeIndependent_of_isHConcentrated
        RicciFlow.Analysis.Heat.localInitialRegularity
        (hZ.2.2.2.1 (Iic 0) subset_rfl).concentrated)
  obtain ⟨ψ, Rad, hRad⟩ := thm1560_exists_slabWindowRadius hlim hZ
  obtain ⟨ε₀, hε₀, hR⟩ := hrad h1545 hn hCS h3 Y Z hlim φ R C hZ ψ Rad hRad
  obtain ⟨a, ha, hNa⟩ := hfloor ε₀ hε₀
  obtain ⟨σ₁, hσ₁J, hσ₁d⟩ := Metric.mem_closure_iff.1 hcl (-σs / 2) (by linarith)
  rw [Real.dist_eq] at hσ₁d
  have hσ₁s : σs < σ₁ := hside σ₁ hσ₁J
  have hσ₁b : σ₁ < σs / 2 := by linarith [(abs_sub_lt_iff.1 hσ₁d).2]
  have hσ₁0 : σ₁ < 0 := hJs hσ₁J
  set f := thm1569Potential R.flow n x₀ with hf
  set ρ : ℝ := Real.sqrt (a * -σ₁) with hρ
  have hρ0 : 0 < ρ := Real.sqrt_pos.2 (mul_pos ha (by linarith))
  have hRγ : ∀ t ∈ J, t ≤ σ₁ → ENNReal.ofReal (ε₀ * ρ) ≤ Rad (γ t) := by
    intro t ht htσ
    obtain ⟨hγt, -, -⟩ := hfl t ht
    have hat : 0 < a * -t := mul_pos ha (by linarith)
    have hρr : ρ ≤ Real.sqrt (a * -t) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith) ha.le)
    have h := hR (γ t) (by rw [hγt]; exact hJs ht) _ (Real.sqrt_pos.2 hat)
      (by rw [Real.sq_sqrt hat.le]; exact hNa t ht)
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hρr hε₀.le)).trans h
  have hconst : ∀ t ∈ J, t ≤ σ₁ → f (γ t) = f (γ σ₁) := fun t ht htσ =>
    thm1569FlowLinePotentialConst' hn hCS h3 Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc hK J
      γ hJo hJs hfl t σ₁ htσ (hJc.out ht hσ₁J)
  obtain ⟨δ, hδ, hex⟩ := hB hn hCS h3 Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc hK hI' hIn'
    hcompat' ψ Rad hRad (ε₀ * ρ) (mul_pos hε₀ hρ0) σs σ₁ (f (γ σ₁)) hσ₁0
  obtain ⟨t, htJ, htd⟩ :=
    Metric.mem_closure_iff.1 hcl (min δ (σ₁ - σs)) (lt_min hδ (by linarith))
  rw [Real.dist_eq] at htd
  have hts : σs < t := hside t htJ
  have htd' := (abs_sub_lt_iff.1 htd).2
  have htδ : t - σs < δ := htd'.trans_le (min_le_left _ _)
  have htσ₁ : t < σ₁ := by linarith [min_le_right δ (σ₁ - σs)]
  obtain ⟨hγt, hγreg, -⟩ := hfl t htJ
  obtain ⟨ε, hε, η, hη0, -, hη⟩ := hex (γ t) hγreg (by rw [hγt]; exact hts.le)
    (by rw [hγt]; exact htσ₁.le) (hRγ t htJ htσ₁.le) (le_of_eq (hconst t htJ htσ₁.le))
  rw [hγt] at hη0 hη
  have htK : t ∈ Ioo (t - δ) (t + ε) := ⟨by linarith, by linarith⟩
  have hσsK : σs ∈ Ioo (t - δ) (t + ε) := ⟨by linarith, by linarith⟩
  have hJK : EqOn γ η (J ∩ Ioo (t - δ) (t + ε)) :=
    thm1569_flowLine_eqOn hT hx₀ (hJo.inter isOpen_Ioo) (inter_subset_left.trans hJs)
      (hfl.mono inter_subset_left) (hη.mono inter_subset_right)
      (hJc.inter ordConnected_Ioo).isPreconnected subset_rfl ⟨htJ, htK⟩ hη0.symm
  obtain ⟨hηt, hηreg, -⟩ := hη σs hσsK
  exact ⟨η σs, hηreg, hηt,
    thm1569_tendsto_of_flowLine_eqOn hT isOpen_Ioo hη hσsK hneg hJK⟩

/-- **(E-R) over (EL-rad) and (ER-fwd)**: the right endpoint limit. -/
theorem thm1569EndpointLimitRight'_of_children {n Δ : ℕ}
    (hrad : Thm1569SlabRadiusNashFloorStatement'.{u} E n Δ)
    (hF : Thm1569SlabRadiusForwardExistenceStatement'.{u} E n Δ) :
    Thm1569EndpointLimitRightStatement'.{u} E n Δ := by
  intro _ h1545 hn hCS h3 Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc hK J γ hJo hJc hJs hfl
    hfloor σs hcl hneg hside
  have hT : R.times = Iic 0 := hZ.2.1
  obtain ⟨ψ, Rad, hRad⟩ := thm1560_exists_slabWindowRadius hlim hZ
  obtain ⟨ε₀, hε₀, hR⟩ := hrad h1545 hn hCS h3 Y Z hlim φ R C hZ ψ Rad hRad
  obtain ⟨a, ha, hNa⟩ := hfloor ε₀ hε₀
  obtain ⟨σ₁, hσ₁J, -⟩ := Metric.mem_closure_iff.1 hcl 1 one_pos
  have hσ₁s : σ₁ < σs := hside σ₁ hσ₁J
  set f := thm1569Potential R.flow n x₀ with hf
  set ρ : ℝ := Real.sqrt (a * -σs) with hρ
  have hρ0 : 0 < ρ := Real.sqrt_pos.2 (mul_pos ha (by linarith))
  have hRγ : ∀ t ∈ J, ENNReal.ofReal (ε₀ * ρ) ≤ Rad (γ t) := by
    intro t ht
    obtain ⟨hγt, -, -⟩ := hfl t ht
    have htσ : t < σs := hside t ht
    have hat : 0 < a * -t := mul_pos ha (by linarith)
    have hρr : ρ ≤ Real.sqrt (a * -t) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith) ha.le)
    have h := hR (γ t) (by rw [hγt]; exact hJs ht) _ (Real.sqrt_pos.2 hat)
      (by rw [Real.sq_sqrt hat.le]; exact hNa t ht)
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hρr hε₀.le)).trans h
  have hconst : ∀ t ∈ J, σ₁ ≤ t → f (γ t) = f (γ σ₁) := fun t ht htσ =>
    (thm1569FlowLinePotentialConst' hn hCS h3 Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc hK J
      γ hJo hJs hfl σ₁ t htσ (hJc.out hσ₁J ht)).symm
  obtain ⟨δ, hδ, hex⟩ := hF hn hCS h3 Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc hK ψ Rad hRad
    (ε₀ * ρ) (mul_pos hε₀ hρ0) σ₁ σs (f (γ σ₁)) hneg
  obtain ⟨t, htJ, htd⟩ :=
    Metric.mem_closure_iff.1 hcl (min δ (σs - σ₁)) (lt_min hδ (by linarith))
  rw [Real.dist_eq] at htd
  have hts : t < σs := hside t htJ
  have htd' := (abs_sub_lt_iff.1 htd).1
  have htδ : σs - t < δ := htd'.trans_le (min_le_left _ _)
  have htσ₁ : σ₁ < t := by linarith [min_le_right δ (σs - σ₁)]
  obtain ⟨hγt, hγreg, -⟩ := hfl t htJ
  obtain ⟨ε, hε, η, hη0, -, hη⟩ := hex (γ t) hγreg (by rw [hγt]; exact htσ₁.le)
    (by rw [hγt]; exact hts.le) (hRγ t htJ) (le_of_eq (hconst t htJ htσ₁.le))
  rw [hγt] at hη0 hη
  have htK : t ∈ Ioo (t - ε) (t + δ) := ⟨by linarith, by linarith⟩
  have hσsK : σs ∈ Ioo (t - ε) (t + δ) := ⟨by linarith, by linarith⟩
  have hJK : EqOn γ η (J ∩ Ioo (t - ε) (t + δ)) :=
    thm1569_flowLine_eqOn hT hx₀ (hJo.inter isOpen_Ioo) (inter_subset_left.trans hJs)
      (hfl.mono inter_subset_left) (hη.mono inter_subset_right)
      (hJc.inter ordConnected_Ioo).isPreconnected subset_rfl ⟨htJ, htK⟩ hη0.symm
  obtain ⟨hηt, hηreg, -⟩ := hη σs hσsK
  exact ⟨η σs, hηreg, hηt,
    thm1569_tendsto_of_flowLine_eqOn hT isOpen_Ioo hη hσsK hneg hJK⟩

/-- **`hEnd` (`Thm1569EndpointLimitStatement'`) over (EL-rad), (FL-ab) and (ER-fwd)**, with
Theorem 15.45(c) on the limit discharged by the proved `thm1560SmallScaleNash_unguarded`. -/
theorem thm1569EndpointLimit'_of_radiusFloor {n Δ : ℕ}
    (hrad : Thm1569SlabRadiusNashFloorStatement'.{u} E n Δ)
    (hB : Thm1569SlabRadiusBackwardExistenceStatement'.{u} E n Δ)
    (hF : Thm1569SlabRadiusForwardExistenceStatement'.{u} E n Δ) :
    Thm1569EndpointLimitStatement'.{u} E n Δ :=
  thm1569EndpointLimit'_of_children thm1560SmallScaleNash_unguarded
    (thm1569EndpointLimitLeft'_of_children hrad hB)
    (thm1569EndpointLimitRight'_of_children hrad hF)

end RicciFlow.Bamler.Structure

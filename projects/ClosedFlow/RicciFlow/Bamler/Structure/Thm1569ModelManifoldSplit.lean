/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569StructureSplit
import RicciFlow.Bamler.Structure.Thm1569SurvivorMeasureTransportSplit
import RicciFlow.Bamler.Structure.Thm1528DimensionBound
import RicciFlow.Bamler.MetricFlow.SliceEDistComparison
import RicciFlow.Bamler.Spacetime.TimeIndependenceHConcentrated
import RicciFlow.Analysis.Heat.InitialRegularityDischarge

/-! # Theorem 15.69, `Δ ≥ 4`: the manifold clause over 15.28(c) and the flow map (J749)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69, structure clause
l.5594–5598 (`ℛ = M∞ × (-T∞, 0)`, `g_t = |t| g∞`), proof l.5730–5732.

Child (4) of `thm1569Structure_of_children` (`Thm1569StructureSplit.lean`),
`Thm1569ModelManifoldStatement`, is closed here in `thm1569ModelManifold_of_children` over

* `Thm1528LengthMetricStatement` (Theorem 15.28(c), `d_{g_t} = d_t` on `ℛ_t`), an explicit binder;
* `Thm1569FlowMapSmoothStatement` (FM-s): a map `Φ : ℛ_t → ℛ_s` (`t, s < 0`) along flow lines of
  `∂_𝔱 - ∇f` is smooth for the slice-manifold structures;
* `Thm1569FlowMapMetricStatement` (FM-g): such a smooth `Φ` satisfies `Φ^* g_s = (s/t) g_t`
  ((15.70): `L_{∂_𝔱 - ∇f} g = -2Ric - 2∇²f = -g/τ`).

## The construction (proved here)

`M∞ = SliceManifold R.flow (-1) n` (the regular slice `ℛ_{-1}` with its smooth structure from the
regular charts), `g∞ = SliceManifold.metric R.flow (-1) n` (`= g_{-1}`), `ι = φ_{-1} ∘ toSlice`.

* `range ι = U`: by the regular-part clause, and since every regular point at a time `t < 0` lies
  in `SliceManifold R.flow t n` (`thm1569_exists_sliceManifold_toSlice`: its chart has `t` in
  `openTimes` by Definition 9.11 and dimension `dim E = n` by `thm1569_regularChart_dim_eq`).
* distances: `d_{g∞} = sliceEDist` (`SliceManifold.sliceEDist_eq_riemannianEDistOf`, with chart
  compatibility of the limit from H-concentration) `= d_{-1}` (15.28(c)) `= d_X ∘ ι`
  (`solitonScale (-1) = 1`).
* chart clause: `β = Φ ∘ ι_c` with `Φ z := toSlice⁻¹ (φ_{-1}⁻¹ φ_t z)`, which follows the flow lines
  of the flow-line clause; then FM-s, FM-g, the chain rule and `ι_c^* g_t = g'_{c,t}`
  (`RegularChart.inner_sliceMetric_toSliceManifold`).

## Check of the children (Gaussian test)

`ℝⁿ`, `f = |x|²/4τ`, `∇f = x/2τ`: flow lines of `∂_𝔱 - ∇f` are `x(σ) = |σ|^{1/2} y`, so
`Φ_{t→s}(x) = (s/t)^{1/2} x`, smooth, and `Φ^* g_s = (s/t) g_t` (`g` static). At `s = -1` this is
`g_t = -t · Φ^* g_{-1}`, the frozen chart clause.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `Φ : ℛ_t → ℛ_s` follows the flow lines of `∂_𝔱 - ∇f`: every `z` and `Φ z` lie on one flow
line (`Thm1569IsFlowLine`) defined at all negative times. -/
def Thm1569FlowMapLines (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (n : ℕ) (x₀ : R.flow.SpaceTime)
    (t s : ℝ) (Φ : SliceManifold R.flow t n → SliceManifold R.flow s n) : Prop :=
  ∀ z : SliceManifold R.flow t n, ∃ γ : ℝ → R.flow.SpaceTime,
    γ t = ((z : R.flow.regularPart) : R.flow.SpaceTime) ∧
    γ s = ((Φ z : R.flow.regularPart) : R.flow.SpaceTime) ∧
    Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) γ (thm1569Neg R).times

/-! ## The children -/

variable (E) in
/-- **(FM-s) The flow map between regular slices is smooth** (TeX l.5730, "the flow of
`τ∂_𝔱 - τ∇f` is a dilation on `ℛ`"). In the setting of `Thm1569ModelManifoldStatement`, for
`t, s < 0`, a map `Φ : ℛ_t → ℛ_s` (slice manifolds of dimension `n`) along flow lines of
`∂_𝔱 - ∇f` is smooth.

*Why true.* Flow lines are classical integral curves of `∂_𝔱 - ∇f` in every regular chart
(`Thm1569IsFlowLine`: the chart lifts at nearby times agree by injectivity of the chart), and
`f = -log K(x₀;·) - (n/2)log(4πτ)` is smooth on `ℛ`, so they are unique (Picard–Lindelöf in
charts, `ℛ` Hausdorff). Cover the compact flow segment from `z` (time `t`) to `Φ z` (time `s`) by
finitely many regular charts; smooth dependence on initial data and openness of the domain of the
flow give a neighbourhood of `z` whose flow lines reach time `s` inside these charts, and by
uniqueness they are the flow lines through `Φ`. So `Φ` is locally a composite of smooth chart flow
maps. Est. 200–300 lines (split: uniqueness of flow lines; local flow-box smoothness; chaining
along a compact segment). -/
def Thm1569FlowMapSmoothStatement (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 4 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow n x₀ → Thm1569ScalarEq R.flow n x₀ W →
        Thm1569KernelIdentity R.flow n x₀ → Thm1569Complete R.flow n x₀ →
        ∀ (t s : ℝ), t < 0 → s < 0 →
        ∀ Φ : SliceManifold R.flow t n → SliceManifold R.flow s n,
          Thm1569FlowMapLines R n x₀ t s Φ → ContMDiff (𝓡 n) (𝓡 n) ∞ Φ

variable (E) in
/-- **(FM-g) The flow map scales the metric** (TeX l.5585, (15.70); l.5596 `g_t = |t| g∞`). In the
setting of `Thm1569ModelManifoldStatement`, for `t, s < 0` and a smooth `Φ : ℛ_t → ℛ_s` along flow
lines of `∂_𝔱 - ∇f`, `Φ^* g_s = (s/t) g_t`.

*Why true.* Along the flow `Ψ_σ` of `∂_𝔱 - ∇f` from time `t`, in regular charts (Ricci flow
`∂_σ g = -2Ric`, condition (2) of Definition 9.11, and `Thm1569SolitonEq`),
`∂_σ (Ψ_σ^* g_σ) = Ψ_σ^*(-2Ric - 2∇²f) = Ψ_σ^*(g_σ/σ)`, so `Ψ_σ^* g_σ = (σ/t) g_t`; at `σ = s`
this is the claim (`Φ = Ψ_s` by uniqueness of flow lines). The derivative of `Ψ_σ` in `z` solves
the variational equation, so the identity is read at the chart level along a finite chart chain.
Est. 150–250 lines (split: variational equation in one chart; chaining). -/
def Thm1569FlowMapMetricStatement (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 4 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow n x₀ → Thm1569ScalarEq R.flow n x₀ W →
        Thm1569KernelIdentity R.flow n x₀ → Thm1569Complete R.flow n x₀ →
        ∀ (t s : ℝ), t < 0 → s < 0 →
        ∀ Φ : SliceManifold R.flow t n → SliceManifold R.flow s n,
          Thm1569FlowMapLines R n x₀ t s Φ → ContMDiff (𝓡 n) (𝓡 n) ∞ Φ →
          ∀ (z : SliceManifold R.flow t n) (v w : TangentSpace (𝓡 n) z),
            (SliceManifold.metric R.flow s n).inner (Φ z) (mfderiv (𝓡 n) (𝓡 n) Φ z v)
                (mfderiv (𝓡 n) (𝓡 n) Φ z w) =
              s / t * (SliceManifold.metric R.flow t n).inner z v w

/-! ## Proved pieces -/

/-- **Every regular point at a negative time lies in the `n`-dimensional slice manifold**: its
regular chart has `t` in `openTimes` (Definition 9.11) and dimension `dim E = n`
(`thm1569_regularChart_dim_eq`). -/
theorem thm1569_exists_sliceManifold_toSlice [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) (hW : Thm1569WindowSetting Z φ R C)
    {n : ℕ} (hn : Module.finrank ℝ E = n) {t : ℝ} (ht : t ∈ R.times) (ht0 : t < 0)
    (x : R.flow.Slice ⟨t, ht⟩)
    (hx : (⟨⟨t, ht⟩, x⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart) :
    ∃ z : SliceManifold R.flow t n, SliceManifold.toSlice ht z = x := by
  obtain ⟨c, hcI, ⟨a, s⟩, hcs⟩ := id hx
  have hs : (s : ℝ) = t := congrArg (fun w : R.flow.SpaceTime => (w.time : ℝ)) hcs
  have hdim : c.dim = n := by
    rw [← hn]
    refine thm1569_regularChart_dim_eq hlim hZ hW c (a, s) (by rw [hcs]; exact hx) ?_
    rw [hcs]
    exact ht0
  have hot : t ∈ c.openTimes := ⟨hs ▸ s.2, hcI⟩
  have hst : s = ⟨t, hot.1⟩ := Subtype.ext hs
  obtain ⟨z, hz⟩ := (SliceManifold.mem_range_coe_iff (F := R.flow) (t := t) (n := n)
    (x := (⟨⟨t, ht⟩, x⟩ : R.flow.SpaceTime))).2
    ⟨c, ⟨hot, hdim⟩, a, by rw [← hst]; exact hcs⟩
  exact ⟨z, (SliceManifold.toSlice_eq_iff ht z x).2 hz⟩

/-- The slice point of a point of the slice manifold, as a space-time point, is regular. -/
theorem sliceManifold_mk_toSlice_mem {I : Set ℝ} {F : MetricFlow.{u} I} {t : ℝ} {n : ℕ}
    (ht : t ∈ I) (z : SliceManifold F t n) :
    (⟨⟨t, ht⟩, SliceManifold.toSlice ht z⟩ : F.SpaceTime) ∈ F.regularPart := by
  rw [SliceManifold.mk_toSlice]
  exact (z : F.regularPart).2

/-! ## The glue -/

/-- **`Thm1569ModelManifoldStatement` over 15.28(c), (FM-s) and (FM-g).** `M∞ = ℛ_{-1}` as
`SliceManifold R.flow (-1) n`, `g∞` its slice metric, `ι = φ_{-1} ∘ toSlice`. -/
theorem thm1569ModelManifold_of_children {n Δ : ℕ}
    (hLen : Thm1528LengthMetricStatement.{u} E n Δ)
    (hFS : Thm1569FlowMapSmoothStatement.{u} E n Δ)
    (hFG : Thm1569FlowMapMetricStatement.{u} E n Δ) :
    Thm1569ModelManifoldStatement.{u} E n Δ := by
  intro _ hn hcsr hΔ Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker hcomp hI X _ _ _ S U _hX
    _hU hreg hflow
  have hR : R.times = Iic 0 := hZ.2.1
  have hm1 : (-1 : ℝ) ∈ R.times := by rw [hR]; norm_num
  let m1 : (thm1569Neg R).times := ⟨-1, show (-1 : ℝ) ∈ Iio 0 ∩ R.times from ⟨by norm_num, hm1⟩⟩
  let τ1 : SliceManifold R.flow (-1) n → (thm1569Neg R).flow.Slice m1 :=
    fun z => SliceManifold.toSlice hm1 z
  let ι : SliceManifold R.flow (-1) n → X := fun z => S.phi m1 (τ1 z)
  -- the slice map at `-1` preserves distances (`solitonScale (-1) = 1`)
  have hdist : ∀ x y : (thm1569Neg R).flow.Slice m1,
      edist (S.phi m1 x) (S.phi m1 y) = edist x y := by
    intro x y
    have h1 : solitonScale ((m1 : ℝ)) = 1 := by
      simp [m1, solitonScale]
    rw [edist_dist, edist_dist, S.dist_eq m1 x y, h1, NNReal.coe_one, one_mul]
  -- chart compatibility of the limit, from H-concentration
  have hc : ∀ c d : R.flow.RegularChart, c.toRegularPartChart.Compatible d.toRegularPartChart :=
    RegularChart.compatible_toRegularPartChart_of_transitionsTimeIndependent
      (transitionsTimeIndependent_of_isHConcentrated
        RicciFlow.Analysis.Heat.localInitialRegularity
        (hZ.2.2.2.1 (Iic 0) subset_rfl).concentrated)
  have hIo : R.times.OrdConnected := by rw [hR]; exact ordConnected_Iic
  have hIn : R.times.Nontrivial := by
    rw [hR]
    exact ⟨-1, show (-1 : ℝ) ≤ 0 by norm_num, 0, show (0 : ℝ) ≤ 0 from le_rfl, by norm_num⟩
  obtain ⟨M, hM, hS⟩ := hW (-2) (by norm_num)
  -- distances: 15.28(c) and the chain-distance comparison
  have hdM : ∀ a b : SliceManifold R.flow (-1) n,
      riemannianEDistOf (I := 𝓡 n) (SliceManifold.metric R.flow (-1) n) a b =
        edist (ι a) (ι b) := by
    intro a b
    have hpa := sliceManifold_mk_toSlice_mem hm1 a
    have hpb := sliceManifold_mk_toSlice_mem hm1 b
    have h15 := hLen hn hcsr hΔ Y Z hlim φ R C hZ (-2) M hM hS hIo hIn hc ⟨-1, hm1⟩
      (SliceManifold.toSlice hm1 a) (SliceManifold.toSlice hm1 b) hpa hpb
    have hea : (⟨_, hpa⟩ : R.flow.regularPart) = (a : R.flow.regularPart) :=
      Subtype.ext (SliceManifold.mk_toSlice hm1 a)
    have heb : (⟨_, hpb⟩ : R.flow.regularPart) = (b : R.flow.regularPart) :=
      Subtype.ext (SliceManifold.mk_toSlice hm1 b)
    rw [← SliceManifold.sliceEDist_eq_riemannianEDistOf hIo hIn hc a b, ← hea, ← heb]
    exact h15.trans (hdist _ _).symm
  refine ⟨SliceManifold R.flow (-1) n, inferInstance, inferInstance, inferInstance,
    SliceManifold.metric R.flow (-1) n, ι, ?_, hdM, ?_⟩
  · -- `range ι = U`
    ext y
    constructor
    · rintro ⟨a, rfl⟩
      refine (hreg m1 (ι a)).1 ?_
      change (⟨⟨-1, hm1⟩, S.phiInv m1 (S.phi m1 (τ1 a))⟩ :
        R.flow.SpaceTime) ∈ R.flow.regularPart
      rw [S.phiInv_phi m1 (τ1 a)]
      exact sliceManifold_mk_toSlice_mem hm1 a
    · intro hy
      obtain ⟨a, ha⟩ := thm1569_exists_sliceManifold_toSlice hlim hZ hW hn hm1 (by norm_num)
        (S.phiInv m1 y) ((hreg m1 y).2 hy)
      refine ⟨a, ?_⟩
      change S.phi m1 (τ1 a) = y
      have ha' : τ1 a = S.phiInv m1 y := ha
      rw [ha', S.phi_phiInv]
  · -- the chart clause
    intro t c ht β hβ
    by_cases hne : Nonempty c.Carrier
    swap
    · exact ⟨fun q => (hne ⟨q⟩).elim, fun q => (hne ⟨q⟩).elim⟩
    obtain ⟨q₀⟩ := hne
    have ht0 : (t : ℝ) < 0 := t.2.1
    have htR : (t : ℝ) ∈ R.times := t.2.2
    have hdim : c.dim = n := by
      rw [← hn]
      exact thm1569_regularChart_dim_eq hlim hZ hW c (q₀, ⟨t, ht.1⟩)
        ⟨c, ht.2, (q₀, ⟨t, ht.1⟩), rfl⟩ ht0
    -- the flow map `Φ z = toSlice⁻¹ (φ_{-1}⁻¹ φ_t z)`
    let τt : SliceManifold R.flow t n → (thm1569Neg R).flow.Slice t :=
      fun z => SliceManifold.toSlice htR z
    have hzU : ∀ z : SliceManifold R.flow t n, S.phi t (τt z) ∈ U := by
      intro z
      refine (hreg t _).1 ?_
      change (⟨⟨(t : ℝ), htR⟩, S.phiInv t (S.phi t (τt z))⟩ :
        R.flow.SpaceTime) ∈ R.flow.regularPart
      rw [S.phiInv_phi t (τt z)]
      exact sliceManifold_mk_toSlice_mem htR z
    have hΦex : ∀ z : SliceManifold R.flow t n, ∃ w : SliceManifold R.flow (-1) n,
        τ1 w = S.phiInv m1 (S.phi t (τt z)) :=
      fun z => thm1569_exists_sliceManifold_toSlice hlim hZ hW hn hm1 (by norm_num) _
        ((hreg m1 _).2 (hzU z))
    choose Φ hΦ using hΦex
    have hlines : Thm1569FlowMapLines R n x₀ t (-1) Φ := by
      intro z
      obtain ⟨γ, hγ, hfl⟩ := hflow _ (hzU z)
      refine ⟨γ, ?_, ?_, hfl⟩
      · rw [hγ t, S.phiInv_phi t (τt z)]
        exact SliceManifold.mk_toSlice htR z
      · have hγ1 : γ (-1) = (⟨⟨-1, hm1⟩, S.phiInv m1 (S.phi t (τt z))⟩ :
            R.flow.SpaceTime) := hγ m1
        rw [hγ1, ← hΦ z]
        exact SliceManifold.mk_toSlice hm1 (Φ z)
    have hβeq : β = Φ ∘ c.toSliceManifold ht hdim := by
      funext q
      apply SliceManifold.injective_toSlice hm1
      apply S.phi_injective m1
      change S.phi m1 (τ1 (β q)) = S.phi m1 (τ1 (Φ (c.toSliceManifold ht hdim q)))
      rw [hΦ, S.phi_phiInv]
      exact hβ q
    subst hβeq
    have hsm := hFS hn hcsr hΔ Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker hcomp t (-1)
      ht0 (by norm_num) Φ hlines
    have hcs := c.contMDiff_toSliceManifold ht hdim
    refine ⟨hsm.comp hcs, fun q v w => ?_⟩
    have hmet := hFG hn hcsr hΔ Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker hcomp t (-1)
      ht0 (by norm_num) Φ hlines hsm (c.toSliceManifold ht hdim q)
      (mfderiv (𝓡 c.dim) (𝓡 n) (c.toSliceManifold ht hdim) q v)
      (mfderiv (𝓡 c.dim) (𝓡 n) (c.toSliceManifold ht hdim) q w)
    rw [mfderiv_comp q (hsm.mdifferentiableAt (by simp)) (hcs.mdifferentiableAt (by simp)),
      ← c.inner_sliceMetric_toSliceManifold ht hdim q v w]
    simp only [ContinuousLinearMap.comp_apply, Function.comp_apply]
    rw [hmet]
    have htne : (t : ℝ) ≠ 0 := ht0.ne
    field_simp

end RicciFlow.Bamler.Structure

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569StructureSplit
import RicciFlow.Bamler.Structure.Thm1528DimensionBound
import RicciFlow.Bamler.Structure.Thm1569SurvivorsOpenProof
import RicciFlow.Bamler.Spacetime.TimeIndependenceHConcentrated
import RicciFlow.Bamler.Spacetime.SliceTransition
import RicciFlow.Analysis.Heat.InitialRegularityDischarge

/-! # Theorem 15.69, `Δ ≥ 4`: the dilation isometries over named children (J741)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69, proof l.5730–5731
("Since the flow of `τ∂_𝔱 - τ∇f_∞` is a dilation on `ℛ`, by Theorem 15.28(c),(d) it extends to a
dilation on `𝒳`").

`thm1569DilationIsometry_of_children` closes child (1) of `Thm1569StructureSplit`,
`Thm1569DilationIsometryStatement`, over three binders (the second item below is proved)

* Theorem 15.28(c), `Thm1528LengthMetricStatement` (explicit binder; `d_{g_t} = d_t` on `ℛ_t`);
* the sibling child (3) `Thm1569RegularSliceDenseStatement` (`ℛ_t` dense in `𝒳_t`);
* `Thm1569FlowLineUniqueStatement` (uniqueness of flow lines of `∂_𝔱 - ∇f`), PROVED here as
  `thm1569FlowLineUnique` from the proved `thm1569_flowLine_eqOn` (`Thm1569SurvivorsOpenProof`);
* `Thm1569FlowLengthScalingStatement` (new child: (15.70) makes the flow scale the length
  metric `d_{g_t}` of `(ℛ_t, g_t)` by `|t|^{1/2}`).

## Check of the target (no defect found)

`X = 𝒳_{-1}` is complete (metric-flow slices are complete); `solitonScale t = |t|^{1/2}` and
`solitonScale (-1) = 1`; all `t < 0` are flow times (`R.times = Iic 0`). Gaussian test as in
`Thm1569StructureSplit`: `ψ_t(x) = |t|^{-1/2} x` is an isometry `(ℝⁿ, d) → (ℝⁿ, |t|^{1/2} d)`.

## Glue

`X = 𝒳_{-1}`, `U = ℛ_{-1}`. For `y ∈ ℛ_{-1}` choose (once) a flow line `Γ_y` through `y`
(`Thm1569Complete`); `Φ_t y := Γ_y(t) ∈ ℛ_t`. By the length scaling and 15.28(c) at `t` and at
`-1`, `d_t(Φ_t y, Φ_t y') = |t|^{1/2} d_{-1}(y, y')`. By uniqueness `Φ_t` maps `ℛ_{-1}` onto `ℛ_t`
(for `q ∈ ℛ_t`, the flow line through `q` meets `ℛ_{-1}` in `y` and `Γ_y` agrees with it). The
generic `exists_isometryEquiv_extend_of_dense` (proved here) extends `Φ_t` from the dense `ℛ_{-1}`
to an isometry `e_t : (X, |t|^{1/2} d) ≃ᵢ 𝒳_t` with `e_t(y) ∈ ℛ_t ↔ y ∈ ℛ_{-1}`; `ψ_t = e_t⁻¹`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## Generic steps -/

/-- **Dense isometry extension.** An isometry `f` from a dense subset `D_A` of a complete
metric space `A` onto a dense subset `D_B` of a complete metric space `B` extends to an isometry
equivalence `e : A ≃ᵢ B`, and `e x ∈ D_B ↔ x ∈ D_A`. -/
theorem exists_isometryEquiv_extend_of_dense {A B : Type*} [MetricSpace A] [MetricSpace B]
    [CompleteSpace A] [CompleteSpace B] {DA : Set A} {DB : Set B} (hA : Dense DA)
    (hB : Dense DB) (f : DA → B) (hf : Isometry f) (hrange : range f = DB) :
    ∃ e : A ≃ᵢ B, (∀ x : DA, e x = f x) ∧ ∀ x, e x ∈ DB ↔ x ∈ DA := by
  have hui : IsUniformInducing (Subtype.val : DA → A) :=
    isUniformEmbedding_subtype_val.isUniformInducing
  have hdr : DenseRange (Subtype.val : DA → A) := hA.denseRange_val
  have huc : UniformContinuous f := hf.uniformContinuous
  set F : A → B := (hui.isDenseInducing hdr).extend f with hFdef
  have hext : ∀ x : DA, F x = f x := uniformly_extend_of_ind hui hdr huc
  have hFc : Continuous F := (uniformContinuous_uniformly_extend hui hdr huc).continuous
  have hFiso : Isometry F := by
    intro x y
    refine isClosed_property2 hdr (p := fun x y => edist (F x) (F y) = edist x y) ?_ ?_ x y
    · exact isClosed_eq ((hFc.comp continuous_fst).edist (hFc.comp continuous_snd))
        (continuous_fst.edist continuous_snd)
    · intro a b
      change edist (F a) (F b) = edist a b
      rw [hext, hext]
      exact hf a b
  have hsurj : Function.Surjective F := by
    have hcl : IsClosed (range F) := hFiso.isUniformInducing.isComplete_range.isClosed
    have hsub : DB ⊆ range F := by
      intro b hb
      rw [← hrange] at hb
      obtain ⟨a, rfl⟩ := hb
      exact ⟨a, hext a⟩
    intro b
    exact hcl.closure_subset_iff.mpr hsub (hB b)
  let e : A ≃ᵢ B := { Equiv.ofBijective F ⟨hFiso.injective, hsurj⟩ with isometry_toFun := hFiso }
  refine ⟨e, fun x => hext x, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · change F x ∈ DB at hx
    rw [← hrange] at hx
    obtain ⟨a, ha⟩ := hx
    rw [← hFiso.injective ((hext a).trans ha)]
    exact a.2
  · change F x ∈ DB
    rw [← hrange]
    exact ⟨⟨x, hx⟩, (hext ⟨x, hx⟩).symm⟩

/-- Two points of one slice with equal space-time points are equal. -/
theorem spaceTime_mk_point_inj {I : Set ℝ} {F : MetricFlow.{u} I} {t : I} {q q' : F.Slice t}
    (h : (⟨t, q⟩ : F.SpaceTime) = ⟨t, q'⟩) : q = q' := by
  cases h
  rfl

/-- A space-time point at time `t` is the point of some element of the slice at `t`. -/
theorem spaceTime_exists_point {I : Set ℝ} {F : MetricFlow.{u} I} (x : F.SpaceTime) (t : I)
    (h : x.time = t) : ∃ q : F.Slice t, x = ⟨t, q⟩ := by
  obtain ⟨s, q⟩ := x
  cases h
  exact ⟨q, rfl⟩

/-! ## The new children -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child: uniqueness of flow lines of `∂_𝔱 - ∇f`** (used at TeX l.5730 to make the flow of
`τ∂_𝔱 - τ∇f` a well-defined map). In the setting of `Thm1569StructureStatement`, two flow lines
on `(-∞, 0)` that agree at one negative time agree at every negative time.

*Why true.* In a regular chart around `γ(σ₀)` (`σ₀` an interior chart time) the chart lifts of
`γ`, `γ'` near `σ₀` are, by `Thm1569IsFlowLine` at each nearby time and injectivity of the chart,
differentiable solutions of `β' = -∇_{g_σ} f(β, σ)`; `f = -log K(x₀; ·) - (n/2) log(4πτ)` is smooth
on regular charts (`K > 0` smooth on `ℛ`, Bamler II Thm 9.12(f)), so the field is locally
Lipschitz and the lifts agree near `σ₀` (Picard–Lindelöf uniqueness). The agreement set is thus
open in `(-∞, 0)`; it is closed since flow lines are continuous into the Hausdorff space-time;
`(-∞, 0)` is connected. Proved below as `thm1569FlowLineUnique`. -/
def Thm1569FlowLineUniqueStatement (n Δ : ℕ) : Prop :=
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
        ∀ γ γ' : ℝ → R.flow.SpaceTime,
          Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) γ (thm1569Neg R).times →
          Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) γ' (thm1569Neg R).times →
          ∀ σ₀ ∈ (thm1569Neg R).times, γ σ₀ = γ' σ₀ →
            ∀ σ ∈ (thm1569Neg R).times, γ σ = γ' σ

/-- **Flow lines of `∂_𝔱 - ∇f` are unique** (`Thm1569FlowLineUniqueStatement`): the negative
times are `(-∞, 0)`, open and preconnected, so `thm1569_flowLine_eqOn` applies. -/
theorem thm1569FlowLineUnique {n Δ : ℕ} : Thm1569FlowLineUniqueStatement.{u} E n Δ := by
  intro _ _ _ _ Y Z _ φ R C hZ _ x₀ hx₀ _ _ _ _ _ _ γ γ' hγ hγ' σ₀ hσ₀ heq σ hσ
  have hR : R.times = Iic 0 := hZ.2.1
  have hK : (thm1569Neg R).times = Iio 0 := by
    change Iio 0 ∩ R.times = Iio 0
    rw [hR]
    exact inter_eq_left.mpr Iio_subset_Iic_self
  rw [hK] at hγ hγ' hσ₀ hσ
  exact thm1569_flowLine_eqOn hR hx₀ isOpen_Iio subset_rfl hγ hγ' isPreconnected_Iio
    subset_rfl hσ₀ heq hσ

variable (E) in
/-- **Child: the flow of `∂_𝔱 - ∇f` scales the length metric** (TeX l.5730, "the flow of
`τ∂_𝔱 - τ∇f_∞` is a dilation on `ℛ`"). In the setting of `Thm1569StructureStatement`, for
two flow lines `γ, γ'` on `(-∞, 0)` and times `s, t < 0`, the length metric `d_{g}` of
`(ℛ, g)` (`sliceEDist` of `regularPartSpacetime`) satisfies
`|s|^{1/2} d_{g_t}(γ t, γ' t) = |t|^{1/2} d_{g_s}(γ s, γ' s)`.

*Why true.* By `Thm1569Complete` and flow-line uniqueness the time-`s`-to-`t` flow map `Φ` of
`∂_𝔱 - ∇f` is a bijection `ℛ_s → ℛ_t`, smooth in regular charts (smooth dependence on initial
data), with inverse the reverse flow. In a chart `∂_σ g = -2 Ric` and (15.70) give
`L_{∂_𝔱 - ∇f} g = -2Ric - 2∇²f = -g/τ`, hence `d/dσ (Φ_σ^* g_σ) = -Φ_σ^* g_σ / τ_σ` and
`Φ^* g_t = (|t|/|s|) g_s`. Chain distances (Def. 9.2) are infima of lengths of piecewise chart
paths in `ℛ_t`, which `Φ` maps bijectively to such paths in `ℛ_s`, scaling every length by
`(|t|/|s|)^{1/2}`. Est. 200–300 lines (split: flow map smooth in charts; metric pullback ODE;
chain-distance transport). -/
def Thm1569FlowLengthScalingStatement (n Δ : ℕ) : Prop :=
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
        ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
          (hc : ∀ ψ χ : R.flow.RegularChart,
            ψ.toRegularPartChart.Compatible χ.toRegularPartChart)
          (γ γ' : ℝ → R.flow.SpaceTime),
          Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) γ (thm1569Neg R).times →
          Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) γ' (thm1569Neg R).times →
          ∀ s ∈ (thm1569Neg R).times, ∀ t ∈ (thm1569Neg R).times,
          ∀ x x' z z' : R.flow.regularPart,
            (x : R.flow.SpaceTime) = γ s → (x' : R.flow.SpaceTime) = γ' s →
            (z : R.flow.SpaceTime) = γ t → (z' : R.flow.SpaceTime) = γ' t →
            (solitonScale s : ℝ≥0∞) *
                (R.flow.regularPartSpacetime hI hIn hc).sliceEDist t z z' =
              (solitonScale t : ℝ≥0∞) *
                (R.flow.regularPartSpacetime hI hIn hc).sliceEDist s x x'

/-! ## The glue -/

/-- **`Thm1569DilationIsometryStatement` over Theorem 15.28(c), the density child (3) and the
length-scaling child.** Flow-line uniqueness is the proved `thm1569FlowLineUnique`. See the
module docstring. -/
theorem thm1569DilationIsometry_of_children {n Δ : ℕ}
    (h1528c : Thm1528LengthMetricStatement.{u} E n Δ)
    (hDense : Thm1569RegularSliceDenseStatement.{u} E n Δ)
    (hScale : Thm1569FlowLengthScalingStatement.{u} E n Δ) :
    Thm1569DilationIsometryStatement.{u} E n Δ := by
  intro _ hn hcsr hΔ Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker hcomp
  have hR : R.times = Iic 0 := hZ.2.1
  have hT : ∀ σ : ℝ, σ < 0 → σ ∈ (thm1569Neg R).times := fun σ h =>
    ⟨h, by rw [hR]; exact h.le⟩
  have hTsub : (thm1569Neg R).times ⊆ R.times ∩ Iio (x₀.time : ℝ) := fun σ hσ =>
    ⟨hσ.2, by rw [mem_Iio, hx₀]; exact hσ.1⟩
  -- Theorem 15.28(c) on `R.flow`
  have hIc : R.times.OrdConnected := by rw [hR]; exact ordConnected_Iic
  have hIn : R.times.Nontrivial :=
    ⟨-1, by rw [hR]; norm_num, 0, by rw [hR]; norm_num, by norm_num⟩
  have hc :=
    Bamler.MetricFlow.RegularChart.compatible_toRegularPartChart_of_transitionsTimeIndependent
      (Bamler.MetricFlow.transitionsTimeIndependent_of_isHConcentrated
        RicciFlow.Analysis.Heat.localInitialRegularity
        (hZ.2.2.2.1 (Iic 0) Subset.rfl).concentrated)
  obtain ⟨M, hM, hSet⟩ := hW (-1) (by norm_num)
  have hlen := h1528c hn hcsr hΔ Y Z hlim φ R C hZ (-1) M hM hSet hIc hIn hc
  -- the reference slice `𝒳_{-1}`
  obtain ⟨m1, hm1⟩ : ∃ m : (thm1569Neg R).times, (m : ℝ) = -1 :=
    ⟨⟨-1, hT _ (by norm_num)⟩, rfl⟩
  have hs1 : (solitonScale (m1 : ℝ) : ℝ≥0∞) = 1 := by
    rw [hm1]; simp [solitonScale]
  -- one flow line through each regular point of `𝒳_{-1}`
  have hex : ∀ (y : (thm1569Neg R).flow.Slice m1),
      (⟨⟨m1, m1.2.2⟩, y⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart →
      ∃ γ : ℝ → R.flow.SpaceTime, γ (m1 : ℝ) = ⟨⟨m1, m1.2.2⟩, y⟩ ∧
        Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) γ (thm1569Neg R).times := by
    intro y hy
    obtain ⟨γ, hγ0, hγ⟩ := hcomp _ hy (by rw [hx₀]; exact m1.2.1)
    exact ⟨γ, hγ0, fun σ hσ => hγ σ (hTsub hσ)⟩
  choose Γ hΓ0 hΓ using hex
  -- the flow map `Φ_t : ℛ_{-1} → 𝒳_t`
  have hex2 : ∀ (t : (thm1569Neg R).times) (y : (thm1569Neg R).flow.Slice m1)
      (hy : (⟨⟨m1, m1.2.2⟩, y⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart),
      ∃ q : (thm1569Neg R).flow.Slice t, Γ y hy t = ⟨⟨t, t.2.2⟩, q⟩ := fun t y hy =>
    spaceTime_exists_point (F := R.flow) (Γ y hy t) ⟨t, t.2.2⟩ (Subtype.ext (hΓ y hy t t.2).1)
  choose Φ hΦ using hex2
  have hrt : ∀ (t : (thm1569Neg R).times) (y : (thm1569Neg R).flow.Slice m1)
      (hy : (⟨⟨m1, m1.2.2⟩, y⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart),
      (⟨⟨t, t.2.2⟩, Φ t y hy⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart := fun t y hy =>
    hΦ t y hy ▸ (hΓ y hy t t.2).2.1
  -- `Φ_t` scales distances by `|t|^{1/2}`
  have hdist : ∀ (t : (thm1569Neg R).times) (y y' : (thm1569Neg R).flow.Slice m1)
      (hy : (⟨⟨m1, m1.2.2⟩, y⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart)
      (hy' : (⟨⟨m1, m1.2.2⟩, y'⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart),
      edist (Φ t y hy) (Φ t y' hy') = (solitonScale t : ℝ≥0∞) * edist y y' := by
    intro t y y' hy hy'
    have h1 : (R.flow.regularPartSpacetime hIc hIn hc).sliceEDist (t : ℝ)
        ⟨⟨⟨t, t.2.2⟩, Φ t y hy⟩, hrt t y hy⟩ ⟨⟨⟨t, t.2.2⟩, Φ t y' hy'⟩, hrt t y' hy'⟩ =
        edist (Φ t y hy) (Φ t y' hy') :=
      hlen ⟨t, t.2.2⟩ _ _ (hrt t y hy) (hrt t y' hy')
    have h2 : (R.flow.regularPartSpacetime hIc hIn hc).sliceEDist (m1 : ℝ)
        ⟨⟨⟨m1, m1.2.2⟩, y⟩, hy⟩ ⟨⟨⟨m1, m1.2.2⟩, y'⟩, hy'⟩ = edist y y' :=
      hlen ⟨m1, m1.2.2⟩ _ _ hy hy'
    have h3 := hScale hn hcsr hΔ Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker hcomp
      hIc hIn hc (Γ y hy) (Γ y' hy') (hΓ y hy) (hΓ y' hy') m1 m1.2 t t.2
      ⟨_, hy⟩ ⟨_, hy'⟩ ⟨_, hrt t y hy⟩ ⟨_, hrt t y' hy'⟩
      (hΓ0 y hy).symm (hΓ0 y' hy').symm (hΦ t y hy).symm (hΦ t y' hy').symm
    rw [h1, h2, hs1, one_mul] at h3
    exact h3
  -- the extension at each time
  have hext : ∀ t : (thm1569Neg R).times,
      ∃ e : ScaledMetric (solitonScale t) ((thm1569Neg R).flow.Slice m1) ≃ᵢ
          (thm1569Neg R).flow.Slice t,
        (∀ y hy, e (ScaledMetric.mk y) = Φ t y hy) ∧
        ∀ y, ((⟨⟨t, t.2.2⟩, e (ScaledMetric.mk y)⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart ↔
          (⟨⟨m1, m1.2.2⟩, y⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart) := by
    intro t
    have : NeZero (solitonScale (t : ℝ)) := ⟨(solitonScale_pos t.2.1).ne'⟩
    have hDA : Dense {z : ScaledMetric (solitonScale t) ((thm1569Neg R).flow.Slice m1) |
        (⟨⟨m1, m1.2.2⟩, z.val⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart} :=
      (hDense hn hcsr hΔ Y Z hlim φ R C hZ hW m1).preimage
        (ScaledMetric.homeomorph _ _).symm.isOpenMap
    let f : {z : ScaledMetric (solitonScale t) ((thm1569Neg R).flow.Slice m1) |
        (⟨⟨m1, m1.2.2⟩, z.val⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart} →
        (thm1569Neg R).flow.Slice t := fun z => Φ t z.1.val z.2
    have hf : Isometry f := by
      intro a b
      change edist (Φ t a.1.val a.2) (Φ t b.1.val b.2) =
        (solitonScale t : ℝ≥0∞) * edist a.1.val b.1.val
      exact hdist t _ _ _ _
    have hrange : range f = {q : (thm1569Neg R).flow.Slice t |
        (⟨⟨t, t.2.2⟩, q⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart} := by
      ext q
      constructor
      · rintro ⟨z, rfl⟩
        exact hrt t _ _
      · intro hq
        obtain ⟨γ, hγ0, hγ⟩ := hcomp _ hq (by rw [hx₀]; exact t.2.1)
        have hγT : Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) γ
            (thm1569Neg R).times := fun σ hσ => hγ σ (hTsub hσ)
        obtain ⟨y, hy⟩ := spaceTime_exists_point (γ m1) ⟨m1, m1.2.2⟩
          (Subtype.ext (hγT m1 m1.2).1)
        have hyreg : (⟨⟨m1, m1.2.2⟩, y⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart :=
          hy ▸ (hγT m1 m1.2).2.1
        refine ⟨⟨ScaledMetric.mk y, hyreg⟩, ?_⟩
        have huniq := thm1569FlowLineUnique hn hcsr hΔ Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc
          hker hcomp
          (Γ y hyreg) γ (hΓ y hyreg) hγT m1 m1.2 ((hΓ0 y hyreg).trans hy.symm) t t.2
        exact spaceTime_mk_point_inj (F := R.flow) (t := ⟨t, t.2.2⟩)
          ((hΦ t y hyreg).symm.trans (huniq.trans hγ0))
    obtain ⟨e, he, hemem⟩ := exists_isometryEquiv_extend_of_dense hDA
      (hDense hn hcsr hΔ Y Z hlim φ R C hZ hW t) f hf hrange
    exact ⟨e, fun y hy => he ⟨ScaledMetric.mk y, hy⟩, fun y => hemem (ScaledMetric.mk y)⟩
  choose e he hemem using hext
  refine ⟨(thm1569Neg R).flow.Slice m1, inferInstance, inferInstance, inferInstance,
    inferInstance, fun t => (e t).symm,
    {y | (⟨⟨m1, m1.2.2⟩, y⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart}, ?_⟩
  refine And.intro (fun t y => ?_) (fun y hy => ?_)
  · simp only [IsometryEquiv.symm_symm]
    exact hemem t y
  · refine ⟨Γ y hy, fun t => ?_, hΓ y hy⟩
    simp only [IsometryEquiv.symm_symm]
    rw [he t y hy]
    exact hΦ t y hy

end RicciFlow.Bamler.Structure

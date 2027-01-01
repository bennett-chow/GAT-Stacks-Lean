/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569DilationIsometrySplit
import RicciFlow.Bamler.Structure.Thm1569RegularSliceDenseProof

/-! # Theorem 15.69, `Δ ≥ 4`: the flow of `∂_𝔱 - ∇f` scales the length metric (J754)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69, proof l.5730 ("the flow of
`τ∂_𝔱 - τ∇f_∞` is a dilation on `ℛ`").

* `thm1569DilationIsometry_of_scaling`: child (1) of `Thm1569StructureSplit`,
  `Thm1569DilationIsometryStatement`, over the explicit Theorem 15.28(c) binder and the
  length-scaling child (1-scal), with the density child (3) filled by the proved
  `thm1569RegularSliceDense` (J742).
* `RicciFlowSpacetime.mul_sliceEDist_map_le_of_chart` (generic, PROVED): a map that scales every
  one-chart distance at time `s` into the chain distance at time `t` scales the chain distance
  (Definition 9.2) itself.
* `thm1569FlowLengthScaling_of_children`: (1-scal) `Thm1569FlowLengthScalingStatement` over the
  one-chart child `Thm1569FlowChartScalingStatement`. Glue: choose one flow line through each
  regular point at a negative time (`Thm1569Complete`); the time-`t` flow map `Ψ_t` sends the point
  of any flow line at time `s` to its point at time `t` (proved `thm1569FlowLineUnique`); the
  generic lemma gives `|s|^{1/2} d_t(Ψ_t x, Ψ_t x') ≤ |t|^{1/2} d_s(x, x')`, and the same with
  `s, t` exchanged gives the reverse inequality.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE

/-! ## Generic step: transport of chain distances -/

namespace RicciFlow.Geometry.RicciFlowSpacetime

/-- **Chain-distance transport.** Let `Ψ : 𝓜 → 𝓜` and weights `a`, `b` with `b ≠ 0, ∞`. If for
every chart `φ` of the atlas and points `p, q` of its slice at time `s`,
`a · d_{g_t}(Ψ φ(p, s), Ψ φ(q, s)) ≤ b · d_{φ.metric s}(p, q)`, then
`a · d_{g_t}(Ψ x, Ψ y) ≤ b · d_{g_s}(x, y)` for all `x, y` (Definition 9.2: chains of one-chart
steps, the triangle inequality at time `t`). -/
theorem mul_sliceEDist_map_le_of_chart {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜]
    (𝓢 : RicciFlowSpacetime I 𝓜) {s t : ℝ} (Ψ : 𝓜 → 𝓜) {a b : ℝ≥0∞} (hb0 : b ≠ 0)
    (hbt : b ≠ ⊤)
    (h : ∀ φ ∈ 𝓢.atlas, ∀ (p q : φ.Carrier) (σ : φ.times), (σ : ℝ) = s →
      a * 𝓢.sliceEDist t (Ψ (φ (p, σ))) (Ψ (φ (q, σ))) ≤ b * riemannianEDistOf (φ.metric s) p q)
    (x y : 𝓜) : a * 𝓢.sliceEDist t (Ψ x) (Ψ y) ≤ b * 𝓢.sliceEDist s x y := by
  have hchart : ∀ x y : 𝓜, a * 𝓢.sliceEDist t (Ψ x) (Ψ y) ≤ b * 𝓢.chartSliceEDist s x y := by
    intro x y
    simp only [chartSliceEDist, ENNReal.mul_iInf_of_ne hb0 hbt]
    refine le_iInf₂ fun φ hφ => le_iInf fun p => le_iInf fun q => le_iInf fun σ =>
      le_iInf fun hσ => le_iInf fun hp => le_iInf fun hq => ?_
    subst hp hq
    exact h φ hφ p q σ hσ
  have hchain : ∀ (l : List 𝓜) (x y : 𝓜),
      a * 𝓢.sliceEDist t (Ψ x) (Ψ y) ≤ b * 𝓢.chainEDist s x l y := by
    intro l
    induction l with
    | nil => exact hchart
    | cons z l ih =>
      intro x y
      calc a * 𝓢.sliceEDist t (Ψ x) (Ψ y)
          ≤ a * (𝓢.sliceEDist t (Ψ x) (Ψ z) + 𝓢.sliceEDist t (Ψ z) (Ψ y)) := by
            gcongr
            exact 𝓢.sliceEDist_triangle t _ _ _
        _ = a * 𝓢.sliceEDist t (Ψ x) (Ψ z) + a * 𝓢.sliceEDist t (Ψ z) (Ψ y) := mul_add _ _ _
        _ ≤ b * 𝓢.chartSliceEDist s x z + b * 𝓢.chainEDist s z l y :=
            add_le_add (hchart x z) (ih z y)
        _ = b * 𝓢.chainEDist s x (z :: l) y := by rw [chainEDist, mul_add]
  rw [show 𝓢.sliceEDist s x y = ⨅ l, 𝓢.chainEDist s x l y from rfl,
    ENNReal.mul_iInf_of_ne hb0 hbt]
  exact le_iInf fun l => hchain l x y

end RicciFlow.Geometry.RicciFlowSpacetime

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The closer of child (1) with child (3) filled -/

/-- **`Thm1569DilationIsometryStatement` over Theorem 15.28(c) and the length-scaling child**,
with the density child (3) the proved `thm1569RegularSliceDense` (J742). -/
theorem thm1569DilationIsometry_of_scaling {n Δ : ℕ}
    (h1528c : Thm1528LengthMetricStatement.{u} E n Δ)
    (hScale : Thm1569FlowLengthScalingStatement.{u} E n Δ) :
    Thm1569DilationIsometryStatement.{u} E n Δ :=
  thm1569DilationIsometry_of_children h1528c thm1569RegularSliceDense hScale

/-! ## The one-chart child -/

variable (E) in
/-- **Child (1-scal-chart): the flow of `∂_𝔱 - ∇f` scales one-chart distances.** In the setting of
`Thm1569FlowLengthScalingStatement`, let `φ` be a chart of the regular-part spacetime
(`regularPartSpacetime`, Theorem 9.12(a)), `p, q` points of its slice at a time `s < 0`, and
`γ, γ'` the flow lines through `φ(p, s)`, `φ(q, s)`. Then for `t < 0` the time-`t` points `z, z'`
of `γ, γ'` satisfy `|s|^{1/2} d_{g_t}(z, z') ≤ |t|^{1/2} d_{φ.metric s}(p, q)`, where `d_{g_t}` is
the chain distance of `(ℛ_t, g_t)` (`sliceEDist`).

*Why true.* Let `c` be a piecewise smooth path in `φ`'s carrier from `p` to `q`. (s-1) The flow map
`Φ` of `∂_𝔱 - ∇f` from time `s` to time `t` is defined on `ℛ_s` (`Thm1569Complete`), single-valued
(flow-line uniqueness) and smooth in regular charts (smooth dependence of the chart ODE
`β' = -∇_{g_σ} f(β, σ)` on initial data; `f` is smooth on `ℛ`). (s-2) In a chart `∂_σ g = -2Ric`
and (15.70), `Ric + ∇²f = g/(2τ)`, give `L_{∂_𝔱 - ∇f} g = -2Ric - 2∇²f = -g/τ`, so
`d/dσ (Φ_σ^* g_σ) = -Φ_σ^* g_σ / τ_σ` and `Φ^* g_t = (|t|/|s|) g_s` (`τ_σ = -σ`, linear ODE).
Hence `Φ ∘ c` is a path in `ℛ_t` of `g_t`-length `(|t|/|s|)^{1/2} L_{g_s}(c)`. (s-3') The chain
distance `d_{g_t}` is at most the `g_t`-length of a continuous piecewise chart-smooth path in
`ℛ_t` (cover its compact image by finitely many chart slices; Lebesgue number). Taking the
infimum over `c` gives the claim. Est. 200–250 lines ((s-1) 80–100, (s-2) 60–80, (s-3') 60–80). -/
def Thm1569FlowChartScalingStatement (n Δ : ℕ) : Prop :=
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
          ∀ ψ ∈ (R.flow.regularPartSpacetime hI hIn hc).atlas,
          ∀ (p q : ψ.Carrier) (σ : ψ.times), (σ : ℝ) = s →
            ((ψ (p, σ) : R.flow.regularPart) : R.flow.SpaceTime) = γ s →
            ((ψ (q, σ) : R.flow.regularPart) : R.flow.SpaceTime) = γ' s →
          ∀ z z' : R.flow.regularPart,
            (z : R.flow.SpaceTime) = γ t → (z' : R.flow.SpaceTime) = γ' t →
            (solitonScale s : ℝ≥0∞) *
                (R.flow.regularPartSpacetime hI hIn hc).sliceEDist t z z' ≤
              (solitonScale t : ℝ≥0∞) * riemannianEDistOf (ψ.metric s) p q

/-! ## The glue for (1-scal) -/

/-- **`Thm1569FlowLengthScalingStatement` over the one-chart child.** See the module docstring. -/
theorem thm1569FlowLengthScaling_of_children {n Δ : ℕ}
    (hLoc : Thm1569FlowChartScalingStatement.{u} E n Δ) :
    Thm1569FlowLengthScalingStatement.{u} E n Δ := by
  intro _ hn hcsr hΔ Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker hcomp hI hIn hc γ γ' hγ hγ'
    s hs t ht x x' z z' hx hx' hz hz'
  have hTsub : (thm1569Neg R).times ⊆ R.times ∩ Iio (x₀.time : ℝ) := fun σ hσ =>
    ⟨hσ.2, by rw [mem_Iio, hx₀]; exact hσ.1⟩
  -- one flow line through each regular point at a negative time
  have hex : ∀ w : R.flow.regularPart, ∃ Γ : ℝ → R.flow.SpaceTime,
      (((w : R.flow.SpaceTime).time : ℝ) < 0 → Γ (w : R.flow.SpaceTime).time = w ∧
        Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) Γ (thm1569Neg R).times) := by
    intro w
    by_cases hw : ((w : R.flow.SpaceTime).time : ℝ) < 0
    · obtain ⟨Γ, h0, hΓ⟩ := hcomp w w.2 (by rw [hx₀]; exact hw)
      exact ⟨Γ, fun _ => ⟨h0, fun σ hσ => hΓ σ (hTsub hσ)⟩⟩
    · exact ⟨fun _ => w, fun h => absurd h hw⟩
  choose Γ hΓ using hex
  -- the time-`u` flow map
  let Ψ : ∀ u ∈ (thm1569Neg R).times, R.flow.regularPart → R.flow.regularPart :=
    fun u hu w => if h : ((w : R.flow.SpaceTime).time : ℝ) < 0 then
      ⟨Γ w u, ((hΓ w h).2 u hu).2.1⟩ else w
  have hΨ : ∀ u (hu : u ∈ (thm1569Neg R).times) (δ : ℝ → R.flow.SpaceTime),
      Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) δ (thm1569Neg R).times →
      ∀ v ∈ (thm1569Neg R).times, ∀ w : R.flow.regularPart, (w : R.flow.SpaceTime) = δ v →
        ((Ψ u hu w : R.flow.regularPart) : R.flow.SpaceTime) = δ u := by
    intro u hu δ hδ v hv w hw
    have htw : ((w : R.flow.SpaceTime).time : ℝ) = v := by rw [hw]; exact (hδ v hv).1
    have hneg : ((w : R.flow.SpaceTime).time : ℝ) < 0 := htw ▸ hv.1
    have hΨw : ((Ψ u hu w : R.flow.regularPart) : R.flow.SpaceTime) = Γ w u := by
      simp [Ψ, hneg]
    rw [hΨw]
    have h0 : Γ w v = δ v := by
      have h1 := (hΓ w hneg).1
      rw [htw] at h1
      exact h1.trans hw
    exact thm1569FlowLineUnique hn hcsr hΔ Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker hcomp
      (Γ w) δ (hΓ w hneg).2 hδ v hv h0 u hu
  -- one direction, for any pair of times
  have key : ∀ s ∈ (thm1569Neg R).times, ∀ t ∈ (thm1569Neg R).times,
      ∀ γ γ' : ℝ → R.flow.SpaceTime,
      Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) γ (thm1569Neg R).times →
      Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) γ' (thm1569Neg R).times →
      ∀ x x' z z' : R.flow.regularPart,
        (x : R.flow.SpaceTime) = γ s → (x' : R.flow.SpaceTime) = γ' s →
        (z : R.flow.SpaceTime) = γ t → (z' : R.flow.SpaceTime) = γ' t →
        (solitonScale s : ℝ≥0∞) * (R.flow.regularPartSpacetime hI hIn hc).sliceEDist t z z' ≤
          (solitonScale t : ℝ≥0∞) * (R.flow.regularPartSpacetime hI hIn hc).sliceEDist s x x' := by
    intro s hs t ht γ γ' hγ hγ' x x' z z' hx hx' hz hz'
    have hb0 : (solitonScale t : ℝ≥0∞) ≠ 0 :=
      ENNReal.coe_ne_zero.mpr (solitonScale_pos ht.1).ne'
    have hgen := (R.flow.regularPartSpacetime hI hIn hc).mul_sliceEDist_map_le_of_chart
      (s := s) (t := t) (Ψ t ht) (a := (solitonScale s : ℝ≥0∞)) hb0 ENNReal.coe_ne_top ?_ x x'
    · have h1 : Ψ t ht x = z := Subtype.ext ((hΨ t ht γ hγ s hs x hx).trans hz.symm)
      have h2 : Ψ t ht x' = z' := Subtype.ext ((hΨ t ht γ' hγ' s hs x' hx').trans hz'.symm)
      rw [h1, h2] at hgen
      exact hgen
    · intro ψ hψ p q σ hσ
      set w := ψ (p, σ) with hwdef
      set w' := ψ (q, σ) with hw'def
      have htw : ((w : R.flow.SpaceTime).time : ℝ) = s := (ψ.time_apply (p, σ)).trans hσ
      have htw' : ((w' : R.flow.SpaceTime).time : ℝ) = s := (ψ.time_apply (q, σ)).trans hσ
      have hneg : ((w : R.flow.SpaceTime).time : ℝ) < 0 := htw ▸ hs.1
      have hneg' : ((w' : R.flow.SpaceTime).time : ℝ) < 0 := htw' ▸ hs.1
      have hw0 : (w : R.flow.SpaceTime) = Γ w s := by
        have h1 := (hΓ w hneg).1
        rw [htw] at h1
        exact h1.symm
      have hw0' : (w' : R.flow.SpaceTime) = Γ w' s := by
        have h1 := (hΓ w' hneg').1
        rw [htw'] at h1
        exact h1.symm
      exact hLoc hn hcsr hΔ Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker hcomp hI hIn hc
        (Γ w) (Γ w') (hΓ w hneg).2 (hΓ w' hneg').2 s hs t ht ψ hψ p q σ hσ hw0 hw0'
        (Ψ t ht w) (Ψ t ht w') (hΨ t ht _ (hΓ w hneg).2 s hs w hw0)
        (hΨ t ht _ (hΓ w' hneg').2 s hs w' hw0')
  exact le_antisymm (key s hs t ht γ γ' hγ hγ' x x' z z' hx hx' hz hz')
    (key t ht s hs γ γ' hγ hγ' z z' x x' hz hz' hx hx')

/-- **`Thm1569DilationIsometryStatement` over Theorem 15.28(c) and the one-chart child**
(`thm1569DilationIsometry_of_scaling` with `thm1569FlowLengthScaling_of_children`). -/
theorem thm1569DilationIsometry_of_flowChartScaling {n Δ : ℕ}
    (h1528c : Thm1528LengthMetricStatement.{u} E n Δ)
    (hLoc : Thm1569FlowChartScalingStatement.{u} E n Δ) :
    Thm1569DilationIsometryStatement.{u} E n Δ :=
  thm1569DilationIsometry_of_scaling h1528c (thm1569FlowLengthScaling_of_children hLoc)

end RicciFlow.Bamler.Structure

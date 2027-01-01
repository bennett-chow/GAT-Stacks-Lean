/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569FlowBoxLiouvilleSplit
import RicciFlow.Bamler.Structure.Thm1569FlowMapJointContinuityProof

/-! # (b-ii-1) open map and (b-ii-2) local expansion of chart flow boxes (Theorem 15.69)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.69 (TeX l.5722–5724)
with (15.70) (TeX l.5585). Children of (b-ii) volume in `Thm1569FlowBoxLiouvilleSplit.lean`:

* **(b-ii-1)** `Thm1569FlowBoxOpenMapStatement'` is PROVED here (`thm1569FlowBoxOpenMap'`): near
  `Φ p` the points of the slice at `t` flow forward to time `t₂` with endpoint continuous at
  `Φ p` (`thm1569_flowMap_continuousAt`, run from `t` to `t₂`), so they land in the open set
  `c(U × times)`; by uniqueness of flow lines (`thm1569FlowsTo_eq`) and injectivity of `c'` they
  lie in `Φ(U)`.
* **(b-ii-2)** `Thm1569FlowBoxExpansionStatement'` is closed here over two named children
  (`thm1569FlowBoxExpansion'_of_children`):
  - (E1) `Thm1569FlowBoxForwardContractionStatement'`: near `Φ p` the forward flow map
    `Ψ : M'_{c'} → M'_c` from `t` to `t₂` is `C¹` with `Ψ^* g_{t₂} ≤ g_t` (the metric ODE);
  - (E2) `RiemannianEDistLocallyNonexpandingOfMetricLeStatement` (generic): a `C¹` map with
    `Ψ^* g ≤ h` on an open set is locally `1`-Lipschitz for the Riemannian distances.
  The glue: `Ψ ∘ Φ = id` near `p` by uniqueness of flow lines.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## (b-ii-1) open map -/

/-- **(b-ii-1) the flow map of a chart flow box is open.** -/
theorem thm1569FlowBoxOpenMap' {n Δ : ℕ} : Thm1569FlowBoxOpenMapStatement'.{u} E n Δ := by
  intro _ _ _ _ Y Z _ φ R C hZ _ x₀ hx₀ W _ _ _ _ hcompat t t₂ htt _ c h₂ c' h₁ V Φ hV hΦ hflow
    U hUV hU
  have hT : R.times = Iic 0 := hZ.2.1
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨p, hpU, rfl⟩
  obtain ⟨J, β₀, hJo, hJc, hJ0, hβ₀t₂, hβ₀t, hfl₀⟩ := hflow p (hUV hpU)
  have hs : t ∈ R.times := c'.times_subset h₁.1
  set κ : c'.Carrier → R.flow.Slice ⟨t, hs⟩ := c'.slice ⟨t, h₁.1⟩ with hκ
  obtain ⟨N, hN, G, hGc, hGy, hNG⟩ := thm1569_flowMap_continuousAt hT hx₀ hcompat (s := t)
    (s' := t₂) hs (y := κ (Φ p)) hJo (by rw [uIcc_of_le htt]; exact hJc) hJ0 hβ₀t hfl₀
  set O : Set R.flow.SpaceTime := c.toSpaceTime '' (U ×ˢ univ) with hO
  have hOo : IsOpen O := c.isOpenEmbedding_toSpaceTime.isOpenMap _ (hU.prod isOpen_univ)
  have hGO : G (κ (Φ p)) ∈ O := by
    rw [hGy, hβ₀t₂]
    exact ⟨(p, ⟨t₂, h₂.1⟩), ⟨hpU, mem_univ _⟩, rfl⟩
  have hGN : G ⁻¹' O ∈ 𝓝 (κ (Φ p)) := hGc.preimage_mem_nhds (hOo.mem_nhds hGO)
  have hκc : Continuous κ := c'.continuous_slice _
  refine mem_of_superset (hκc.continuousAt.preimage_mem_nhds (inter_mem hN hGN)) ?_
  rintro q ⟨hqN, hqO⟩
  obtain ⟨⟨a, σ⟩, ⟨haU, -⟩, haG⟩ := hqO
  obtain ⟨l, h, β, hlh, hlh0, hβt, hβfl, hβt₂⟩ := hNG (κ q) hqN
  have htime : ((β t₂).time : ℝ) = t₂ := (hβfl t₂ (hlh right_mem_uIcc)).1
  have hσ : (σ : ℝ) = t₂ := by
    have := congrArg (fun z : R.flow.SpaceTime => (z.time : ℝ)) haG
    simp only [RegularChart.toSpaceTime_time] at this
    rw [this, ← hβt₂, htime]
  have hσe : σ = ⟨t₂, h₂.1⟩ := Subtype.ext hσ
  subst hσe
  have hfl' : Thm1569FlowsTo R.flow (thm1569Potential R.flow n x₀) t t₂
      (c.toSpaceTime (a, ⟨t₂, h₂.1⟩)) (c'.toSpaceTime (q, ⟨t, h₁.1⟩)) :=
    ⟨Ioo l h, β, isOpen_Ioo, by rw [← uIcc_of_le htt]; exact hlh, hlh0, by rw [hβt₂, haG],
      hβt, hβfl⟩
  have he := (thm1569FlowsTo_eq hT hx₀ htt (hflow a (hUV haU)) hfl' (Or.inl rfl)).2
  have hq : Φ a = q := congrArg Prod.fst (c'.isOpenEmbedding_toSpaceTime.injective he)
  exact ⟨a, haU, hq⟩

/-! ## (b-ii-2) local expansion -/

variable (E) in
/-- **(E1) the forward flow map of `∂_𝔱 - ∇f` from `t` to `t₂` contracts the metric** (TeX
l.5722–5724 with (15.70), TeX l.5585). In the setting of (b), every `p ∈ V` has an open
neighbourhood `O` of `Φ p` in `M'_{c'}` and a map `Ψ : M'_{c'} → M'_c`, `C¹` on `O`, such that
`c'(q, t)` flows (forward, along `∂_𝔱 - ∇f`) to `c(Ψ q, t₂)` for `q ∈ O`, and
`g_{t₂}(dΨ w, dΨ w) ≤ g_t(w, w)` for `w ∈ T_q M'_{c'}`, `q ∈ O`.

*Why true.* Near `c'(Φ p, t)` the points of the slice at `t` flow forward to `t₂`
(`thm1569_flowMap_continuousAt` from `t` to `t₂`) and land in the chart `c`; in the charts
`c'`, `c` the flow is that of the smooth time-dependent field `-∇f`
(`exists_smooth_timeDependent_localFlow_fd`, glued along `[t, t₂]` by compatible charts), so `Ψ`
is smooth. With `∂_s g = -2 Ric` and (15.70) `Ric + ∇²f = g/(2τ)`, `τ = -s`
(`Thm1569SolitonEq`), the pull-backs `h_s = Ψ_s^* g_s` solve `∂_s h_s = h_s / s`, so
`Ψ^* g_{t₂} = (t₂/t) g_t ≤ g_t` as `t ≤ t₂ < 0`. Est. 150–200 lines (smooth dependence of the
glued chart flow ~80, metric ODE ~80). -/
def Thm1569FlowBoxForwardContractionStatement' (n Δ : ℕ) : Prop :=
  Thm1569FlowBoxSetting'.{u} E n Δ fun R x₀ t t₂ c h₂ c' h₁ V Φ =>
    ∀ p ∈ V, ∃ (O : Set c'.Carrier) (Ψ : c'.Carrier → c.Carrier), IsOpen O ∧ Φ p ∈ O ∧
      ContMDiffOn (𝓡 c'.dim) (𝓡 c.dim) 1 Ψ O ∧
      (∀ q ∈ O, Thm1569FlowsTo R.flow (thm1569Potential R.flow n x₀) t t₂
        (c.toSpaceTime (Ψ q, ⟨t₂, h₂.1⟩)) (c'.toSpaceTime (q, ⟨t, h₁.1⟩))) ∧
      ∀ q ∈ O, ∀ w : TangentSpace (𝓡 c'.dim) q,
        (c.metric t₂).inner (Ψ q) (mfderiv (𝓡 c'.dim) (𝓡 c.dim) Ψ q w)
            (mfderiv (𝓡 c'.dim) (𝓡 c.dim) Ψ q w) ≤
          (c'.metric t).inner q w w

/-- **(E2) generic: a `C¹` map with `Ψ^* g ≤ h` on an open set is locally `1`-Lipschitz for
the Riemannian distances.** Let `M`, `N` be Hausdorff smooth manifolds without boundary with
Riemannian metrics `g`, `h`, `O ⊆ N` open and `Ψ : N → M` `C¹` on `O` with
`g(dΨ w, dΨ w) ≤ h(w, w)` for `w ∈ T_q N`, `q ∈ O`. Then every `q ∈ O` has a neighbourhood `O'`
with `d_g(Ψ x, Ψ y) ≤ d_h(x, y)` for `x, y ∈ O'`.

*Why true.* Choose `r > 0` with the closed `d_h`-ball of radius `4r` about `q` inside `O`
(small Riemannian balls lie in a given neighbourhood: compare with the Euclidean metric in a
chart, and use that a compact chart ball is closed as `N` is Hausdorff), and `O'` the
`d_h`-ball of radius `r` (a neighbourhood: `d_h` is continuous). For `x, y ∈ O'` and a `C¹` path
`γ` from `x` to `y` of `h`-length `< d_h(x, y) + r < 3r`, `γ` stays in the `4r`-ball, so
`Ψ ∘ γ` is a `C¹` path from `Ψ x` to `Ψ y` (`edistOf_iInf`) of `g`-length at most that of `γ`
by the chain rule. Est. 120–160 lines. -/
def RiemannianEDistLocallyNonexpandingOfMetricLeStatement : Prop :=
  ∀ (m₁ m₂ : ℕ) (M N : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m₁)) M]
    [IsManifold (𝓡 m₁) ∞ M] [T2Space M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin m₂)) N] [IsManifold (𝓡 m₂) ∞ N] [T2Space N]
    (g : SmoothRiemannianMetric (𝓡 m₁) M) (h : SmoothRiemannianMetric (𝓡 m₂) N) (O : Set N)
    (Ψ : N → M), IsOpen O → ContMDiffOn (𝓡 m₂) (𝓡 m₁) 1 Ψ O →
    (∀ q ∈ O, ∀ w : TangentSpace (𝓡 m₂) q,
      g.inner (Ψ q) (mfderiv (𝓡 m₂) (𝓡 m₁) Ψ q w) (mfderiv (𝓡 m₂) (𝓡 m₁) Ψ q w) ≤
        h.inner q w w) →
    ∀ q ∈ O, ∃ O' ∈ 𝓝 q, ∀ x ∈ O', ∀ y ∈ O',
      riemannianEDistOf (I := 𝓡 m₁) g (Ψ x) (Ψ y) ≤ riemannianEDistOf (I := 𝓡 m₂) h x y

/-- **(b-ii-2) local expansion over (E1) and (E2).** Near `p ∈ V`, `Ψ ∘ Φ = id` by uniqueness of
flow lines (`thm1569FlowsTo_eq` at the common end `c'(Φ a, t)`, and injectivity of `c`), so
`d_{g_{t₂}}(a, b) = d_{g_{t₂}}(Ψ Φ a, Ψ Φ b) ≤ d_{g_t}(Φ a, Φ b)`. -/
theorem thm1569FlowBoxExpansion'_of_children {n Δ : ℕ}
    (hE1 : Thm1569FlowBoxForwardContractionStatement'.{u} E n Δ)
    (hE2 : RiemannianEDistLocallyNonexpandingOfMetricLeStatement.{u}) :
    Thm1569FlowBoxExpansionStatement'.{u} E n Δ := by
  intro _ hn hCS h3 Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker hcompat t t₂ htt ht₂ c h₂
    c' h₁ V Φ hV hΦ hflow p hp
  have hT : R.times = Iic 0 := hZ.2.1
  obtain ⟨O, Ψ, hOo, hpO, hΨs, hΨfl, hΨm⟩ := hE1 hn hCS h3 Y Z hlim φ R C hZ hW x₀ hx₀ W hB
    hsol hsc hker hcompat t t₂ htt ht₂ c h₂ c' h₁ V Φ hV hΦ hflow p hp
  obtain ⟨O', hO', hO'd⟩ := hE2 c.dim c'.dim c.Carrier c'.Carrier (c.metric t₂) (c'.metric t)
    O Ψ hOo hΨs hΨm (Φ p) hpO
  have hΦc : ContinuousAt Φ p := hΦ.continuousAt (hV.mem_nhds hp)
  have hinv : ∀ a ∈ V, Φ a ∈ O → Ψ (Φ a) = a := by
    intro a ha haO
    have he := (thm1569FlowsTo_eq hT hx₀ htt (hflow a ha) (hΨfl (Φ a) haO) (Or.inr rfl)).1
    exact (congrArg Prod.fst (c.isOpenEmbedding_toSpaceTime.injective he)).symm
  refine ⟨V ∩ Φ ⁻¹' (O ∩ O'), inter_mem (hV.mem_nhds hp)
    (hΦc.preimage_mem_nhds (inter_mem (hOo.mem_nhds hpO) hO')), inter_subset_left,
    fun a ha b hb => ?_⟩
  have h := hO'd (Φ a) ha.2.2 (Φ b) hb.2.2
  rwa [hinv a ha.1 ha.2.1, hinv b hb.1 hb.2.1] at h

/-- **(b-ii) volume over (E1), (E2) and (b-ii-3)** ((b-ii-1) proved, (b-ii-2) over (E1), (E2)). -/
theorem thm1569FlowBoxVolume'_of_contraction {n Δ : ℕ}
    (hE1 : Thm1569FlowBoxForwardContractionStatement'.{u} E n Δ)
    (hE2 : RiemannianEDistLocallyNonexpandingOfMetricLeStatement.{u})
    (hCoV : RiemannianVolumeLeImageOfLocallyExpandingStatement.{u}) :
    Thm1569FlowBoxVolumeStatement'.{u} E n Δ :=
  thm1569FlowBoxVolume'_of_children thm1569FlowBoxOpenMap'
    (thm1569FlowBoxExpansion'_of_children hE1 hE2) hCoV

end RicciFlow.Bamler.Structure

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueCenterFields
import RicciFlow.Bamler.Structure.LimitRowGlueCenterPerChart
import RicciFlow.Bamler.Structure.LimitRowSpacetimeGlueProof
import RicciFlow.Bamler.MetricFlow.RegularChartCoordImage
import DifferentialGeometry.Analysis.Calculus.MapConvergence.FiniteInjectivity

/-! # Injectivity of the reparametrizations on compacta, same times

Proves `LimitRowGlueCenterFieldsInjStatement E` (`LimitRowGlueCenterFields.lean`) from two
proved children:

* `lrgcfInj_offDiag`: two distinct points of `W_α` have neighbourhoods whose `Θ^α_k`-images are
  eventually disjoint (`ℛ*` is Hausdorff; local confinement `LrgcfLocal`);
* `lrgcfInj_diag`: every point of `W_α` has a neighbourhood on which `Θ^α_k` is eventually
  injective on same-time pairs. In a regular chart `(c, c')` with interior time, the joint map
  `(σ, z) ↦ (σ, Θ^{α,c,c'}_k(σ, z))` is `C¹`-close to the identity on a closed ball, hence
  injective (`MapCPConvergenceOn.eventually_injOn`), and `Θ^α_k` is read through it by the chart
  identity `LrgcfChartIdentity`; `Θ^{α,c,c'}_k → Prod.snd` uniformly keeps the values in the
  chart target, where `c'⁻¹` is injective.

The assembly covers `K × K` by finitely many such neighbourhoods (`IsCompact.induction_on`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Slicewise injectivity from `C¹` convergence of the joint map.** If `Θ_k → Prod.snd` in
`C¹` on a convex set `K ⊆ ℝ × V` and the `Θ_k` are eventually differentiable on `K`, then for
large `k` the slices `Θ_k(σ, ·)` are injective on `K`. -/
theorem lrgcfInj_joint_injOn {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K : Set (ℝ × V)} (hKc : Convex ℝ K) {Θ : ℕ → ℝ × V → V}
    (hconv : MapCPConvergenceOn K 1 Θ Prod.snd)
    (hdiff : ∀ᶠ k in atTop, ∀ q ∈ K, DifferentiableAt ℝ (Θ k) q) :
    ∀ᶠ k in atTop, ∀ (σ : ℝ) (z w : V), (σ, z) ∈ K → (σ, w) ∈ K →
      Θ k (σ, z) = Θ k (σ, w) → z = w := by
  set F : ℕ → ℝ × V → ℝ × V := fun k q => (q.1, Θ k q) with hF
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.1 hdiff
  have hFd : ∀ᶠ k in atTop, ∀ q ∈ K, DifferentiableAt ℝ (F k) q := by
    filter_upwards [hdiff] with k hk q hq
    exact differentiableAt_fst.prodMk (hk q hq)
  have hsub : ∀ k, (fun y => F k y - id y) = fun y => ((0 : ℝ), Θ k y - y.2) := by
    intro k
    funext y
    ext <;> simp [hF]
  have hFc : MapCPConvergenceOn K 1 F id := by
    intro ε hε
    obtain ⟨k₀, hk₀⟩ := hconv ε hε
    refine ⟨max k₀ k₁, fun k hk r hr q hq => ?_⟩
    have hb := hk₀ k (le_of_max_le_left hk) r hr q hq
    unfold mapDerivNorm at hb ⊢
    rw [hsub k]
    interval_cases r
    · rw [norm_iteratedFDeriv_zero] at hb ⊢
      simpa using hb
    · rw [norm_iteratedFDeriv_one] at hb ⊢
      have hG : DifferentiableAt ℝ (fun y : ℝ × V => Θ k y - y.2) q :=
        (hk₁ k (le_of_max_le_right hk) q hq).sub differentiableAt_snd
      rw [(differentiableAt_const (0 : ℝ)).fderiv_prodMk hG,
        ContinuousLinearMap.opNorm_prod, Prod.norm_mk]
      simpa using hb
  filter_upwards [MapCPConvergenceOn.eventually_injOn hFc hKc hFd] with k hk σ z w hz hw he
  have h := hk hz hw (by simp only [hF, he])
  exact (Prod.ext_iff.1 h).2

section Children

variable [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} {M : ℕ} {a : ℝ}
    {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
    {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
    {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)} {hR : R.times = Iic 0}
    {κ : ℕ → ℕ}

/-- **Child (off the diagonal).** If the members of the atlas lie in a Hausdorff subspace `S`,
two distinct points of `W_α` have neighbourhoods whose images under a locally confined family
`Θ^α_k` are eventually disjoint. -/
theorem lrgcfInj_offDiag (A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hR κ)
    {rp : A.ι → ℕ → R.flow.SpaceTime → R.flow.SpaceTime} (hloc : LrgcfLocal A rp)
    {S : Set R.flow.SpaceTime} [T2Space S] (hS : ∀ α, A.dom α ⊆ S) (α : A.ι)
    {x y : R.flow.SpaceTime} (hx : x ∈ A.dom α) (hy : y ∈ A.dom α) (hxy : x ≠ y) :
    ∃ U ∈ 𝓝 x, ∃ V ∈ 𝓝 y, ∀ᶠ k in atTop, ∀ x' ∈ U, ∀ y' ∈ V, rp α k x' ≠ rp α k y' := by
  obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := t2_separation
    (show (⟨x, hS α hx⟩ : S) ≠ ⟨y, hS α hy⟩ from fun h => hxy (congrArg Subtype.val h))
  obtain ⟨u', hu', rfl⟩ := isOpen_induced_iff.1 hu
  obtain ⟨v', hv', rfl⟩ := isOpen_induced_iff.1 hv
  obtain ⟨U, hU, Kx, -, -, hKx, hUx⟩ := hloc α x hx (u' ∩ A.dom α)
    (inter_mem (hu'.mem_nhds hxu) ((A.dom_open α).mem_nhds hx))
  obtain ⟨V, hV, Ky, -, -, hKy, hVy⟩ := hloc α y hy (v' ∩ A.dom α)
    (inter_mem (hv'.mem_nhds hyv) ((A.dom_open α).mem_nhds hy))
  refine ⟨U, hU, V, hV, ?_⟩
  filter_upwards [hUx, hVy] with k hk₁ hk₂ x' hx' y' hy' he
  have h₁ := hKx (hk₁ x' hx')
  have h₂ := hKy (hk₂ y' hy')
  rw [he] at h₁
  exact Set.disjoint_left.1 huv
    (show (⟨rp α k y', hS α h₁.2⟩ : S) ∈ Subtype.val ⁻¹' u' from h₁.1) h₂.1

/-- **Child (near the diagonal).** Every regular point `x ∈ W_α` at a time interior to the
times of `R` has a neighbourhood on which a family `Θ^α_k` with the chart identity, for good
chartwise centres, is eventually injective on same-time pairs. -/
theorem lrgcfInj_diag (A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hR κ)
    {Θ : A.ι → ∀ (c : R.flow.RegularChart)
      (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))),
      c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier →
      ℕ → ℝ × EuclideanSpace ℝ (Fin c.dim) → EuclideanSpace ℝ (Fin c.dim)}
    (hΘ : LrgcfThetaGood A Θ) {rp : A.ι → ℕ → R.flow.SpaceTime → R.flow.SpaceTime}
    (hid : LrgcfChartIdentity A Θ rp) (α : A.ι) {x : R.flow.SpaceTime} (hx : x ∈ A.dom α)
    (hreg : x ∈ R.flow.regularPart) (hnh : R.times ∈ 𝓝 (x.time : ℝ)) :
    ∃ U ∈ 𝓝 x, ∀ᶠ k in atTop, ∀ y ∈ U, ∀ y' ∈ U, (y.time : ℝ) = y'.time →
      rp α k y = rp α k y' → y = y' := by
  obtain ⟨c, p, hs, hint, hcx⟩ := exists_regularChart_interior hreg hnh
  set c' := chartAt (EuclideanSpace ℝ (Fin c.dim)) p with hc'def
  have hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier := chart_mem_atlas _ p
  have hp : p ∈ c'.source := mem_chart_source _ p
  set q₀ : ℝ × EuclideanSpace ℝ (Fin c.dim) := ((x.time : ℝ), c' p) with hq₀def
  have hq₀ : q₀ ∈ lrstChartRegion₀ c c' (A.dom α) := by
    refine ⟨hint, c'.map_source hp, fun h => ?_⟩
    have h' : c.toSpaceTime (p, ⟨x.time, h⟩) = x := hcx
    change c.toSpaceTime (c'.symm (c' p), ⟨x.time, h⟩) ∈ A.dom α
    rw [c'.left_inv hp, h']
    exact hx
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    (lrgcpc_eventually c c' (A.dom_open α) hq₀ (u := univ) univ_mem)
  set r : ℝ := ε / 3 with hrdef
  have hr : 0 < r := by positivity
  set Kc := Metric.closedBall q₀ r with hKcdef
  have hKcΩ : Kc ⊆ lrstChartRegion₀ c c' (A.dom α) := fun q hq => by
    have h := hball (lt_of_le_of_lt (Metric.mem_closedBall.1 hq) (by linarith))
    exact ⟨h.1, h.2.1, fun h' => (h.2.2 h').2⟩
  have hKc : IsCompact Kc := isCompact_closedBall q₀ r
  have hconv : MapCPConvergenceOn Kc 1 (Θ α c c' hc') Prod.snd :=
    hΘ.2.1 α c c' hc' Kc hKc hKcΩ 1
  have hdiff : ∀ᶠ k in atTop, ∀ q ∈ Kc, DifferentiableAt ℝ (Θ α c c' hc' k) q := by
    filter_upwards [hΘ.1 α c c' hc' Kc hKcΩ hKc] with k hk q hq
    exact (hk q hq).differentiableAt (by simp)
  have hunif : ∀ᶠ k in atTop, ∀ q ∈ Kc, dist q.2 (Θ α c c' hc' k q) < r :=
    Metric.tendstoUniformlyOn_iff.1
      (tendstoUniformlyOn_of_cPConvergence (hconv.mono_order (Nat.zero_le 1))) r hr
  have htarget : ∀ k, (∀ q ∈ Kc, dist q.2 (Θ α c c' hc' k q) < r) →
      ∀ q ∈ Kc, Θ α c c' hc' k q ∈ c'.target := by
    intro k hk q hq
    have hq' : dist q q₀ ≤ r := Metric.mem_closedBall.1 hq
    have h2 : dist q.2 (c' p) ≤ r := le_trans (le_max_right _ _) (by rwa [Prod.dist_eq] at hq')
    have h3 : dist (Θ α c c' hc' k q) (c' p) < ε := by
      linarith [hk q hq, dist_comm q.2 (Θ α c c' hc' k q),
        dist_triangle (Θ α c c' hc' k q) q.2 (c' p)]
    have hb : ((x.time : ℝ), Θ α c c' hc' k q) ∈ Metric.ball q₀ ε := by
      rw [Metric.mem_ball, Prod.dist_eq, dist_self]
      exact max_lt hε h3
    exact (hball hb).2.1
  refine ⟨c.toSpaceTime '' ((c'.source ∩ c' ⁻¹' Metric.ball (c' p) r) ×ˢ
      (Subtype.val ⁻¹' Ioo ((x.time : ℝ) - r) (x.time + r) : Set c.times)), ?_, ?_⟩
  · refine (c.isOpenEmbedding_toSpaceTime.isOpenMap _
      ((c'.isOpen_inter_preimage Metric.isOpen_ball).prod
        (isOpen_Ioo.preimage continuous_subtype_val))).mem_nhds ?_
    exact ⟨(p, ⟨x.time, hs⟩), ⟨⟨hp, Metric.mem_ball_self hr⟩,
      ⟨by linarith, by linarith⟩⟩, hcx⟩
  filter_upwards [lrgcfInj_joint_injOn (convex_closedBall q₀ r) hconv hdiff, hunif,
    hid α c c' hc' Kc hKcΩ hKc] with k hk hku hkc
  rintro _ ⟨⟨v, t⟩, ⟨⟨hv, hvb⟩, ht⟩, rfl⟩ _ ⟨⟨v', t'⟩, ⟨⟨hv', hvb'⟩, -⟩, rfl⟩ htime he
  have htt : t' = t := Subtype.ext htime.symm
  subst htt
  have hmem : ∀ w ∈ c'.source, c' w ∈ Metric.ball (c' p) r → ((t' : ℝ), c' w) ∈ Kc := by
    intro w _ hw
    rw [hKcdef, Metric.mem_closedBall, hq₀def, Prod.dist_eq]
    refine max_le ?_ (le_of_lt hw)
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hq := hmem v hv hvb
  have hq' := hmem v' hv' hvb'
  have e₁ := hkc _ hq t'.2
  have e₂ := hkc _ hq' t'.2
  rw [c'.left_inv hv] at e₁
  rw [c'.left_inv hv'] at e₂
  have he' : c.toSpaceTime (c'.symm (Θ α c c' hc' k ((t' : ℝ), c' v)), t') =
      c.toSpaceTime (c'.symm (Θ α c c' hc' k ((t' : ℝ), c' v')), t') := by
    rw [← e₁, ← e₂]
    exact he
  have hsymm : c'.symm (Θ α c c' hc' k ((t' : ℝ), c' v)) =
      c'.symm (Θ α c c' hc' k ((t' : ℝ), c' v')) :=
    congrArg Prod.fst (c.injective_toSpaceTime he')
  have hΘeq := congrArg c' hsymm
  rw [c'.right_inv (htarget k hku _ hq), c'.right_inv (htarget k hku _ hq')] at hΘeq
  have hzw := hk _ _ _ hq hq' hΘeq
  have hvv : v = v' := c'.injOn hv hv' hzw
  rw [hvv]

end Children

/-- **Injectivity of the reparametrizations on compacta, same times**
(`LimitRowGlueCenterFieldsInjStatement`). Cover `K × K` by finitely many products of
neighbourhoods from `lrgcfInj_diag` (on the diagonal) and `lrgcfInj_offDiag` (off it). -/
theorem limitRowGlueCenterFieldsInj : LimitRowGlueCenterFieldsInjStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ _ A Θ hΘ rp _ hid hloc α K hK hKα
  set S := limitRowStar Z φ R C M a hI hIn hcompat
  have hSreg : S ⊆ R.flow.regularPart :=
    limitRowStar_subset_regularPart hZ.2.1 hS hI hIn hcompat
  have hT2 : T2Space S := t2Space_of_subset hSreg
  have hP : ∀ᶠ k in atTop, ∀ z ∈ K ×ˢ K, (z.1.time : ℝ) = z.2.time →
      rp α k z.1 = rp α k z.2 → z.1 = z.2 := by
    refine (hK.prod hK).induction_on
      (p := fun W => ∀ᶠ k in atTop, ∀ z ∈ W, (z.1.time : ℝ) = z.2.time →
        rp α k z.1 = rp α k z.2 → z.1 = z.2) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun _ z hz => absurd hz (notMem_empty z)
    · intro s t hst ht
      filter_upwards [ht] with k hk z hz
      exact hk z (hst hz)
    · intro s t hs ht
      filter_upwards [hs, ht] with k h₁ h₂ z hz
      rcases hz with hz | hz
      exacts [h₁ z hz, h₂ z hz]
    · rintro ⟨x, y⟩ ⟨hx, hy⟩
      by_cases hxy : x = y
      · subst hxy
        have hxS : x ∈ S := A.dom_subset α (hKα hx)
        have hnh : R.times ∈ 𝓝 (x.time : ℝ) := by
          exact (congrArg (fun s : Set ℝ => s ∈ 𝓝 (x.time : ℝ)) hZ.2.1).mpr
            (Iic_mem_nhds hxS.1.2)
        obtain ⟨U, hU, hUe⟩ := lrgcfInj_diag A hΘ hid α (hKα hx) (hSreg hxS) hnh
        refine ⟨U ×ˢ U, mem_nhdsWithin_of_mem_nhds (prod_mem_nhds hU hU), ?_⟩
        filter_upwards [hUe] with k hk z hz
        exact hk z.1 hz.1 z.2 hz.2
      · obtain ⟨U, hU, V, hV, hUV⟩ :=
          lrgcfInj_offDiag A hloc (S := S) A.dom_subset α (hKα hx) (hKα hy) hxy
        refine ⟨U ×ˢ V, mem_nhdsWithin_of_mem_nhds (prod_mem_nhds hU hV), ?_⟩
        filter_upwards [hUV] with k hk z hz _ he
        exact absurd he (hk z.1 hz.1 z.2 hz.2)
  filter_upwards [hP] with k hk x hx y hy ht he
  exact hk (x, y) ⟨hx, hy⟩ ht he

end RicciFlow.Bamler.Structure

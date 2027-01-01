/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ChartGradientFlowUniformProof

/-! # Children (FL-b2) and (FL-b3) of the uniform chart gradient flow

Generic ODE and Riemannian-length facts for `chartGradientFlowUniform_of_children`
(`ChartGradientFlowUniformProof.lean`); no Bamler data enters.

* `timeDepBackwardChain` proves (FL-b2) `TimeDepBackwardChainStatement`: backward continuation
  by gluing local solutions at junctions `e < σ`, in steps of `r / 2`.
* `riemannianSpeedConfinement_of_lengthBound` proves (FL-b3)
  `RiemannianSpeedConfinementStatement` over the child `CurveEDistLeSpeedStatement`
  (distance between the endpoints of a curve with continuous velocity is at most
  `W · (b - a)` when its speed is at most `W` on `(a, b)`), by a first-exit argument from `σ`.
  The speed along the curve is continuous (`curveSpeed_continuousOn`), which gives the
  local Lipschitz bound needed to leave the infimum of the good set.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold Bundle DifferentialGeometry
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.Bamler.Structure

section Glue

variable {d : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]

/-- Gluing two integral curves at a junction `e`: `W` on `(a, e]`, `γ` on `[e, b)`, `W e = γ e`.
The glued curve is an integral curve on `(a, b)` (the one-sided derivatives at `e` agree). -/
theorem hasMFDerivAt_glue_at_junction (X : ℝ → (x : M) → TangentSpace (𝓡 d) x)
    (W γ : ℝ → M) {a e b : ℝ} (hagree : W e = γ e)
    (hW : ∀ t ∈ Ioc a e, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 d) W t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (W t))))
    (hγ : ∀ t ∈ Ico e b, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 d) γ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (γ t)))) :
    ∀ t ∈ Ioo a b, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 d) (fun s => if s ≤ e then W s else γ s) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (if t ≤ e then W t else γ t))) := by
  intro t ht
  rcases lt_trichotomy t e with hte | hte | hte
  · rw [ite_eq_left hte.le]
    refine (hW t ⟨ht.1, hte.le⟩).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hte] with s hs
    exact ite_eq_left (le_of_lt hs)
  · subst hte
    rw [ite_eq_left le_rfl]
    have hL : HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡 d) (fun s => if s ≤ t then W s else γ s) (Iic t) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (W t))) := by
      refine (hW t ⟨ht.1, le_rfl⟩).hasMFDerivWithinAt.congr_of_eventuallyEq ?_
        (ite_eq_left le_rfl)
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact ite_eq_left hs
    have hR : HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡 d) (fun s => if s ≤ t then W s else γ s) (Ici t) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (W t))) := by
      rw [hagree]
      refine (hγ t ⟨le_rfl, ht.2⟩).hasMFDerivWithinAt.congr_of_eventuallyEq ?_
        (by rw [ite_eq_left le_rfl, hagree])
      filter_upwards [self_mem_nhdsWithin] with s hs
      rcases eq_or_lt_of_le (mem_Ici.1 hs) with hst | hst
      · subst hst
        rw [ite_eq_left le_rfl, hagree]
      · exact ite_eq_right (not_le.2 hst)
    have hU := hL.union hR
    rw [Iic_union_Ici] at hU
    exact hasMFDerivWithinAt_univ.mp hU
  · rw [ite_eq_right (not_le.2 hte)]
    refine (hγ t ⟨hte.le, ht.2⟩).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hte] with s hs
    exact ite_eq_right (not_le.2 hs)

end Glue

/-- **(FL-b2) backward continuation under confinement.** -/
theorem timeDepBackwardChain : TimeDepBackwardChainStatement.{u} := by
  intro d M _ _ _ X τ σ r hτσ hr p K hpK hloc hconf
  have key : ∀ n : ℕ, ∃ ε > 0, ∃ γ : ℝ → M, γ σ = p ∧
      ∀ t ∈ Ioo (max τ (σ - ((n : ℝ) + 1) * (r / 2))) (σ + ε), HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 d) γ t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (γ t))) := by
    intro n
    induction n with
    | zero =>
      obtain ⟨W, hW0, hW⟩ := hloc σ ⟨hτσ.le, le_rfl⟩ p hpK
      refine ⟨r, hr, W, hW0, fun t ht => hW t ⟨?_, ht.2⟩⟩
      have h1 := le_max_right τ (σ - ((0 : ℕ) + 1 : ℝ) * (r / 2))
      have h2 := ht.1
      push_cast at h1 h2 ⊢
      linarith
    | succ k ih =>
      obtain ⟨ε, hε, γ, hγσ, hγ⟩ := ih
      set s : ℝ := max τ (σ - ((k : ℝ) + 1) * (r / 2)) with hs
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hsσ : s < σ := max_lt hτσ (by nlinarith)
      have hτs : τ ≤ s := le_max_left _ _
      set e : ℝ := min (s + r / 4) σ with he
      have hse : s < e := lt_min (by linarith) hsσ
      have heσ : e ≤ σ := min_le_right _ _
      have hes4 : e ≤ s + r / 4 := min_le_left _ _
      have hγe : γ e ∈ K := hconf s ⟨hτs, hsσ⟩ ε hε γ hγσ hγ e ⟨hse, heσ⟩
      obtain ⟨W, hWe, hW⟩ := hloc e ⟨hτs.trans hse.le, heσ⟩ (γ e) hγe
      have hglue := hasMFDerivAt_glue_at_junction X W γ (a := e - r) (b := σ + ε) hWe
        (fun t ht => hW t ⟨ht.1, by linarith [ht.2]⟩)
        (fun t ht => hγ t ⟨lt_of_lt_of_le hse ht.1, ht.2⟩)
      refine ⟨ε, hε, fun t => if t ≤ e then W t else γ t, ?_, fun t ht => hglue t ⟨?_, ht.2⟩⟩
      · by_cases hσe : σ ≤ e
        · have heq : e = σ := le_antisymm heσ hσe
          simp only [ite_eq_left hσe]
          rw [← heq, hWe, heq, hγσ]
        · simp only [ite_eq_right hσe]
          exact hγσ
      · have hmax : s ≤ max τ (σ - (((k + 1 : ℕ) : ℝ) + 1) * (r / 2)) + r / 2 := by
          push_cast
          refine max_le ?_ ?_
          · linarith [le_max_left τ (σ - ((k : ℝ) + 1 + 1) * (r / 2))]
          · linarith [le_max_right τ (σ - ((k : ℝ) + 1 + 1) * (r / 2))]
        linarith [ht.1]
  obtain ⟨n, hn⟩ := exists_nat_ge ((σ - τ) / (r / 2))
  have hn' : σ - ((n : ℝ) + 1) * (r / 2) ≤ τ := by
    rw [div_le_iff₀ (by positivity)] at hn
    nlinarith
  obtain ⟨ε, hε, γ, hγσ, hγ⟩ := key n
  refine ⟨ε, hε, γ, hγσ, fun t ht => hγ t ?_⟩
  rwa [max_eq_left hn']

/-- **Child of (FL-b3): length bound for a curve with continuous velocity** (generic). If
`γ` is differentiable on `[a, b]` with velocity `X u (γ u)` continuous in the tangent bundle and
`|γ'(u)|_h ≤ W` on `(a, b)`, then `d_h(γ a, γ b) ≤ W (b - a)`.

*Why true.* The velocity is continuous in the tangent bundle, so `γ` is `C¹` on `[a, b]`
(chart by chart, the coordinate derivative is the tangent-bundle trivialization of the
velocity); then `riemannianEDist_le_pathELength` bounds the distance by
`∫_{[a,b]} ‖γ'‖ₑ`, and `‖γ'(u)‖ₑ = ofReal √(h(X, X)) ≤ ofReal W` on `(a, b)`, a set of full
measure in `[a, b]`. -/
def CurveEDistLeSpeedStatement : Prop :=
  ∀ (d : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M] (h : SmoothRiemannianMetric (𝓡 d) M)
    (X : ℝ → (x : M) → TangentSpace (𝓡 d) x) (γ : ℝ → M) (a b W : ℝ), a ≤ b → 0 ≤ W →
    ContinuousOn (fun u => (⟨γ u, X u (γ u)⟩ : TangentBundle (𝓡 d) M)) (Icc a b) →
    (∀ u ∈ Icc a b, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 d) γ u
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X u (γ u)))) →
    (∀ u ∈ Ioo a b, h.inner (γ u) (X u (γ u)) (X u (γ u)) ≤ W ^ 2) →
    riemannianEDistOf h (γ a) (γ b) ≤ ENNReal.ofReal (W * (b - a))

/-- The squared speed `h(X, X)` along a curve with continuous velocity is continuous. -/
theorem curveSpeed_continuousOn {d : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (h : SmoothRiemannianMetric (𝓡 d) M) (X : ℝ → (x : M) → TangentSpace (𝓡 d) x)
    (γ : ℝ → M) (s : Set ℝ)
    (hc : ContinuousOn (fun u => (⟨γ u, X u (γ u)⟩ : TangentBundle (𝓡 d) M)) s) :
    ContinuousOn (fun u => h.inner (γ u) (X u (γ u)) (X u (γ u))) s := by
  intro u hu
  have hv := hc u hu
  have hf : ContinuousWithinAt γ s u := by
    simp only [FiberBundle.continuousWithinAt_totalSpace] at hv
    exact hv.1
  have hT : ContinuousWithinAt (fun m ↦ TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) (γ m)
      (h.inner (γ m) (X m (γ m)) (X m (γ m)))) s u :=
    (h.contMDiff.continuous.continuousAt.comp_continuousWithinAt hf).clm_bundle_apply₂
      (F₁ := EuclideanSpace ℝ (Fin d)) (F₂ := EuclideanSpace ℝ (Fin d)) hv hv
  simp only [FiberBundle.continuousWithinAt_totalSpace] at hT
  exact hT.2

/-- **(FL-b3) over its length-bound child**: first exit backward from `σ`. -/
theorem riemannianSpeedConfinement_of_lengthBound (hA : CurveEDistLeSpeedStatement.{u}) :
    RiemannianSpeedConfinementStatement.{u} := by
  intro d M _ _ _ h X p ρ V τ σ hρ hV hτσ hVρ γ hγσ hcont hder hspeed
  have hspc := curveSpeed_continuousOn h X γ (Icc τ σ) hcont
  set S : Set ℝ := {u | u ∈ Icc τ σ ∧ ∀ v ∈ Icc u σ, γ v ∈ riemannianBallOf h p ρ} with hS
  have hpB : p ∈ riemannianBallOf h p ρ := by
    change riemannianEDistOf h p p < ENNReal.ofReal ρ
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.2 hρ
  have hσS : σ ∈ S := ⟨⟨hτσ, le_rfl⟩, fun v hv => by
    rw [le_antisymm hv.2 hv.1, hγσ]; exact hpB⟩
  have hSbdd : BddBelow S := ⟨τ, fun u hu => hu.1.1⟩
  set m := sInf S with hm
  have hmσ : m ≤ σ := csInf_le hSbdd hσS
  have hτm : τ ≤ m := le_csInf ⟨σ, hσS⟩ (fun u hu => hu.1.1)
  have htail : ∀ v ∈ Ioc m σ, γ v ∈ riemannianBallOf h p ρ := by
    intro v hv
    obtain ⟨u, huS, huv⟩ := exists_lt_of_csInf_lt ⟨σ, hσS⟩ hv.1
    exact huS.2 v ⟨huv.le, hv.2⟩
  have hhalf : ∀ w ∈ Icc m σ, γ w ∈ riemannianClosedBallOf h p (ρ / 2) := by
    intro w hw
    have hA' := hA d M h X γ w σ V hw.2 hV
      (hcont.mono (Icc_subset_Icc (hτm.trans hw.1) le_rfl))
      (fun u hu => hder u ⟨hτm.trans (hw.1.trans hu.1), hu.2⟩)
      (fun u hu => hspeed u ⟨hτm.trans (hw.1.trans hu.1.le), hu.2.le⟩
        (htail u ⟨hw.1.trans_lt hu.1, hu.2.le⟩))
    rw [riemannianEDistOf_comm, hγσ] at hA'
    refine hA'.trans (ENNReal.ofReal_le_ofReal ?_)
    calc V * (σ - w) ≤ V * (σ - τ) :=
          mul_le_mul_of_nonneg_left (by linarith [hw.1]) hV
      _ ≤ ρ / 2 := hVρ
  have hmτ : m = τ := by
    by_contra hne
    have hτm' : τ < m := lt_of_le_of_ne hτm (Ne.symm hne)
    set c := h.inner (γ m) (X m (γ m)) (X m (γ m)) with hc
    have hc0 : 0 ≤ c := metric_inner_self_nonneg h (γ m) (X m (γ m))
    obtain ⟨δ, hδ, hδb⟩ := Metric.continuousWithinAt_iff.1 (hspc m ⟨hτm, hmσ⟩) 1 one_pos
    set W := Real.sqrt (c + 1) with hWdef
    have hW0 : 0 ≤ W := Real.sqrt_nonneg _
    have hW2 : W ^ 2 = c + 1 := Real.sq_sqrt (by linarith)
    set η := min (δ / 2) (ρ / (4 * (W + 1))) with hη
    have hη0 : 0 < η := lt_min (by linarith) (by positivity)
    have hηδ : η < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hηW : W * η < ρ / 2 := by
      have h1 : η ≤ ρ / (4 * (W + 1)) := min_le_right _ _
      have h2 : (W + 1) * η ≤ ρ / 4 := by
        calc (W + 1) * η ≤ (W + 1) * (ρ / (4 * (W + 1))) :=
              mul_le_mul_of_nonneg_left h1 (by linarith)
          _ = ρ / 4 := by field_simp
      nlinarith
    set v₀ := max τ (m - η) with hv₀
    have hv₀m : v₀ < m := max_lt hτm' (by linarith)
    have hv₀S : v₀ ∈ S := by
      refine ⟨⟨le_max_left _ _, hv₀m.le.trans hmσ⟩, fun v hv => ?_⟩
      rcases lt_or_ge m v with hmv | hvm
      · exact htail v ⟨hmv, hv.2⟩
      have hτv : τ ≤ v := (le_max_left _ _).trans hv.1
      have hmv' : m - v ≤ η := by linarith [le_max_right τ (m - η), hv.1]
      have hB := hA d M h X γ v m W hvm hW0
        (hcont.mono (Icc_subset_Icc hτv hmσ))
        (fun u hu => hder u ⟨hτv.trans hu.1, hu.2.trans hmσ⟩)
        (fun u hu => by
          have hdu := hδb (x := u) ⟨hτv.trans hu.1.le, hu.2.le.trans hmσ⟩
            (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2])
          rw [Real.dist_eq, abs_lt] at hdu
          rw [hW2]
          linarith [hdu.2])
      change riemannianEDistOf h p (γ v) < ENNReal.ofReal ρ
      calc riemannianEDistOf h p (γ v)
          ≤ riemannianEDistOf h p (γ m) + riemannianEDistOf h (γ m) (γ v) :=
            riemannianEDistOf_triangle h p (γ m) (γ v)
        _ ≤ ENNReal.ofReal (ρ / 2) + ENNReal.ofReal (W * (m - v)) := by
            gcongr
            · exact hhalf m ⟨le_rfl, hmσ⟩
            · rw [riemannianEDistOf_comm]; exact hB
        _ = ENNReal.ofReal (ρ / 2 + W * (m - v)) :=
            (ENNReal.ofReal_add (by linarith) (mul_nonneg hW0 (by linarith))).symm
        _ < ENNReal.ofReal ρ := by
            rw [ENNReal.ofReal_lt_ofReal_iff hρ]
            nlinarith
    exact absurd (csInf_le hSbdd hv₀S) (not_le.2 hv₀m)
  intro u hu
  exact hhalf u ⟨hmτ ▸ hu.1, hu.2⟩

/-- **(FL-b) over (FL-b1) and the length-bound child**: (FL-b2) and (FL-b3) are discharged. -/
theorem chartGradientFlowUniform_of_localFlow_lengthBound
    (h1 : TimeDepUniformLocalFlowStatement.{u}) (hA : CurveEDistLeSpeedStatement.{u}) :
    ChartGradientFlowUniformStatement.{u} :=
  chartGradientFlowUniform_of_children h1 timeDepBackwardChain
    (riemannianSpeedConfinement_of_lengthBound hA)

end RicciFlow.Bamler.Structure

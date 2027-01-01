/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairMeanSampling
import RicciFlow.Bamler.MetricFlow.PairTerminalModels
import RicciFlow.Bamler.MetricFlow.PairPastWindowModels
import RicciFlow.Topology.Order.CompactPastWindow
import RicciFlow.Analysis.Order.TerminalStrip
import RicciFlow.Order.TopSplitSampling
/-! # Actual finite nearby models on compact continuity sets -/
open Set Filter TopologicalSpace MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal
universe u v w
namespace Bamler.MetricFlowPair
private theorem transferNearbyModel {I : Set ℝ} (P : MetricFlowPair.{u} I)
    (s t q : P.times) (htq : t = q) (hst : s ≤ t) (hsq : s ≤ q) (a : ℝ≥0∞)
    (hmodel : ∃ e : Metric.CommonEmbedding (P.flow.Slice s) (P.flow.Slice t),
      (∫⁻ y, ∫⁻ x, edist (e.left x) (e.right y) ∂P.flow.kernel s t hst y
        ∂(P.conjugate.probability t : Measure _)) ≤ a) :
    ∃ e : Metric.CommonEmbedding (P.flow.Slice s) (P.flow.Slice q),
      (∫⁻ y, ∫⁻ x, edist (e.left x) (e.right y) ∂P.flow.kernel s q hsq y
        ∂(P.conjugate.probability q : Measure _)) ≤ a := by
  subst q
  exact hmodel

/-- On a compact continuity set of the original mean limit, choose ONE finite
set of actual times and ONE monotone forward sampler before a common sequence tail.
Every rounded slice has an actual nearby spatial model with small canonical cost.
A terminal strip handles retained greatest times; the compact remainder has a
positive top gap. Neither unrestricted Lemma7.9 nor an attained spatial infimum
is assumed. -/
theorem exists_eventual_finite_nearby_models
    {I : Set ℝ} {H V : NNReal} {b : ℝ → ℝ} {r : ℝ}
    (hI : OrdConnected I) (hbounded : BddAbove I) (hr : 0 < r)
    (hb : ∀ a ∈ Ioo (0 : ℝ) 1, 0 < b a)
    (P : ℕ → MetricFlowPair.{u} I) (hP : ∀ n, (P n).CompactnessBounds I H V b r)
    {K : Set I} (hK : IsCompact K) (D : I → ℝ) (hD : ContinuousOn D K)
    (hlim : ∀ t ∈ K, Tendsto (fun n => (P n).conjugate.meanDistance
      ⟨t, (hP n).fully t.2⟩) atTop (𝓝 (D t)))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ S : Finset I, (∀ t ∈ S, t ∈ K) ∧
      ∃ τ : K → (S : Set I), Monotone τ ∧
        ∃ hge : ∀ t : K, (t : I) ≤ (τ t : I),
        (∀ t : K, (t : I) ∈ S → (τ t : I) = t) ∧
        (∀ t : K, ((τ t : I) : ℝ) - (t : I) < δ) ∧
        ∀ᶠ n in atTop, ∀ t : K,
          ∃ e : Metric.CommonEmbedding
              ((P n).flow.Slice ⟨(t : I),(hP n).fully (t : I).2⟩)
              ((P n).flow.Slice ⟨(τ t : I),(hP n).fully (τ t : I).2⟩),
            (∫⁻ y, ∫⁻ x, edist (e.left x) (e.right y)
              ∂(P n).flow.kernel ⟨(t : I),(hP n).fully (t : I).2⟩
                ⟨(τ t : I),(hP n).fully (τ t : I).2⟩
                (hge t) y
              ∂((P n).conjugate.probability ⟨(τ t : I),(hP n).fully (τ t : I).2⟩ :
                Measure _)) ≤ ENNReal.ofReal (ε * r) := by
  obtain ⟨L,hL⟩ := hK.exists_normalized_past_depth (sSup I) hr
  have hle (t : I) : (t : ℝ) ≤ sSup I := le_csSup hbounded t.2
  by_cases htop : sSup I ∈ (Subtype.val : I → ℝ) '' K
  · obtain ⟨T,hTK,hT⟩ := htop
    have hTI : sSup I ∈ I := hT ▸ T.2
    obtain ⟨δT,hδT,hterm⟩ := exists_nearby_models_at_terminal H V b hb hε
    obtain ⟨a,ha,haδ,hstrip⟩ := hK.exists_eventual_terminal_strip
      (fun n t => (P n).conjugate.meanDistance ⟨t,(hP n).fully t.2⟩) D hD
      (tendstoUniformlyOn_mean_of_compactnessBounds hI hbounded P hP hK D hD hlim)
      T hTK (fun t _ => show (t : ℝ) ≤ T from (hle t).trans_eq hT.symm)
      (lt_min hδ (mul_pos hδT (sq_pos_of_pos hr))) (mul_pos hδT hr)
    let K₀ : Set I := {t | t ∈ K ∧ (t : ℝ) ≤ (T : ℝ) - a}
    have hK₀ : IsCompact K₀ := hK.inter_right (isClosed_le continuous_subtype_val continuous_const)
    have hgap : 0 < a / r ^ 2 := div_pos ha (sq_pos_of_pos hr)
    obtain ⟨δ₀,hδ₀,hpast⟩ := exists_nearby_models_on_past_window H V L hgap hε
    obtain ⟨S,hS,σ,_,hσge,hσmin,_,hσgap,hσmean⟩ :=
      exists_eventual_finite_mean_sampling hI hbounded P hP hK₀ D
        (hD.mono (fun _ ht => ht.1)) (fun t ht => hlim t ht.1)
        (lt_min hδ (mul_pos hδ₀ (sq_pos_of_pos hr))) (mul_pos hδ₀ hr)
    obtain ⟨U,hU,_,τ,hτ,hge,hfix,hbottom,htopτ⟩ := Finset.exists_least_future_with_top
      T hTK (fun t _ => show (t : ℝ) ≤ T from (hle t).trans_eq hT.symm)
      (show (T : ℝ) - a < T by linarith) S hS σ hσge hσmin
    refine ⟨U,hU,τ,hτ,hge,hfix,?_,?_⟩
    · intro t
      by_cases ht : ((t : I) : ℝ) ≤ (T : ℝ) - a
      · rw [hbottom t ht]
        exact (hσgap ⟨t,t.2,ht⟩).trans_le (min_le_left _ _)
      · rw [htopτ t (lt_of_not_ge ht)]
        have hh := haδ.trans (min_le_left _ _)
        linarith
    · filter_upwards [hstrip,hσmean] with n hn hmean
      intro t
      by_cases ht : ((t : I) : ℝ) ≤ (T : ℝ) - a
      · have heq := hbottom t ht
        have htarget := hS (σ ⟨t,t.2,ht⟩) (σ ⟨t,t.2,ht⟩).2
        have htime := (hσgap ⟨t,t.2,ht⟩).le.trans (min_le_right _ _)
        have hmean' := (hmean ⟨t,t.2,ht⟩).le
        have hup : ((σ ⟨t,t.2,ht⟩ : I) : ℝ) ≤ sSup I - (a / r ^ 2) * r ^ 2 := by
          rw [div_mul_cancel₀ _ (ne_of_gt (sq_pos_of_pos hr)),← hT]
          exact htarget.2
        have hh := hpast hI hbounded hr (P n) (hP n) t (σ ⟨t,t.2,ht⟩)
          (hσge ⟨t,t.2,ht⟩) (hL _ htarget.1) hup htime hmean'
        exact transferNearbyModel (P n) _ _ _
          (Subtype.ext (congrArg (Subtype.val : I → ℝ) heq.symm)) _ (hge t) _ hh
      · have ht' := lt_of_not_ge ht
        have heq := htopτ t ht'
        have htime : sSup I - (t : I) ≤ δT * r ^ 2 := by
          have hh := haδ.trans (min_le_right _ _)
          rw [← hT]
          linarith
        have hmean' : (P n).conjugate.meanDistance ⟨sSup I,(hP n).fully hTI⟩ -
            (P n).conjugate.meanDistance ⟨(t : I),(hP n).fully (t : I).2⟩ ≤ δT * r := by
          have hh := (hn t t.2 ht').le
          simpa only [hT] using hh
        have hh := hterm hr (P n) (hP n) hTI t (hle t) htime hmean'
        have heq' : (τ t : I) = (⟨sSup I,hTI⟩ : I) := heq.trans (Subtype.ext hT)
        have hv : ((τ t : I) : ℝ) = sSup I := congrArg Subtype.val heq'
        exact transferNearbyModel (P n) _ _ _ (Subtype.ext hv.symm) _ (hge t) _ hh
  · have hstrict (t : I) (ht : t ∈ K) : (t : ℝ) < sSup I := by
      apply lt_of_le_of_ne (hle t)
      intro he
      exact htop ⟨t,ht,he⟩
    obtain ⟨gap,hgap,hgapK⟩ := hK.exists_normalized_top_gap hr hstrict
    obtain ⟨δ₀,hδ₀,hpast⟩ := exists_nearby_models_on_past_window H V L hgap hε
    obtain ⟨S,hS,τ,hτ,hge,_,hfix,hgapτ,hmean⟩ :=
      exists_eventual_finite_mean_sampling hI hbounded P hP hK D hD hlim
        (lt_min hδ (mul_pos hδ₀ (sq_pos_of_pos hr))) (mul_pos hδ₀ hr)
    refine ⟨S,hS,τ,hτ,hge,hfix,fun t => (hgapτ t).trans_le (min_le_left _ _),?_⟩
    filter_upwards [hmean] with n hn
    intro t
    exact hpast hI hbounded hr (P n) (hP n) t (τ t) (hge t)
      (hL _ (hS (τ t) (τ t).2)) (hgapK _ (hS (τ t) (τ t).2))
      ((hgapτ t).le.trans (min_le_right _ _)) (hn t).le
end Bamler.MetricFlowPair

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.ODE.CompactFlowExistence
import RicciFlow.Analysis.ODE.ParametricRegularity
import RicciFlow.Geometry.Manifold.SmoothOpenDomainMapContinuity
import DifferentialGeometry.Analysis.ODE.Uniqueness

/-! Nearby solutions through a compact reference interval, constructed by actual localization. -/
noncomputable section
open Set Metric Filter Topology Function
open scoped NNReal ContDiff Manifold

namespace ParametricODE

universe u v
variable {P : Type v} {W E : Type u} [TopologicalSpace P]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A compact reference family in an open ODE domain produces nearby actual solutions through
its whole time interval, with open margins at both endpoints and every mixed jet on one domain. -/
theorem exists_continuation_near_compact_reference
    (F : P → ℝ → E → E) (ξ : P → W → E)
    {J : Set ℝ} {Ω : Set E} {W₀ K : Set W}
    (hJ : IsOpen J) (hΩ : IsOpen Ω) (hW₀ : IsOpen W₀)
    (hK : IsCompact K) (hKW : K ⊆ W₀)
    (hF : ∀ p, ContDiffOn ℝ ∞ (uncurry (F p)) (J ×ˢ Ω))
    (hFj : ∀ j, ContinuousOn (fun q : P × (ℝ × E) =>
      iteratedFDeriv ℝ j (uncurry (F q.1)) q.2) (univ ×ˢ (J ×ˢ Ω)))
    (hξ : ∀ p, ContDiffOn ℝ ∞ (ξ p) W₀)
    (hξj : ∀ j, ContinuousOn (fun q : P × W => iteratedFDeriv ℝ j (ξ q.1) q.2)
      (univ ×ˢ W₀))
    (p₀ : P) (b : ℝ) (hb : 0 ≤ b) (hIJ : Icc 0 b ⊆ J)
    (γ₀ : W → ℝ → E)
    (hγ₀c : ContinuousOn (uncurry γ₀) (K ×ˢ Icc 0 b))
    (hγ₀ : ∀ w ∈ K, IsIntegralCurveOn (γ₀ w) (F p₀) (Icc 0 b))
    (hγ₀init : ∀ w ∈ K, γ₀ w 0 = ξ p₀ w)
    (hγ₀stay : ∀ w ∈ K, ∀ t ∈ Icc 0 b, γ₀ w t ∈ Ω) :
    ∃ U : Set P, ∃ V : Set W, ∃ ε : ℝ,
      IsOpen U ∧ p₀ ∈ U ∧ IsOpen V ∧ K ⊆ V ∧ V ⊆ W₀ ∧ 0 < ε ∧ Ioo (-ε) (b + ε) ⊆ J ∧
      ∃ γ : U → W → ℝ → E,
        (∀ p w, w ∈ V → γ p w 0 = ξ p w) ∧
        (∀ p w, w ∈ V → ∀ t ∈ Ioo (-ε) (b + ε),
          HasDerivAt (γ p w) (F p t (γ p w t)) t ∧ (t, γ p w t) ∈ J ×ˢ Ω) ∧
        (∀ w ∈ K, ∀ t ∈ Icc 0 b, ∀ hp : p₀ ∈ U, γ ⟨p₀, hp⟩ w t = γ₀ w t) ∧
        (∀ p, ContDiffOn ℝ ∞ (fun q : ℝ × W => γ p q.2 q.1)
          (Ioo (-ε) (b + ε) ×ˢ V)) ∧
        (∀ j, ContinuousOn (fun q : U × (ℝ × W) =>
          iteratedFDeriv ℝ j (fun z => γ q.1 z.2 z.1) q.2)
          (univ ×ˢ (Ioo (-ε) (b + ε) ×ˢ V))) ∧
        ∃ D : TopologicalSpace.Opens (ℝ × W),
          (D : Set (ℝ × W)) = Ioo (-ε) (b + ε) ×ˢ V ∧
          ∃ H : U → C^∞⟮𝓘(ℝ, ℝ × W), D; 𝓘(ℝ, E),
            (⟨Ω, hΩ⟩ : TopologicalSpace.Opens E)⟯,
            (∀ p q, (H p q : E) = γ p q.val.2 q.val.1) ∧
            Continuous[_, SmoothManifoldMapTopology.topology] H := by
  classical
  let C₀ : Set (ℝ × E) :=
    (fun q : W × ℝ => (q.2, γ₀ q.1 q.2)) '' (K ×ˢ Icc 0 b)
  have hC₀ : IsCompact C₀ := (hK.prod isCompact_Icc).image_of_continuousOn
    (continuousOn_snd.prodMk hγ₀c)
  have hC₀D : C₀ ⊆ J ×ˢ Ω := by
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨hIJ hq.2, hγ₀stay q.1 hq.1 q.2 hq.2⟩
  obtain ⟨G, O, C, hO, hC₀O, hOD, hC, _, hGF, hGs, hGC, hGj⟩ :=
    exists_localized_family (hJ.prod hΩ) hC₀ hC₀D hF hFj
  have hGc : Continuous (fun q : P × (ℝ × E) => G q.1 q.2) := by
    simpa only [iteratedFDeriv_zero_apply, Function.comp_def] using
      (continuous_eval_const (0 : Fin 0 → ℝ × E)).comp (hGj 0)
  have hGd : Continuous (fun q : P × (ℝ × E) => fderiv ℝ (G q.1) q.2) := by
    apply ((continuousMultilinearCurryFin1 ℝ (ℝ × E) E).continuous.comp (hGj 1)).congr
    intro q
    apply ContinuousLinearMap.ext
    intro z
    simp only [Function.comp_apply, continuousMultilinearCurryFin1_apply,
      iteratedFDeriv_one_apply, Fin.snoc_zero]
  have hξc : ContinuousOn (fun q : P × W => ξ q.1 q.2) (univ ×ˢ W₀) := by
    simpa only [iteratedFDeriv_zero_apply, Function.comp_def] using
      (continuous_eval_const (0 : Fin 0 → W)).comp_continuousOn (hξj 0)
  let T : ℝ≥0 := ⟨b + 2, by positivity⟩
  have hT : (0 : ℝ≥0) < T := by change (0 : ℝ) < b + 2; linarith
  obtain ⟨U₀, V₀, hU₀, hV₀, hp₀, hKV₀, hV₀W, R₀, M, L, _, _, _, _, _,
    γ, hinit, _, hderiv, _, _⟩ := exists_family_of_compact_support
      (fun p t z => G p (t, z)) ξ p₀ hW₀ hK hKW hξc
      (fun p => (hGs p).of_le (by simp)) hGc hGd hC hGC T hT
  let γ' : U₀ → W → ℝ → E := fun p w t =>
    if hw : w ∈ V₀ then γ p ⟨w, hw⟩ t else 0
  have hinit' (p : U₀) (w : W) (hw : w ∈ V₀) : γ' p w 0 = ξ p w := by
    simpa only [γ', dite_eq_left hw] using hinit p ⟨w, hw⟩
  have hderiv' (p : U₀) (w : W) (hw : w ∈ V₀) (t : ℝ)
      (ht : t ∈ Ioo (-(T : ℝ)) T) : HasDerivAt (γ' p w) (G p (t, γ' p w t)) t := by
    simpa only [γ', dite_eq_left hw] using hderiv p ⟨w, hw⟩ t ht
  have hI0 : (0 : ℝ) ∈ Ioo (-(T : ℝ)) T := ⟨by exact neg_neg_of_pos hT, hT⟩
  have hCj (j : ℕ) : ContinuousOn
      (fun q : U₀ × (ℝ × E) => iteratedFDeriv ℝ j (G q.1) q.2)
      (univ ×ˢ (univ ×ˢ univ)) :=
    ((hGj j).comp (continuous_subtype_val.prodMap continuous_id)).continuousOn
  have hAj (j : ℕ) : ContinuousOn
      (fun q : U₀ × W => iteratedFDeriv ℝ j (ξ q.1) q.2) (univ ×ˢ V₀) :=
    (hξj j).comp (continuous_subtype_val.prodMap continuous_id).continuousOn
      (fun q hq => ⟨mem_univ _, hV₀W hq.2⟩)
  have hcγ := continuousOn_solution
    (v := fun (p : U₀) t z => G p (t, z))
    (a := fun (p : U₀) w => ξ p w) (γ := γ') hV₀ isOpen_Ioo (convex_Ioo _ _) hI0
    isOpen_univ isOpen_univ (subset_univ _)
    (fun p : U₀ => (hGs p).contDiffOn) hCj
    (fun p : U₀ => (hξ p).mono hV₀W) hAj hinit' hderiv'
    (fun _ _ _ _ _ => mem_univ _)
  have hIcc : Icc 0 b ⊆ Ioo (-(T : ℝ)) T := by
    intro t ht
    change -(b + 2) < t ∧ t < b + 2
    constructor <;> linarith [ht.1, ht.2]
  have href (w : W) (hw : w ∈ K) : EqOn (γ' ⟨p₀, hp₀⟩ w) (γ₀ w) (Icc 0 b) := by
    apply DifferentialGeometry.Analysis.ODE.IsIntegralCurveOn.eqOn_of_contDiffOn
      (f := fun t z => G p₀ (t, z))
      (fun t ht => (hderiv' ⟨p₀, hp₀⟩ w (hKV₀ hw) t (hIcc ht)).hasDerivWithinAt)
      ?_ ordConnected_Icc
      ((show ContDiff ℝ 1 (G p₀) from (hGs p₀).of_le (by simp)).contDiffOn)
      (show 0 ∈ Icc 0 b from ⟨le_rfl, hb⟩) ?_
    · intro t ht
      have heq := hGF p₀ (hC₀O ⟨(w, t), ⟨hw, ht⟩, rfl⟩)
      change G p₀ (t, γ₀ w t) = F p₀ t (γ₀ w t) at heq
      change HasDerivWithinAt (γ₀ w) (G p₀ (t, γ₀ w t)) (Icc 0 b) t
      rw [heq]
      exact hγ₀ w hw t ht
    · exact (hinit' ⟨p₀, hp₀⟩ w (hKV₀ hw)).trans (hγ₀init w hw).symm
  have hcgraph : ContinuousOn
      (fun q : U₀ × (W × ℝ) => (q.2.2, γ' q.1 q.2.1 q.2.2))
      (univ ×ˢ (V₀ ×ˢ Ioo (-(T : ℝ)) T)) :=
    continuousOn_snd.snd.prodMk
      (hcγ.comp (continuous_fst.prodMk (continuous_snd.snd.prodMk continuous_snd.fst)).continuousOn
        (fun q hq => ⟨mem_univ _, hq.2.2, hq.2.1⟩))
  obtain ⟨U₁, V, hU₁, hV, hp₁, hKV, ε, hε, hbox⟩ :=
    ContinuousOn.exists_open_prod_time_interval
      (H := fun (p : U₀) w t => (t, γ' p w t)) hcgraph
      (isOpen_univ.prod (hV₀.prod isOpen_Ioo)) hK hb
      (p := (⟨p₀, hp₀⟩ : U₀))
      (fun w hw t ht => ⟨mem_univ _, hKV₀ hw, hIcc ht⟩) hO (by
        intro w hw t ht
        rw [href w hw ht]
        exact hC₀O ⟨(w, t), ⟨hw, ht⟩, rfl⟩)
  let U : Set P := Subtype.val '' U₁
  have hU : IsOpen U := hU₀.isOpenMap_subtype_val U₁ hU₁
  have hpU : p₀ ∈ U := ⟨⟨p₀, hp₀⟩, hp₁, rfl⟩
  have hUU₀ : U ⊆ U₀ := by rintro _ ⟨p, _, rfl⟩; exact p.property
  let inc : U → U₀ := fun p => ⟨p, hUU₀ p.property⟩
  have hinc (p : U) : inc p ∈ U₁ := by
    obtain ⟨q, hq, heq⟩ := p.property
    have heqq : q = inc p := Subtype.ext heq
    exact heqq ▸ hq
  have hzero : (0 : ℝ) ∈ Ioo (-ε) (b + ε) := by constructor <;> linarith
  have hVV₀ : V ⊆ V₀ := fun w hw =>
    (hbox ⟨p₀, hp₀⟩ hp₁ w hw 0 hzero).1.2.1
  let Γ : U → W → ℝ → E := fun p => γ' (inc p)
  have hfinal (p : U) (w : W) (hw : w ∈ V) (t : ℝ)
      (ht : t ∈ Ioo (-ε) (b + ε)) :
      HasDerivAt (Γ p w) (F p t (Γ p w t)) t ∧ (t, Γ p w t) ∈ J ×ˢ Ω := by
    have hh := hbox (inc p) (hinc p) w hw t ht
    refine ⟨?_, hOD hh.2⟩
    have heq := hGF (p : P) hh.2
    change G (p : P) (t, Γ p w t) = F p t (Γ p w t) at heq
    rw [← heq]
    exact hderiv' (inc p) w hh.1.2.1 t hh.1.2.2
  have hfininit (p : U) (w : W) (hw : w ∈ V) : Γ p w 0 = ξ p w :=
    hinit' (inc p) w (hVV₀ hw)
  obtain ⟨δ₀, hδ₀, hδ₀J⟩ := Metric.isOpen_iff.mp hJ 0 (hIJ ⟨le_rfl, hb⟩)
  obtain ⟨δ₁, hδ₁, hδ₁J⟩ := Metric.isOpen_iff.mp hJ b (hIJ ⟨hb, le_rfl⟩)
  let η := min ε (min δ₀ δ₁)
  have hη : 0 < η := lt_min hε (lt_min hδ₀ hδ₁)
  have hηε : η ≤ ε := min_le_left _ _
  have hηI : Ioo (-η) (b + η) ⊆ Ioo (-ε) (b + ε) := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hIJ' : Ioo (-η) (b + η) ⊆ J := by
    intro t ht
    by_cases hleft : t < 0
    · apply hδ₀J
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg hleft]
      have hηδ : η ≤ δ₀ := (min_le_right _ _).trans (min_le_left _ _)
      linarith [ht.1]
    · by_cases hright : b < t
      · apply hδ₁J
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hright)]
        have hηδ : η ≤ δ₁ := (min_le_right _ _).trans (min_le_right _ _)
        linarith [ht.2]
      · exact hIJ ⟨le_of_not_gt hleft, le_of_not_gt hright⟩
  have hηzero : (0 : ℝ) ∈ Ioo (-η) (b + η) := by constructor <;> linarith
  have hsm (p : U) : ContDiffOn ℝ ∞ (fun q : ℝ × W => Γ p q.2 q.1)
      (Ioo (-η) (b + η) ×ˢ V) :=
    contDiffOn_solution hV isOpen_Ioo (convex_Ioo _ _) hηzero hJ hΩ hIJ'
      (fun p : U => hF p) (fun p : U => (hξ p).mono (hVV₀.trans hV₀W)) hfininit
      (fun p w hw t ht => (hfinal p w hw t (hηI ht)).1)
      (fun p w hw t ht => (hfinal p w hw t (hηI ht)).2.2) p
  have hjs (j : ℕ) : ContinuousOn (fun q : U × (ℝ × W) =>
      iteratedFDeriv ℝ j (fun z => Γ q.1 z.2 z.1) q.2)
      (univ ×ˢ (Ioo (-η) (b + η) ×ˢ V)) :=
    continuousOn_iteratedFDeriv_solution hV isOpen_Ioo (convex_Ioo _ _) hηzero hJ hΩ hIJ'
      (fun p : U => hF p)
      (fun k => (hFj k).comp (continuous_subtype_val.prodMap continuous_id).continuousOn
        (fun q hq => ⟨mem_univ _, hq.2⟩))
      (fun p : U => (hξ p).mono (hVV₀.trans hV₀W))
      (fun k => (hξj k).comp (continuous_subtype_val.prodMap continuous_id).continuousOn
        (fun q hq => ⟨mem_univ _, hVV₀.trans hV₀W hq.2⟩))
      hfininit (fun p w hw t ht => (hfinal p w hw t (hηI ht)).1)
      (fun p w hw t ht => (hfinal p w hw t (hηI ht)).2.2) j
  refine ⟨U, V, η, hU, hpU, hV, hKV, hVV₀.trans hV₀W, hη, hIJ', Γ, hfininit,
    (fun p w hw t ht => hfinal p w hw t (hηI ht)), ?_, hsm, hjs, ?_⟩
  · intro w hw t ht hp
    exact href w hw ht
  · let D : TopologicalSpace.Opens (ℝ × W) := ⟨Ioo (-η) (b + η) ×ˢ V, isOpen_Ioo.prod hV⟩
    let H (p : U) := SmoothManifoldMapTopology.ofContDiffOnCross D ⟨Ω, hΩ⟩
      (fun q => Γ p q.2 q.1) (hsm p)
      (fun q hq => (hfinal p q.2 hq.2 q.1 (hηI hq.1)).2.2)
    refine ⟨D, rfl, H, fun _ _ => rfl, ?_⟩
    apply SmoothManifoldMapTopology.continuous_ofContDiffOnCross
    intro j
    exact (hjs j).comp_continuous (continuous_id.prodMap continuous_subtype_val)
      (fun q => ⟨mem_univ _, q.2.property⟩)

/-- Arbitrary compact initial data in an open state domain have one common short-time family.
The compact image need not lie in a single ball contained in the state domain. -/
theorem exists_local_family_near_compact_initial
    (F : P → ℝ → E → E) (ξ : P → W → E)
    {J : Set ℝ} {Ω : Set E} {W₀ K : Set W}
    (hJ : IsOpen J) (hΩ : IsOpen Ω) (hW₀ : IsOpen W₀) (h0 : (0 : ℝ) ∈ J)
    (hK : IsCompact K) (hKW : K ⊆ W₀)
    (hF : ∀ p, ContDiffOn ℝ ∞ (uncurry (F p)) (J ×ˢ Ω))
    (hFj : ∀ j, ContinuousOn (fun q : P × (ℝ × E) =>
      iteratedFDeriv ℝ j (uncurry (F q.1)) q.2) (univ ×ˢ (J ×ˢ Ω)))
    (hξ : ∀ p, ContDiffOn ℝ ∞ (ξ p) W₀)
    (hξj : ∀ j, ContinuousOn (fun q : P × W => iteratedFDeriv ℝ j (ξ q.1) q.2)
      (univ ×ˢ W₀))
    (p₀ : P) (hξΩ : ∀ w ∈ K, ξ p₀ w ∈ Ω) :
    ∃ U : Set P, ∃ V : Set W, ∃ ε : ℝ,
      IsOpen U ∧ p₀ ∈ U ∧ IsOpen V ∧ K ⊆ V ∧ V ⊆ W₀ ∧ 0 < ε ∧ Ioo (-ε) ε ⊆ J ∧
      ∃ γ : U → W → ℝ → E,
        (∀ p w, w ∈ V → γ p w 0 = ξ p w) ∧
        (∀ p w, w ∈ V → ∀ t ∈ Ioo (-ε) ε,
          HasDerivAt (γ p w) (F p t (γ p w t)) t ∧ (t, γ p w t) ∈ J ×ˢ Ω) ∧
        (∀ p, ContDiffOn ℝ ∞ (fun q : ℝ × W => γ p q.2 q.1) (Ioo (-ε) ε ×ˢ V)) ∧
        (∀ j, ContinuousOn (fun q : U × (ℝ × W) =>
          iteratedFDeriv ℝ j (fun z => γ q.1 z.2 z.1) q.2) (univ ×ˢ (Ioo (-ε) ε ×ˢ V))) ∧
        ∃ D : TopologicalSpace.Opens (ℝ × W), (D : Set (ℝ × W)) = Ioo (-ε) ε ×ˢ V ∧
          ∃ H : U → C^∞⟮𝓘(ℝ, ℝ × W), D; 𝓘(ℝ, E),
            (⟨Ω, hΩ⟩ : TopologicalSpace.Opens E)⟯,
            (∀ p q, (H p q : E) = γ p q.val.2 q.val.1) ∧
            Continuous[_, SmoothManifoldMapTopology.topology] H := by
  have hIc : Icc (0 : ℝ) 0 ⊆ J := by simpa using h0
  have hcont : ContinuousOn (fun q : W × ℝ => ξ p₀ q.1) (K ×ˢ Icc 0 0) :=
    (hξ p₀).continuousOn.comp continuous_fst.continuousOn (fun _ hq => hKW hq.1)
  have hcurve (w : W) (_hw : w ∈ K) :
      IsIntegralCurveOn (fun _ => ξ p₀ w) (F p₀) (Icc 0 0) := by
    intro t _ht
    rw [hasDerivWithinAt_iff_hasFDerivWithinAt]
    apply HasFDerivWithinAt.of_subsingleton
    simp
  obtain ⟨U, V, ε, hU, hp, hV, hKV, hVW, hε, hI, γ, hi, hd, _, hs, hj, H⟩ :=
    exists_continuation_near_compact_reference F ξ hJ hΩ hW₀ hK hKW hF hFj hξ hξj
      p₀ 0 le_rfl hIc (fun w _ => ξ p₀ w) hcont hcurve (fun _ _ => rfl)
      (fun w hw _ _ => hξΩ w hw)
  exact ⟨U, V, ε, hU, hp, hV, hKV, hVW, hε, by simpa using hI, γ, hi,
    by simpa using hd, by simpa using hs, by simpa using hj, by simpa using H⟩

end ParametricODE

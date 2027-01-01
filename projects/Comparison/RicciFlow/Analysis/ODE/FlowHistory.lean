/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.ODE.FlowImage
import RicciFlow.Analysis.ODE.TransportPrimitive

/-!
# Actual histories on the full controlled flow image

The canonical inverse transports the literal anchored integral to the full
controlled image. Local actual history charts agree with this function by
ODE injectivity; their smoothness, all jets and physical transport equation
therefore hold throughout that image.
-/

noncomputable section
open Set Filter Topology Metric
open scoped ContDiff

namespace ParametricODE

/-- The actual history on a controlled flow image is smooth, has jointly
continuous jets, satisfies the physical transport equation, and restricts
along every trajectory to its literal anchored integral. The anchor may
be any point of the controlled interval, independently of time zero. -/
theorem transport_history_on_flow_image {P X F : Type*}
    [TopologicalSpace P] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {A : Set X} {I J : Set ℝ} {V : Set X}
    (hA : IsOpen A) (hI : IsOpen I) (hIconv : Convex ℝ I) (hzero : (0 : ℝ) ∈ I)
    (hJ : IsOpen J) (hV : IsOpen V) (hIJ : I ⊆ J)
    {v : P → ℝ → X → X}
    (hvs : ∀ p, ContDiffOn ℝ ∞ (Function.uncurry (v p)) (J ×ˢ V))
    (hvj : ∀ j, ContinuousOn
      (fun q : P × (ℝ × X) => iteratedFDeriv ℝ j (Function.uncurry (v q.1)) q.2)
      (univ ×ˢ (J ×ˢ V)))
    {γ : P → X → ℝ → X}
    (hinit : ∀ p w, w ∈ A → γ p w 0 = w)
    (hγ : ∀ p w, w ∈ A → ∀ t ∈ I, HasDerivAt (γ p w) (v p t (γ p w t)) t)
    (hstay : ∀ p w, w ∈ A → ∀ t ∈ I, γ p w t ∈ V)
    (τ : ℝ) (hτ : τ ∈ I)
    {f : P → (ℝ × X) → F}
    (hfs : ∀ p, ContDiffOn ℝ ∞ (f p) (J ×ˢ V))
    (hfj : ∀ j, ContinuousOn (fun q : P × (ℝ × X) =>
      iteratedFDeriv ℝ j (f q.1) q.2) (univ ×ˢ (J ×ˢ V))) :
    let Φ : P → (ℝ × X) → (ℝ × X) := fun p z => (z.1, γ p z.2 z.1)
    let Ω : P → Set (ℝ × X) := fun p => Φ p '' (I ×ˢ A)
    let G : P → (ℝ × X) → (ℝ × X) := fun p => Function.invFunOn (Φ p) (I ×ˢ A)
    let H : P → (ℝ × X) → F := fun p y =>
      ∫ s in τ..(G p y).1, f p (s, γ p (G p y).2 s)
    IsOpen {q : P × (ℝ × X) | q.2 ∈ Ω q.1} ∧
      (∀ p, ContDiffOn ℝ ∞ (H p) (Ω p)) ∧
      (∀ j, ContinuousOn (fun q : P × (ℝ × X) => iteratedFDeriv ℝ j (H q.1) q.2)
        {q | q.2 ∈ Ω q.1}) ∧
      (∀ p, ∀ y ∈ Ω p, fderiv ℝ (H p) y (1, v p y.1 y.2) = f p y) ∧
      (∀ p, ∀ w ∈ A, ∀ t ∈ I,
        H p (t, γ p w t) = ∫ s in τ..t, f p (s, γ p w s)) := by
  let Φ : P → (ℝ × X) → (ℝ × X) := fun p z => (z.1, γ p z.2 z.1)
  let Ω : P → Set (ℝ × X) := fun p => Φ p '' (I ×ˢ A)
  let G : P → (ℝ × X) → (ℝ × X) := fun p => Function.invFunOn (Φ p) (I ×ˢ A)
  let H : P → (ℝ × X) → F := fun p y =>
    ∫ s in τ..(G p y).1, f p (s, γ p (G p y).2 s)
  obtain ⟨ho, _, _, _, hleft⟩ := invFunOn_transportMap_smoothOn_image
    hA hI hIconv hzero hJ hV hIJ hvs hvj hinit hγ hstay
  have hlocal (q : P × (ℝ × X)) (hq : q.2 ∈ Ω q.1) :
      ∃ U : Set P, ∃ W : Set (ℝ × X), IsOpen U ∧ q.1 ∈ U ∧ IsOpen W ∧ q.2 ∈ W ∧
        (∀ p ∈ U, ContDiffOn ℝ ∞ (H p) W) ∧
        (∀ j, ContinuousOn (fun z : P × (ℝ × X) => iteratedFDeriv ℝ j (H z.1) z.2)
          (U ×ˢ W)) ∧
        (∀ p ∈ U, ∀ y ∈ W, fderiv ℝ (H p) y (1, v p y.1 y.2) = f p y) := by
    obtain ⟨z, hz, he⟩ := hq
    obtain ⟨U, hp, W, hw, _, L, hL, hLs, hLj, hPDE⟩ :=
      exists_common_transport_primitive_at hA hI hIconv hzero τ hτ hJ hV hIJ
        hvs hvj hinit hγ hstay hfs hfj q.1 hz.1 hz.2
    let K : P → (ℝ × X) → F := fun p y =>
      ∫ s in τ..(L p y).1, f p (s, γ p (L p y).2 s)
    have heG (p : P) (hp : p ∈ U) (y : ℝ × X) (hy : y ∈ W) : G p y = L p y := by
      have h := hL p hp y hy
      have hΦ : Φ p (L p y) = y := Prod.ext h.2.1 h.2.2
      exact (congrArg (G p) hΦ).symm.trans (hleft p (L p y) h.1)
    have heH (p : P) (hp : p ∈ U) (y : ℝ × X) (hy : y ∈ W) : H p y = K p y := by
      dsimp only [H, K]
      rw [heG p hp y hy]
    have hgerm (p : P) (hp : p ∈ U) (y : ℝ × X) (hy : y ∈ W) :
        H p =ᶠ[𝓝 y] K p := by
      filter_upwards [W.isOpen.mem_nhds hy] with z hz
      exact heH p hp z hz
    refine ⟨U, W, U.isOpen, hp, W.isOpen, ?_, ?_, ?_, ?_⟩
    · exact he ▸ hw
    · intro p hp
      exact (hLs p hp).congr (heH p hp)
    · intro j
      apply continuousOn_iff_continuous_domRestrict.mpr
      have hjc := (hLj j).comp
        (((continuous_fst.comp continuous_subtype_val).subtype_mk
          (fun z : (U : Set P) ×ˢ (W : Set (ℝ × X)) => z.property.1)).prodMk
          ((continuous_snd.comp continuous_subtype_val).subtype_mk
            (fun z : (U : Set P) ×ˢ (W : Set (ℝ × X)) => z.property.2)))
      apply hjc.congr
      intro z
      exact ((hgerm z.1.1 z.property.1 z.1.2 z.property.2).iteratedFDeriv ℝ j).eq_of_nhds.symm
    · intro p hp y hy
      rw [(hgerm p hp y hy).fderiv_eq]
      exact hPDE p hp y hy
  refine ⟨ho, ?_, ?_, ?_, ?_⟩
  · intro p y hy
    obtain ⟨U, W, _, hp, hW, hyW, hs, _⟩ := hlocal (p, y) hy
    exact ((hs p hp).contDiffAt (hW.mem_nhds hyW)).contDiffWithinAt
  · intro j q hq
    obtain ⟨U, W, hU, hp, hW, hy, _, hj, _⟩ := hlocal q hq
    exact ((hj j).continuousAt ((hU.prod hW).mem_nhds ⟨hp, hy⟩)).continuousWithinAt
  · intro p y hy
    obtain ⟨U, W, _, hp, _, hyW, _, _, hd⟩ := hlocal (p, y) hy
    exact hd p hp y hyW
  · intro p w hw t ht
    change (∫ s in τ..(G p (Φ p (t, w))).1,
      f p (s, γ p (G p (Φ p (t, w))).2 s)) = _
    have he : G p (Φ p (t, w)) = (t, w) := hleft p (t, w) ⟨ht, hw⟩
    rw [he]

/-- Along an actual trajectory, the physical transport equation and one
zero anchor determine the literal finite history. This uniqueness statement
needs only first derivatives and continuity of the forcing along the curve;
no transverse chart, global injectivity, or smooth extension is assumed. -/
theorem eq_integral_along_solution_of_transport_equation {X F : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {I : Set ℝ} (hc : OrdConnected I) {a : ℝ} (ha : a ∈ I)
    {γ v : ℝ → X} (hγ : ∀ t ∈ I, HasDerivAt γ (v t) t)
    {K f : (ℝ × X) → F}
    (hK : ∀ t ∈ I, DifferentiableAt ℝ K (t, γ t))
    (hf : ContinuousOn (fun t => f (t, γ t)) I)
    (hPDE : ∀ t ∈ I, fderiv ℝ K (t, γ t) (1, v t) = f (t, γ t))
    (hzero : K (a, γ a) = 0) {t : ℝ} (ht : t ∈ I) :
    K (t, γ t) = ∫ s in a..t, f (s, γ s) := by
  have hd (s : ℝ) (hs : s ∈ I) :
      HasDerivAt (fun u => K (u, γ u)) (f (s, γ s)) s := by
    rw [← hPDE s hs]
    exact (hK s hs).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hγ s hs))
  simpa only [hzero, zero_add] using
    intervalIntegral.eqOn_primitive_of_hasDerivAt hc ha hf hd ht

end ParametricODE

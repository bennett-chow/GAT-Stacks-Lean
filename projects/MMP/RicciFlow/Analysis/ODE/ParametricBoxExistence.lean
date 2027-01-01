/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.ODE.UniformExistence
import RicciFlow.Analysis.ODE.ParametricRegularity
import RicciFlow.Geometry.Manifold.SmoothOpenDomainMapContinuity

/-! Quantitative common-box existence with all actual mixed jets and smooth-map continuity. -/
noncomputable section
open Set Metric Topology Function
open scoped NNReal ContDiff Manifold

namespace ParametricODE

universe u v
variable {P : Type v} {W E : Type u} [TopologicalSpace P]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Strict escape control produces a common actual ODE family and a continuous family of
bundled smooth maps. No regularity of an already supplied solution is an input. -/
theorem exists_smooth_solution_on_box
    (F : P → ℝ → E → E) (ξ : P → W → E)
    (J : TopologicalSpace.Opens ℝ) (Ω : TopologicalSpace.Opens E)
    (A : TopologicalSpace.Opens W) (z₀ : E) (R R₀ M L T : ℝ≥0) (hT : 0 < T)
    (hbox : Icc (-(T : ℝ)) T ×ˢ closedBall z₀ R ⊆ (J : Set ℝ) ×ˢ Ω)
    (hescape : (M : ℝ) * T < R - R₀)
    (hF : ∀ p, ContDiffOn ℝ ∞ (uncurry (F p)) ((J : Set ℝ) ×ˢ Ω))
    (hFj : ∀ j, ContinuousOn (fun q : P × (ℝ × E) =>
      iteratedFDeriv ℝ j (uncurry (F q.1)) q.2) (univ ×ˢ ((J : Set ℝ) ×ˢ Ω)))
    (hξ : ∀ p, ContDiffOn ℝ ∞ (ξ p) A)
    (hξj : ∀ j, ContinuousOn (fun q : P × W => iteratedFDeriv ℝ j (ξ q.1) q.2)
      (univ ×ˢ A))
    (hinit : ∀ p w, w ∈ A → ξ p w ∈ closedBall z₀ R₀)
    (hM : ∀ p, ∀ t ∈ Icc (-(T : ℝ)) T, ∀ z ∈ closedBall z₀ R, ‖F p t z‖ ≤ M)
    (hL : ∀ p, ∀ t ∈ Icc (-(T : ℝ)) T, ∀ z ∈ closedBall z₀ R,
      ‖fderiv ℝ (F p t) z‖ ≤ L) :
    ∃ γ : P → W → ℝ → E,
      (∀ p w, w ∈ A → γ p w 0 = ξ p w) ∧
      (∀ p w, w ∈ A → ∀ t ∈ Ioo (-(T : ℝ)) T,
        HasDerivAt (γ p w) (F p t (γ p w t)) t) ∧
      (∀ p w, w ∈ A → ∀ t ∈ Icc (-(T : ℝ)) T, ‖γ p w t - z₀‖ ≤ R₀ + M * |t|) ∧
      (∀ p w, w ∈ A → ∀ t, γ p w t ∈ closedBall z₀ R) ∧
      (∀ p, ContDiffOn ℝ ∞ (fun q : ℝ × W => γ p q.2 q.1)
        (Ioo (-(T : ℝ)) T ×ˢ A)) ∧
      (∀ j, ContinuousOn (fun q : P × (ℝ × W) =>
        iteratedFDeriv ℝ j (fun z => γ q.1 z.2 z.1) q.2)
        (univ ×ˢ (Ioo (-(T : ℝ)) T ×ˢ A))) ∧
      ∃ H : P → C^∞⟮𝓘(ℝ, ℝ × W),
        (⟨Ioo (-(T : ℝ)) T ×ˢ (A : Set W), isOpen_Ioo.prod A.isOpen⟩ :
          TopologicalSpace.Opens (ℝ × W)); 𝓘(ℝ, E), Ω⟯,
        (∀ p q, (H p q : E) = γ p q.val.2 q.val.1) ∧
        Continuous[_, SmoothManifoldMapTopology.topology] H := by
  classical
  have hzero : (0 : ℝ) ∈ Icc (-(T : ℝ)) T := ⟨by exact neg_nonpos.mpr T.coe_nonneg, T.coe_nonneg⟩
  have hI : Ioo (-(T : ℝ)) T ⊆ (J : Set ℝ) := fun t ht =>
    (hbox (show (t, z₀) ∈ Icc (-(T : ℝ)) T ×ˢ closedBall z₀ R from
      ⟨Ioo_subset_Icc_self ht, mem_closedBall_self R.coe_nonneg⟩)).1
  have hstate : closedBall z₀ R ⊆ (Ω : Set E) := fun z hz =>
    (hbox (show ((0 : ℝ), z) ∈ Icc (-(T : ℝ)) T ×ˢ closedBall z₀ R from
    ⟨hzero, hz⟩)).2
  have hd (p : P) (t : ℝ) (ht : t ∈ Icc (-(T : ℝ)) T)
      (z : E) (hz : z ∈ closedBall z₀ R) : DifferentiableAt ℝ (F p t) z := by
    have hx : (t, z) ∈ Icc (-(T : ℝ)) T ×ˢ closedBall z₀ R := ⟨ht, hz⟩
    have hc := (hF p).contDiffAt ((J.isOpen.prod Ω.isOpen).mem_nhds (hbox hx))
    exact (hc.comp z (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  obtain ⟨γ, hi, _, he, hb, hs, _⟩ := exists_solution_family_of_bounds F
    (fun (p : P) (w : A) => ξ p w) z₀ R R₀ M L T hT hescape.le
    (fun p w => hinit p w w.property)
    (fun p z hz => (hF p).continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn (fun t ht => hbox ⟨ht, hz⟩))
    hd hM hL
  let Γ : P → W → ℝ → E := fun p w t => if hw : w ∈ A then γ p ⟨w, hw⟩ t else 0
  have hi' (p : P) (w : W) (hw : w ∈ A) : Γ p w 0 = ξ p w := by
    simpa only [Γ, dite_eq_left hw] using hi p ⟨w, hw⟩
  have he' (p : P) (w : W) (hw : w ∈ A) (t : ℝ) (ht : t ∈ Ioo (-(T : ℝ)) T) :
      HasDerivAt (Γ p w) (F p t (Γ p w t)) t := by
    simpa only [Γ, dite_eq_left hw] using he p ⟨w, hw⟩ t ht
  have hs' (p : P) (w : W) (hw : w ∈ A) (t : ℝ) : Γ p w t ∈ closedBall z₀ R := by
    simpa only [Γ, dite_eq_left hw] using hs p ⟨w, hw⟩ t
  have hi0 : (0 : ℝ) ∈ Ioo (-(T : ℝ)) T := ⟨neg_neg_of_pos hT, hT⟩
  have hsmooth (p : P) : ContDiffOn ℝ ∞ (fun q : ℝ × W => Γ p q.2 q.1)
      (Ioo (-(T : ℝ)) T ×ˢ A) :=
    contDiffOn_solution A.isOpen isOpen_Ioo (convex_Ioo _ _) hi0 J.isOpen Ω.isOpen hI
      hF hξ hi' he' (fun p w hw t _ => hstate (hs' p w hw t)) p
  have hj (j : ℕ) : ContinuousOn (fun q : P × (ℝ × W) =>
      iteratedFDeriv ℝ j (fun z => Γ q.1 z.2 z.1) q.2)
      (univ ×ˢ (Ioo (-(T : ℝ)) T ×ˢ A)) :=
    continuousOn_iteratedFDeriv_solution A.isOpen isOpen_Ioo (convex_Ioo _ _) hi0
      J.isOpen Ω.isOpen hI hF hFj hξ hξj hi' he'
      (fun p w hw t _ => hstate (hs' p w hw t)) j
  refine ⟨Γ, hi', he', ?_, hs', hsmooth, hj, ?_⟩
  · intro p w hw t ht
    simpa only [Γ, dite_eq_left hw] using hb p ⟨w, hw⟩ t ht
  · let D : TopologicalSpace.Opens (ℝ × W) :=
      ⟨Ioo (-(T : ℝ)) T ×ˢ (A : Set W), isOpen_Ioo.prod A.isOpen⟩
    let H (p : P) := SmoothManifoldMapTopology.ofContDiffOnCross D Ω
      (fun q => Γ p q.2 q.1) (hsmooth p)
      (fun q hq => hstate (hs' p q.2 hq.2 q.1))
    refine ⟨H, fun _ _ => rfl, ?_⟩
    apply SmoothManifoldMapTopology.continuous_ofContDiffOnCross
    intro j
    exact (hj j).comp_continuous (continuous_id.prodMap continuous_subtype_val)
      (fun q => ⟨mem_univ _, q.2.property⟩)

/-- The escape estimate places every restricted closed-time image in an explicit compact
closed ball strictly inside the controlled state ball. -/
theorem compact_escape_image {α : ℝ → E} {z₀ : E} {R R₀ M T T' : ℝ}
    (hM : 0 ≤ M) (hTT' : T ≤ T') (hmargin : R₀ + M * T' < R)
    (hbound : ∀ t ∈ Icc (-T') T', ‖α t - z₀‖ ≤ R₀ + M * |t|) :
    MapsTo α (Icc (-T) T) (closedBall z₀ (R₀ + M * T)) ∧
      IsCompact (closedBall z₀ (R₀ + M * T)) ∧
      closedBall z₀ (R₀ + M * T) ⊆ ball z₀ R := by
  refine ⟨?_, isCompact_closedBall _ _, ?_⟩
  · intro t ht
    rw [mem_closedBall_iff_norm]
    have htt' : t ∈ Icc (-T') T' := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact (hbound t htt').trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (abs_le.mpr ht) hM))
  · intro x hx
    rw [mem_ball_iff_norm]
    have hm : R₀ + M * T < R := lt_of_le_of_lt
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hTT' hM)) hmargin
    exact (mem_closedBall_iff_norm.mp hx).trans_lt hm

end ParametricODE

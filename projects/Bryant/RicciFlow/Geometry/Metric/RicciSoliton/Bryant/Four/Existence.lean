/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Four.Tip.Distance
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Four.Phase.Seed
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Four.Phase.Overlap
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Four.Continuation
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Four.SignedExtension
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Four.Tail.Estimates
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Profile.ClassicalNormalization

/-! # Existence of the normalized four-dimensional Bryant soliton

We use the radial ansatz of Bryant, with the sign convention of Chow et al.,
*The Ricci Flow: Techniques and Applications*, Part I, Chapter 1, §4. A smooth
squared-distance germ determines positive Hamilton energy. In physical distance the
pair `(b′,1/b)` continues by the smooth forward ODE at that energy. Uniqueness on
an open overlap identifies the metric and the potential with the tip construction.
Strict curvature signs and the derivative estimates are preserved before scaling. -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
open BryantFour DifferentialGeometry.Geometry.Riemannian
namespace BryantBlueprint

/-- An actual pair of classical four-dimensional profiles, with its own Hamilton scale. -/
theorem exists_classical_bryant_profiles :
    ∃ (b F : ℝ → ℝ) (H : ℝ), ClassicalBryantProfiles b F H := by
  obtain ⟨A, B, d, e, hd, he, hA, hB, hA₀, hl, hv, htip⟩ := exists_distance_tip
  let l := radialProfileWarping A
  let v := tipPotential B
  have hsub : Ioo (0 : ℝ) e ⊆ Ioo (-e) e := fun _ hx =>
    ⟨(neg_lt_zero.mpr he).trans hx.1, hx.2⟩
  obtain ⟨H, hH, hlocal⟩ := Phase.exists_energy_of_distance he (hl.mono hsub) (hv.mono hsub)
    (fun r hr => by
      obtain ⟨h₁, h₂, h₃, h₄, h₅, _⟩ := htip r hr
      exact ⟨h₁, h₂, h₃, h₄, h₅⟩)
    (fun r hr => (htip r hr).2.2.2.2.2)
  let a := e / 2
  have ha : a ∈ Ioo 0 e := ⟨half_pos he, half_lt_self he⟩
  let q : ℝ → ℝ × ℝ := fun r => (deriv l r, 1 / l r)
  have hseed := htip a ha
  obtain ⟨u, hu, huq, hode⟩ := Phase.exists_extension hH ha q (fun r hr => (hlocal r hr).2.1)
    hseed.2.1 hseed.2.2.1 (one_div_pos.mpr hseed.1)
    ((hlocal a ha).2.2.1.trans_lt hseed.2.2.2.1)
  let c := (a + e) / 2
  have hc : c ∈ Ioo a e := ⟨by dsimp [c]; linarith [ha.2], by dsimp [c]; linarith [ha.2]⟩
  obtain ⟨W, T, hW, hT, hWval, hTc, hTval, htail⟩ := exists_tail_profiles
    (c := c) hH (v c) hu (fun r hr => by
      obtain ⟨h₁, h₂, _, h₃, h₄⟩ := hode r hr
      exact ⟨h₁, h₂, h₃, h₄⟩)
  have hwEq : EqOn l W (Ioo a e) := by
    intro r hr
    rw [hWval, huq hr]
    simp [q]
  have hFsub : Ioo a e ⊆ Ioo 0 e := fun r hr => ⟨ha.1.trans hr.1, hr.2⟩
  have hfEq : EqOn v T (Ioo a e) := by
    apply isOpen_Ioo.eqOn_of_deriv_eq isPreconnected_Ioo
      ((hv.mono (hFsub.trans hsub)).differentiableOn (by simp))
      (hT.differentiable (by simp)).differentiableOn _ hc hTc.symm
    intro r hr
    rw [hTval, huq hr]
    exact (hlocal r (hFsub hr)).1
  obtain ⟨b, hb, hbo, hbg, hbt⟩ := exists_signed_extension ha.1 ha.2
    (σ := -1) (by norm_num) hl hW (fun r => by simp [radialProfileWarping]) hwEq
  obtain ⟨F, hF, hFe, hFg, hFt⟩ := exists_signed_extension ha.1 ha.2
    (σ := 1) (by norm_num) hv hT.contDiffOn (fun r => by simp [tipPotential]) hfEq
  have laws (r : ℝ) (hr : 0 < r) : DistanceLaws b F H r := by
    by_cases hr' : r < e
    · have hm : r ∈ Ioo 0 e := ⟨hr, hr'⟩
      obtain ⟨hp, hs, _, hcc, _, hrad, htan⟩ := htip r hm
      have h : DistanceLaws l v H r :=
        ⟨hp, hs, hcc, hrad, htan, (hlocal r hm).2.2.2⟩
      exact h.congr (hbg r (hsub hm)) (hFg r (hsub hm))
    · have hm : r ∈ Ioi a := ha.2.trans_le (le_of_not_gt hr')
      exact (htail r hm).congr (hbt r hm) (hFt r hm)
  have hzero : (0 : ℝ) ∈ Ioo (-e) e := ⟨neg_lt_zero.mpr he, he⟩
  have hsq : (0 : ℝ) ^ 2 ∈ Ioo (-d) d := by simpa using And.intro (neg_lt_zero.mpr hd) hd
  have h₁ : deriv b 0 = 1 := by
    rw [(hbg 0 hzero).deriv_eq,
      (tipWarp_deriv ((hA.contDiffAt (isOpen_Ioo.mem_nhds hsq)).differentiableAt (by simp))).deriv]
    simp [radialProfileSlope, hA₀]
  have h₀ : deriv F 0 = 0 := by
    rw [(hFg 0 hzero).deriv_eq, (tipPotential_deriv
      ((hB.contDiffAt (isOpen_Ioo.mem_nhds hsq)).differentiableAt (by simp))).deriv]
    simp
  have hgerm : SmoothSquareGerms b F :=
    ⟨A, B, d, hd, hA, hB, (hbg 0 hzero).and (hFg 0 hzero)⟩
  have hrad := fun r hr => (laws r hr).radial
  have htan := fun r hr => (laws r hr).tangential
  have hham := fun r hr => (laws r hr).hamilton
  have hp := fun r hr => (laws r hr).pos
  have hs := fun r hr => (laws r hr).slope_pos
  have hcc := fun r hr => (laws r hr).concave
  exact ⟨b, F, H, hb, hF, (fun r => by simpa using hbo r),
    (fun r => by simpa using hFe r), hgerm, h₁,
    hp, hs, hcc, hrad, htan, hham, radialBounds_of_steady hb hF h₁ h₀ hp hs hcc hrad htan hham⟩

/-- The normalized four-dimensional Bryant reference exists without an external model input.
The metric, potential, signed distance profiles, and estimates all arise from a single tip. -/
theorem exists_normalized_bryant : Nonempty BryantModel := by
  obtain ⟨b, F, H, h⟩ := exists_classical_bryant_profiles
  obtain ⟨m, _, _⟩ := h.normalized_model
  exact ⟨m⟩

end BryantBlueprint

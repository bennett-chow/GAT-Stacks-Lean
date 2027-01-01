/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550LineSliceDerivBoundChildren
import RicciFlow.Bamler.Structure.SpacetimeLipschitzSmoothingProof

/-! # Theorem 15.50 (v): the slice-derivative bound, over its children

Proves `Thm1550LineSliceDerivBoundStatement` (`Thm1550LineTruncSlopeDerivChildren.lean`) over
the children of `Thm1550LineSliceDerivBoundChildren.lean`
(`thm1550LineSliceDerivBound_of_children`), and proves child (c),
`Thm1550LineCutGradPairingStatement` (`thm1550LineCutGradPairing_proved`), so that the node
rests on children (a) and (b) only (`thm1550LineSliceDerivBound_of_two_children`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

/-- The cutoff weight of a `[0, 1]`-valued function lies in `[0, 1]`. -/
theorem elc1550CutWeight_mem_Icc {I : Set ℝ} {F : MetricFlow.{u} I} {w : F.regularPart → ℝ}
    (hw : ∀ x, w x ∈ Icc (0 : ℝ) 1) (x : F.SpaceTime) : elc1550CutWeight F w x ∈ Icc (0 : ℝ) 1 := by
  unfold elc1550CutWeight
  split_ifs with hx
  · exact hw _
  · exact ⟨le_rfl, zero_le_one⟩

/-- **Child (c), proved.** `|∇η_r · ∇y∞_l| ≤ (|C₀|/r) 1_{0<η_r<1}` in regular charts. -/
theorem thm1550LineCutGradPairing_proved : Thm1550LineCutGradPairingStatement.{u} := by
  intro R hI' hIn' hcompat' C₀ Rad η hcd a k yinf hgram l r hr u c hc hsl p
  obtain ⟨-, -, hcut⟩ := hcd
  obtain ⟨hb1, -, -, hb3, -⟩ := hcut r (by exact_mod_cast hr)
  set g := c.metric u with hg
  set f : c.Carrier → ℝ := fun q =>
    elc1550CutWeight R.flow (η (r : ℝ)) (c.toSpaceTime (q, ⟨u, hc.1⟩)) with hf
  set v := gradientFun g (fun q => yinf l (c.toSpaceTime (q, ⟨u, hc.1⟩))) p with hv
  have hvv : g.inner p v v = 1 := by
    have := hgram c u hc.1 hsl l l p
    rw [ite_eq_left rfl] at this
    exact this
  -- the local smooth extension of `η_r ∘ c` from (b3)
  have hB := hb3 c.toRegularPartChart ⟨c, rfl⟩ (p, ⟨u, hc⟩)
  have hB' : HasGradientTimeBoundsAt c.toRegularPartChart (p, ⟨u, hc⟩) (η (r : ℝ))
      (C₀ / (r : ℝ)) (C₀ / (r : ℝ) ^ 2) := hB
  obtain ⟨w, W, hW, hwW, hweq⟩ := hB'.1
  have hfw : (fun y => w (y, u)) =ᶠ[𝓝 p] f := by
    have hpre : ∀ᶠ y in 𝓝 p, (y, u) ∈ W :=
      (Continuous.prodMk continuous_id continuous_const :
        Continuous fun y : c.Carrier => (y, u)).continuousAt.preimage_mem_nhds hW
    filter_upwards [hpre] with y hy
    have h1 := hweq (y, ⟨u, hc⟩) hy
    have hreg : c.toSpaceTime (y, ⟨u, hc.1⟩) ∈ R.flow.regularPart := (hsl y).1
    simp only [hf, elc1550CutWeight, dite_eq_left hreg]
    rw [h1]
    exact congrArg (η (r : ℝ)) (Subtype.ext rfl)
  have hinner : g.inner p (gradientFun g f p) v = mvfderiv (𝓡 c.dim) f p v :=
    inner_gradientFun g f p v
  have hxreg : c.toSpaceTime (p, ⟨u, hc.1⟩) ∈ R.flow.regularPart := (hsl p).1
  have hfp : f p = η (r : ℝ) ⟨_, hxreg⟩ := by
    simp only [hf, elc1550CutWeight, dite_eq_left hxreg]
  unfold thm1550LineSlopeWeight
  rw [dite_eq_left hxreg]
  split_ifs with hint
  · -- the transition region: `(b3)` and `|∇y∞_l| = 1`
    have hb : |mvfderiv (𝓡 c.dim) f p v| ≤ C₀ / (r : ℝ) * Real.sqrt (g.inner p v v) := by
      have h0 := hB'.abs_mvfderiv_le hW hwW hweq v
      rw [← mvfderiv_congr_of_eventuallyEq hfw]
      exact h0
    rw [hvv, Real.sqrt_one, mul_one] at hb
    rw [hinner]
    refine ENNReal.ofReal_le_ofReal (hb.trans ?_)
    exact div_le_div_of_nonneg_right (le_abs_self C₀) (by positivity)
  · -- `η_r ∈ {0, 1}`: an extremum of a `[0, 1]`-valued function
    have hmem : ∀ q, f q ∈ Icc (0 : ℝ) 1 := fun q => elc1550CutWeight_mem_Icc (hb1 ·) _
    have hd : MDifferentiableAt (𝓡 c.dim) 𝓘(ℝ, ℝ) f p :=
      (mdifferentiableAt_slice hW hwW).congr_of_eventuallyEq hfw.symm
    have hzero : gradientFun g f p = 0 := by
      rcases (hb1 ⟨_, hxreg⟩).1.lt_or_eq with h0 | h0
      · have h1 : η (r : ℝ) ⟨_, hxreg⟩ = 1 := by
          by_contra hne
          exact hint ⟨h0, lt_of_le_of_ne (hb1 _).2 hne⟩
        refine gradientFun_eq_zero_of_isLocalMax g (Eventually.of_forall fun q => ?_) hd
        rw [hfp, h1]
        exact (hmem q).2
      · refine gradientFun_eq_zero_of_isLocalMin g (Eventually.of_forall fun q => ?_) hd
        rw [hfp, ← h0]
        exact (hmem q).1
    rw [hzero]
    simp

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The slice-derivative bound over children (a)–(c).** -/
theorem thm1550LineSliceDerivBound_of_children (k : ℕ)
    (hA : Thm1550LineSliceContinuityStatement.{u} E k)
    (hB : Thm1550LineSliceGreenBoundStatement.{u} E k)
    (hC : Thm1550LineCutGradPairingStatement.{u}) :
    Thm1550LineSliceDerivBoundStatement.{u} E k := by
  intro _ Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv hgram hhess htime
    htie hker hI' hIn' hcompat' C₀ Rad η hcd t hat ht0 l α β hαβ γ hreg hLip hlin hder τ hτ hτa
    δ hδ r hr σ hσ
  refine ⟨hA Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv hgram hhess
    htime htie hker hI' hIn' hcompat' C₀ Rad η hcd t hat ht0 l α β hαβ γ hreg hLip hlin hder τ
    hτ hτa δ hδ r hr σ hσ, fun s hs => ?_⟩
  obtain ⟨d, hd, hbd⟩ := hB Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv
    hgram hhess htime htie hker hI' hIn' hcompat' C₀ Rad η hcd t hat ht0 l α β hαβ γ hreg hLip
    hlin hder τ hτ hτa δ hδ r hr σ hσ s hs
  refine ⟨d, hd, fun hu hut => ?_⟩
  refine (hbd hu hut (thm1550LineSlopeWeight R.flow (η (r : ℝ)) (|C₀| / r))
    (fun c hc hsl p => hC R hI' hIn' hcompat' C₀ Rad η hcd a yinf hgram l r hr _ c hc hsl p)).trans
    (le_of_eq ?_)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext z
  simp only [thm1550LineSlopeDensity, thm1550LineSlopeWeight]
  split_ifs with h1 h2
  · exact mul_comm _ _
  · simp
  · simp

/-- **The slice-derivative bound over children (a) and (b)**, child (c) being proved. -/
theorem thm1550LineSliceDerivBound_of_two_children (k : ℕ)
    (hA : Thm1550LineSliceContinuityStatement.{u} E k)
    (hB : Thm1550LineSliceGreenBoundStatement.{u} E k) :
    Thm1550LineSliceDerivBoundStatement.{u} E k :=
  thm1550LineSliceDerivBound_of_children k hA hB thm1550LineCutGradPairing_proved

end RicciFlow.Bamler.Structure

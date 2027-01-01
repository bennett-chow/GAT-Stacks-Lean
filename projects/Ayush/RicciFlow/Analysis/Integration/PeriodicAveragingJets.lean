/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.PeriodicAveraging
import RicciFlow.Analysis.Integration.IntervalParameterJets

/-!
# Quantitative periodic averaging for actual parameter derivatives

The estimate applies to genuine derivatives of the actual oscillatory and
averaged integrals. Parameter jets are constructed by compact integration;
no derivative in either integration variable is required.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace intervalIntegral
open DifferentialGeometry.Integral.Measure
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Actual parameter derivatives through a fixed finite order satisfy the same
averaging error bound, uniformly on every parameter set with the stated common
slow-variable Lipschitz bound. Both output regularity and integral interchange
are constructed from finite parameter regularity and continuous actual jets. -/
theorem norm_iteratedFDeriv_slow_fast_sub_average_le
    (G : E → ℝ → ℝ → F) {ell k L : ℝ} (hell : 0 ≤ ell) (hk : 0 < k) (hL : 0 ≤ L)
    {n : ℕ} (hn : k * ell = n) {U P : Set E} (hU : IsOpen U) (hPU : P ⊆ U)
    {m q : ℕ} (hq : q ≤ m)
    (hG : ∀ x ∈ Icc (0 : ℝ) ell, ∀ ξ, ContDiffOn ℝ m (fun p => G p x ξ) U)
    (hjets : ∀ j ≤ m, ContinuousOn
      (fun z : E × (ℝ × ℝ) => iteratedFDeriv ℝ j (fun p => G p z.2.1 z.2.2) z.1)
      (U ×ˢ (Icc (0 : ℝ) ell ×ˢ univ)))
    (hper : ∀ p ∈ U, ∀ x ∈ Icc (0 : ℝ) ell, Function.Periodic (G p x) 1)
    (hLip : ∀ p ∈ P, ∀ x ∈ Icc (0 : ℝ) ell, ∀ y ∈ Icc (0 : ℝ) ell, ∀ ξ,
      ‖iteratedFDeriv ℝ q (fun p => G p x ξ) p -
        iteratedFDeriv ℝ q (fun p => G p y ξ) p‖ ≤ L * |x - y|) :
    ContDiffOn ℝ m (fun p => ∫ x in (0 : ℝ)..ell, G p x (k * x)) U ∧
    ContDiffOn ℝ m (fun p => ∫ x in (0 : ℝ)..ell, ∫ ξ in (0 : ℝ)..1, G p x ξ) U ∧
    ∀ p ∈ P,
      ‖iteratedFDeriv ℝ q (fun p => ∫ x in (0 : ℝ)..ell, G p x (k * x)) p -
        iteratedFDeriv ℝ q
          (fun p => ∫ x in (0 : ℝ)..ell, ∫ ξ in (0 : ℝ)..1, G p x ξ) p‖ ≤ ell * L / k := by
  have hjosc (j : ℕ) (hj : j ≤ m) : ContinuousOn
      (fun z : E × ℝ => iteratedFDeriv ℝ j (fun p => G p z.2 (k * z.2)) z.1)
      (U ×ˢ Icc (0 : ℝ) ell) :=
    (hjets j hj).comp
      (continuous_fst.prodMk (continuous_snd.prodMk
        (continuous_const.mul continuous_snd))).continuousOn
      (fun z hz => ⟨hz.1, hz.2, mem_univ _⟩)
  have ho := contDiffOn_intervalIntegral_and_jets hell hU (fun p x => G p x (k * x))
    (fun x hx => hG x hx (k * x)) hjosc
  have ha := contDiffOn_rectangleIntegral_and_jets hell zero_le_one hU
    (fun p z => G p z.1 z.2) (fun z hz => hG z.1 hz.1 z.2)
    (fun j hj => (hjets j hj).mono
      (prod_mono subset_rfl (prod_mono subset_rfl (subset_univ _))))
  refine ⟨ho.1, ha.1, ?_⟩
  intro p hp
  let J : ℝ → ℝ → E [×q]→L[ℝ] F :=
    fun x ξ => iteratedFDeriv ℝ q (fun p => G p x ξ) p
  have hc : ContinuousOn (Function.uncurry J) (Icc (0 : ℝ) ell ×ˢ univ) :=
    (hjets q hq).comp (continuous_const.prodMk continuous_id).continuousOn
      (fun z hz => ⟨hPU hp, hz⟩)
  have hJper (x : ℝ) (hx : x ∈ Icc (0 : ℝ) ell) : Function.Periodic (J x) 1 := by
    intro ξ
    have he : (fun p => G p x (ξ + 1)) =ᶠ[𝓝 p] (fun p => G p x ξ) := by
      filter_upwards [hU.mem_nhds (hPU hp)] with p hp
      exact hper p hp x hx ξ
    exact (he.iteratedFDeriv ℝ q).eq_of_nhds
  rw [(ho.2 q hq p (hPU hp)).2, (ha.2 q hq p (hPU hp)).2]
  exact norm_slow_fast_integral_sub_average_le J hk hL hn hc hJper (hLip p hp)

end intervalIntegral

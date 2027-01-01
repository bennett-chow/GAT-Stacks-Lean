/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketSoliton
import RicciFlow.VolumeDichotomy.ClosedTangentDistinguishedPotentialTransport
import DifferentialGeometry.Analysis.Calculus.Derivative.Curve
import Mathlib.Analysis.Calculus.MeanValue

/-! # Transport of the actual entropy-calibrated tangent potential

The time parameter is physical chart time. This is distinct from the pole-motion
parameter in signed kernel transport on a frozen earlier slice. The potential
is constant along any genuine local curve with velocity minus its gradient;
no existence, completeness or kernel preservation of such curves is assumed.
-/
noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Entropy
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- Along a local negative-gradient characteristic in the original chart,
the actual distinguished potential minus a fixed entropy constant is constant.
The source almost-selfsimilar rows supply the physical time derivative. -/
theorem tangent_regular_chart_calibrated_potential_on_characteristic {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (hgood : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    {a b : ℝ} (hb : b ≤ 0)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅)
    (V : Opens K.lim.Carrier) [SigmaCompactSpace V]
    (W : ℝ) (γ : ℝ → V) {J : Set ℝ} (hJ : IsOpen J) (hc : IsPreconnected J)
    (hinside : J ⊆ interior K.lim.times)
    (hγ : ∀ t ∈ J, MDifferentiableAt 𝓘(ℝ) (𝓡 K.lim.dim) γ t) :
    let A := restrictFamily P.poleRows (Ioo a b) none
    let hI : A.times.OrdConnected := (htimes none).symm ▸ ordConnected_Ioo
    let v := pullFun K.lim id (nonterminalDensity hI A.conjugate)
    let g (r : ℝ) := (K.lim.metric r).restrictOpen V
    let F (r : ℝ) (y : V) := -Real.log (v (r,y.val)) -
      (Module.finrank ℝ E : ℝ) / 2 * Real.log (4*Real.pi*(0-r)) - W
    (∀ t ∈ J, mfderiv 𝓘(ℝ) (𝓡 K.lim.dim) γ t (1 : ℝ) =
      -gradientFun (g t) (F t) (γ t)) →
    ∀ s ∈ J, ∀ t ∈ J, F s (γ s) = F t (γ t) := by
  intro A hI v g F hvelocity
  have pos := (P.original_window_actual_density_positive_smooth hb htimes σ hσ K).1
  have hk : ContMDiffOn (𝓘(ℝ).prod (𝓡 K.lim.dim)) 𝓘(ℝ) ∞
      (fun z : ℝ × V => v (z.1,z.2.val)) {z | z.1 ∈ interior K.lim.times} :=
    pos.1.comp (contMDiff_fst.prodMk
      (contMDiff_subtype_val.comp contMDiff_snd)).contMDiffOn (fun _ hz => hz)
  have hd (t : ℝ) (htJ : t ∈ J) : HasDerivAt (fun r => F r (γ r)) 0 t := by
    have ht := hinside htJ
    have neg := ((htimes none).le (K.lim.times_subset (interior_subset ht))).2.trans_le hb
    have hkAt := (hk (t,γ t) ht).contMDiffAt
      ((isOpen_interior.preimage continuous_fst).mem_nhds ht)
    have hlog := (Real.contDiffAt_log.mpr (pos.2 (t,(γ t).val) ht).ne').comp_contMDiffAt
      (f := fun z : ℝ × V => v (z.1,z.2.val)) hkAt
    have hbase : 0 < 4*Real.pi*(0-t) :=
      mul_pos (mul_pos (by norm_num) Real.pi_pos) (sub_pos.mpr neg)
    have hage : ContMDiffAt (𝓘(ℝ).prod (𝓡 K.lim.dim)) 𝓘(ℝ) ∞
        (fun z : ℝ × V => 4*Real.pi*(0-z.1)) (t,γ t) :=
      contMDiffAt_const.mul (contMDiffAt_const.sub contMDiffAt_fst)
    have hn := (Real.contDiffAt_log.mpr hbase.ne').comp_contMDiffAt
      (f := fun z : ℝ × V => 4*Real.pi*(0-z.1)) (x := (t,γ t)) hage
    have hF : ContMDiffAt (𝓘(ℝ).prod (𝓡 K.lim.dim)) 𝓘(ℝ) ∞
        (fun z : ℝ × V => F z.1 z.2) (t,γ t) :=
      (hlog.neg.sub (contMDiffAt_const.mul hn)).sub contMDiffAt_const
    let f (r : ℝ) (y : V) := -Real.log (v (r,y.val)) -
      (Module.finrank ℝ E : ℝ) / 2 * Real.log (4*Real.pi*(0-r))
    have time := (P.tangent_regular_chart_distinguished_potential_hasDerivAt
      hε hgood hb htimes σ hσ K V ht (γ t)).sub_const W
    change HasDerivAt (fun r => F r (γ t)) (normGradSqFun (g t) (f t) (γ t)) t at time
    have hf : MDifferentiableAt (𝓡 K.lim.dim) 𝓘(ℝ) (f t) (γ t) := by
      have hslice := hF.comp (γ t) (contMDiffAt_const.prodMk contMDiffAt_id)
      have hs := hslice.add (contMDiffAt_const (c := W))
      have heq : ((fun z : ℝ × V => F z.1 z.2) ∘ Prod.mk t + fun _ => W) = f t := by
        funext y
        dsimp only [F, f, Function.comp_apply, Pi.add_apply]
        ring
      rw [heq] at hs
      exact hs.mdifferentiableAt (by simp)
    have energy : normGradSqFun (g t) (F t) (γ t) =
        normGradSqFun (g t) (f t) (γ t) :=
      normGradSqFun_sub_const (g t) hf W
    have dh := hasDerivAt_along_curve (g t) (hF.mdifferentiableAt (by simp)) (hγ t htJ) time
    apply dh.congr_deriv
    rw [hvelocity t htJ]
    rw [map_neg]
    change normGradSqFun (g t) (f t) (γ t) - normGradSqFun (g t) (F t) (γ t) = 0
    rw [energy, sub_self]
  intro s hs t ht
  exact hJ.is_const_of_deriv_eq_zero hc
    (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (hd r hr).deriv) hs ht

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation

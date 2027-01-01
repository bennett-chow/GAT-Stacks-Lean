/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketCharacteristics

/-! # Scaling of the distinguished heat density on physical characteristic curves -/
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

/-- On a characteristic of the normalized potential, dilation of age by the square
of a positive length scale gives the exact volume weight for the distinguished density. -/
theorem tangent_distinguished_density_on_regular_characteristic {ε : ℕ → ℝ}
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
    ∀ s ∈ J, ∀ t ∈ J, ∀ c : ℝ, 0 < c → 0-t = c^2 * (0-s) →
      v (s,(γ s).val) = c ^ Module.finrank ℝ E * v (t,(γ t).val) := by
  intro A hI v g F velocity s hs t ht c cpos age
  have fixed := P.tangent_regular_chart_calibrated_potential_on_characteristic hε hgood hb htimes
    σ hσ K V W γ hJ hc hinside hγ velocity s hs t ht
  change F s (γ s) = F t (γ t) at fixed
  dsimp only [F] at fixed
  let a := 4*Real.pi*(0-s)
  have past := ((htimes none).le (K.lim.times_subset (interior_subset (hinside hs)))).2.trans_le hb
  have ap : 0 < a := mul_pos (mul_pos (by norm_num) Real.pi_pos) (sub_pos.mpr past)
  have pos := (P.original_window_actual_density_positive_smooth hb htimes σ hσ K).1.2
  have ps : 0 < v (s,(γ s).val) := pos _ (hinside hs)
  have pt : 0 < v (t,(γ t).val) := pos _ (hinside ht)
  have atime : 4*Real.pi*(0-t) = c^2*a := by rw [age]; dsimp [a]; ring
  rw [atime,Real.log_mul (pow_ne_zero 2 cpos.ne') ap.ne',Real.log_pow] at fixed
  change -Real.log (v (s,(γ s).val)) - _ / 2 * Real.log a - W = _ at fixed
  apply Real.log_injOn_pos ps (mul_pos (pow_pos cpos _) pt)
  rw [Real.log_mul (pow_ne_zero _ cpos.ne') pt.ne',Real.log_pow]
  push_cast at fixed
  linear_combination -fixed

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation

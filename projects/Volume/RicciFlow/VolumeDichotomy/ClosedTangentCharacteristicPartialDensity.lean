/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentCharacteristicPartialPotential

/-! # Density weight on the given partial characteristic map

The exact original distinguished density keeps its normalization and acquires
the reciprocal physical volume factor on the same endpoint map.
-/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry Bundle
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

/-- The given partial characteristic map carries the actual distinguished
density with precisely the physical volume factor, including the original
source and target faces. The kernel and its calibration are unchanged. -/
theorem tangent_regular_chart_partial_characteristic_density {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (hgood : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    {a b : ℝ} (hb : b ≤ 0)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅)
    (V : Opens K.lim.Carrier) [SigmaCompactSpace V] (W : ℝ)
    {l s t u : ℝ} (ls : l < s) (st : s ≤ t) (tu : t < u)
    (band : Ioo l u ⊆ interior K.lim.times) :
    let A := restrictFamily P.poleRows (Ioo a b) none
    let hI : A.times.OrdConnected := (htimes none).symm ▸ ordConnected_Ioo
    let v := pullFun K.lim id (nonterminalDensity hI A.conjugate)
    let g (r : ℝ) := (K.lim.metric r).restrictOpen V
    let F (r : ℝ) (y : V) := -Real.log (v (r,y.val)) -
      (Module.finrank ℝ E : ℝ) / 2 * Real.log (4*Real.pi*(0-r)) - W
    let I := 𝓡 K.lim.dim
    ∀ (Z : (p : ℝ × V) → TangentSpace (𝓘(ℝ).prod I) p),
      ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I).tangent ∞
        (fun p => (⟨p, Z p⟩ : TangentBundle (𝓘(ℝ).prod I) (ℝ × V))) →
      (∀ p, (Z p).1 = 1) →
      (∀ q ∈ Icc s t, ∀ x, (Z (q,x)).2 = -gradientFun (g q) (F q) x) →
      ∀ (U U' : Opens V) (D : U ≃ₘ⟮I, I⟯ U'),
        (∀ x : U, t - s ∈ maximalIntegralCurveInterval Z (s, x.val)) →
        (∀ x : U, (D x).val = (maximalIntegralCurve Z (s, x.val) (t - s)).2) →
        ∀ x : U, ∀ c : ℝ, 0 < c → 0 - t = c ^ 2 * (0 - s) →
          v (s, x.val.val) = c ^ Module.finrank ℝ E * v (t, (D x).val.val) := by
  intro A hI v g F I Z smooth clock velocity U U' D survives actual x c cpos age
  have fixed := P.tangent_regular_chart_partial_characteristic_potential hε hgood hb htimes
    σ hσ K V W ls st tu band Z smooth clock velocity U U' D survives actual x
  change F s x.val = F t (D x).val at fixed
  dsimp only [F] at fixed
  let base := 4 * Real.pi * (0 - s)
  have hs : s ∈ interior K.lim.times := band ⟨ls, st.trans_lt tu⟩
  have ht : t ∈ interior K.lim.times := band ⟨ls.trans_le st, tu⟩
  have past := ((htimes none).le (K.lim.times_subset (interior_subset hs))).2.trans_le hb
  have bp : 0 < base := mul_pos (mul_pos (by norm_num) Real.pi_pos) (sub_pos.mpr past)
  have pos := (P.original_window_actual_density_positive_smooth hb htimes σ hσ K).1.2
  have ps : 0 < v (s, x.val.val) := pos _ hs
  have pt : 0 < v (t, (D x).val.val) := pos _ ht
  have atime : 4 * Real.pi * (0 - t) = c ^ 2 * base := by
    rw [age]
    dsimp only [base]
    ring
  rw [atime, Real.log_mul (pow_ne_zero 2 cpos.ne') bp.ne', Real.log_pow] at fixed
  change -Real.log (v (s, x.val.val)) - _ / 2 * Real.log base - W = _ at fixed
  apply Real.log_injOn_pos ps (mul_pos (pow_pos cpos _) pt)
  rw [Real.log_mul (pow_ne_zero _ cpos.ne') pt.ne', Real.log_pow]
  push_cast at fixed
  linear_combination -fixed

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.ODE.CompactLocalization
import DifferentialGeometry.Analysis.ODE.Flow.CompactSupport
import DifferentialGeometry.Analysis.ODE.InvariantSet.Nagumo
import DifferentialGeometry.Analysis.ODE.IntegralCurveNaturality
import DifferentialGeometry.Analysis.ODE.Regularity.FirstOrderSmoothness

/-! # Actual forward curves inside compact convex invariant sets -/
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
namespace ODEInvariant
open DifferentialGeometry.Analysis.ODE

/-- A smooth tangent field on a compact convex set produces one actual smooth
curve for all forward time. Its arbitrary negative-time extension solves a
compactly localized field; the original equation is claimed only forward. -/
theorem exists_forward_curve_in_compact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → E} (hF : ContDiff ℝ ∞ F) {K : Set E} (hK : IsCompact K)
    (hc : Convex ℝ K) (ht : ∀ p ∈ K, F p ∈ posTangentConeAt K p)
    {p : E} (hp : p ∈ K) :
    ∃ γ : ℝ → E, γ 0 = p ∧ ContDiff ℝ ∞ γ ∧
      ∀ t : ℝ, 0 ≤ t → γ t ∈ K ∧ HasDerivAt γ (F (γ t)) t := by
  obtain ⟨χ, hχ, hχsupp, _, hχone, _⟩ :=
    ParametricODE.exists_smooth_compact_cutoff hK isOpen_univ (subset_univ K)
  let V : E → E := fun x => χ x • F x
  have hV : ContDiff ℝ ∞ V := hχ.smul hF
  have hsupp : HasCompactSupport (fun x => V x - (0 : E)) := by
    simpa only [V, sub_zero, Pi.smul_def'] using hχsupp.smul_right (f' := F)
  obtain ⟨γ, hγ0, hγ⟩ := exists_globalIntegralCurve_of_hasCompactSupport_sub_const V
    (hV.of_le (by simp)) 0 hsupp p
  have hd : IsIntegralCurve γ (fun _ => V) := isIntegralCurveOn_univ.mp
    (isMIntegralCurveOn_iff_isIntegralCurveOn.mp (hγ.isMIntegralCurveOn univ))
  have hγsmooth : ContDiff ℝ ∞ γ := contDiffOn_univ.mp
    (contDiffOn_infty_of_hasDerivAt (v := fun _ => V) isOpen_univ
      (fun _ _ => (hV.comp contDiff_snd).contDiffAt) (fun t _ => hd t))
  have htV : VectorFieldTangentTo (fun _ => V) K := by
    intro t x hx
    simpa [V, hχone.self_of_nhdsSet x hx] using ht x hx
  have hi := nagumo_isForwardInvariantForODE_of_contDiff hK.isClosed hc htV
    ((hV.of_le (by simp)).comp contDiff_snd)
  refine ⟨γ, hγ0, hγsmooth, ?_⟩
  intro t ht0
  have hmem : γ t ∈ K := hi 0 t ht0 γ
    (fun s _ => (hd s).hasDerivWithinAt) (hγ0.symm ▸ hp) ⟨ht0, le_rfl⟩
  refine ⟨hmem, ?_⟩
  simpa [V, hχone.self_of_nhdsSet (γ t) hmem] using hd t

end ODEInvariant

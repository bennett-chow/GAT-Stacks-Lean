/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketCharacteristics
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketGrowth

/-! # The curvature and kinetic energy of a regular tangent characteristic -/
noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Analysis.Calculus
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

/-- Along a physical negative-gradient characteristic, the age times its scalar curvature
plus squared speed equals the initial calibrated potential. This gives one energy bound
throughout every compact negative time slab carrying the trajectory. -/
theorem tangent_regular_characteristic_curvature_speed_energy {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (hgood : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    {a b : ℝ} (hb : b ≤ 0)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅)
    (V : Opens K.lim.Carrier) [SigmaCompactSpace V]
    (W : ℝ) (anchor : Tendsto P.unitNashAnchor atTop (𝓝 W)) (γ : ℝ → V) {J : Set ℝ}
    (hJ : IsOpen J) (hc : IsPreconnected J)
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
    ∀ s ∈ J, ∀ t ∈ J,
      let velocity := mfderiv 𝓘(ℝ) (𝓡 K.lim.dim) γ t (1 : ℝ)
      let energy := metricScalarAt (g t) (γ t) + (g t).inner (γ t) velocity velocity
      (0-t) * energy = F s (γ s) ∧ (∀ δ : ℝ, 0 < δ → δ ≤ 0-t → energy ≤ F s (γ s) / δ) := by
  intro A hI v g F trajectory s hs t ht velocity energy
  have fixed := P.tangent_regular_chart_calibrated_potential_on_characteristic hε hgood hb htimes
    σ hσ K V W γ hJ hc hinside hγ trajectory s hs t ht
  change F s (γ s) = F t (γ t) at fixed
  let f (y : V) := -Real.log (v (t,y.val)) -
    (Module.finrank ℝ E : ℝ) / 2 * Real.log (4*Real.pi*(0-t))
  have normal := P.tangent_regular_chart_source_entropy_normalization hε hgood anchor hb htimes
    σ hσ K V (hinside ht) (γ t)
  change (0-t) * (metricScalarAt (g t) (γ t) + normGradSqFun (g t) f (γ t)) = F t (γ t) at normal
  obtain ⟨hf,_⟩ := P.tangent_regular_chart_gradient_soliton hε hgood hb htimes σ hσ K V (hinside ht)
  change ContMDiff (𝓡 K.lim.dim) 𝓘(ℝ) ∞ f at hf
  have sp : (g t).inner (γ t) velocity velocity = normGradSqFun (g t) f (γ t) := by
    rw [show velocity = -gradientFun (g t) (F t) (γ t) from trajectory t ht]
    simp only [map_neg,neg_apply,neg_neg]
    exact normGradSqFun_sub_const (g t) (hf.mdifferentiableAt (by simp)) W
  have eq : (0-t) * energy = F s (γ s) := by
    dsimp only [energy]
    rw [sp,normal,fixed]
  refine ⟨eq,?_⟩
  intro δ pos lower
  have nonneg : 0 ≤ energy := add_nonneg
    (P.tangent_regular_chart_scalar_nonnegative hε hgood hb htimes σ hσ K V (hinside ht) (γ t))
    (metric_inner_self_nonneg (g t) (γ t) velocity)
  exact (le_div_iff₀ pos).mpr (by nlinarith only [eq,mul_nonneg (sub_nonneg.mpr lower) nonneg])

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation

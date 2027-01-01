/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRegularCharacteristicKernelLower
import RicciFlow.VolumeDichotomy.ClosedTangentLocalRegularCharacteristics

/-! # An actual lower comparison for the ordinary kernel through every regular pole -/
noncomputable section
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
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

/-- Every regular pole has a backward characteristic on which the actual two-point
heat kernel has an explicit lower bound from the calibrated potential at the pole. -/
theorem exists_regular_pole_characteristic_with_ordinary_kernel_lower {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (hgood : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    {a b : ℝ} (hb : b ≤ 0)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅)
    (hpairs : HeatKernelPairTendsto K K) (V : Opens K.lim.Carrier) [SigmaCompactSpace V]
    (W : ℝ) (anchor : Tendsto P.unitNashAnchor atTop (𝓝 W))
    {s : ℝ} (hs : s ∈ interior K.lim.times) (x : V) :
    let A := restrictFamily P.poleRows (Ioo a b) none
    let hI : A.times.OrdConnected := (htimes none).symm ▸ ordConnected_Ioo
    let v := pullFun K.lim id (nonterminalDensity hI A.conjugate)
    let g (q : ℝ) := (K.lim.metric q).restrictOpen V
    let F (q : ℝ) (y : V) := -Real.log (v (q,y.val)) -
      (Module.finrank ℝ E : ℝ)/2 * Real.log (4*Real.pi*(0-q)) - W
    ∃ (l u : ℝ) (γ : ℝ → V) (_ : s ∈ Ioo l u) (sub : Ioo l u ⊆ interior K.lim.times),
      γ s = x ∧ (∀ q ∈ Ioo l u, HasMFDerivAt 𝓘(ℝ) (𝓡 K.lim.dim) γ q
        ((1 : ℝ →L[ℝ] ℝ).smulRight (-gradientFun (g q) (F q) (γ q)))) ∧
      ∀ t (ht : t ∈ Ioo l u), t < s →
        Real.exp (-(F s x/(0-s)*(s-t)/3) - (Module.finrank ℝ E : ℝ)/2 *
          Real.log (4*Real.pi*(s-t))) ≤ A.flow.regularPartHeatKernel
            (K.lim.toSpaceTime (x.val,⟨s,interior_subset hs⟩))
            (K.lim.toSpaceTime ((γ t).val,⟨t,interior_subset (sub ht)⟩)) := by
  intro A hI v g F
  obtain ⟨l,u,γ,start,sub,initial,ode,_⟩ :=
    P.tangent_regular_chart_exists_calibrated_characteristic hε hgood hb htimes σ hσ K V W hs x
  refine ⟨l,u,γ,start,sub,initial,ode,?_⟩
  intro t ht hts
  have lower := P.tangent_regular_characteristic_kernel_lower hε hgood hb htimes σ hσ K hpairs
    V W anchor γ ht.1 hts start.2 sub (fun q hq => (ode q hq).mdifferentiableAt)
    (fun q hq => by
      rw [(ode q hq).mfderiv]
      change (1 : ℝ) • (-gradientFun (g q) (F q) (γ q)) = _
      exact one_smul ℝ _)
  simpa only [initial] using lower

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation

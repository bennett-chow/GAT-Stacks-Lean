/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTimeDependentRegularCharacteristic
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketCharacteristics
import RicciFlow.VolumeDichotomy.ClosedTangentCharacteristicField

/-! # Local negative-gradient characteristics on the original selected chart -/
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

/-- Through each regular point of the prescribed chart there is a two-sided trajectory
of the actual calibrated potential gradient with negative sign. The potential stays
constant along this trajectory on an open time interval. -/
theorem tangent_regular_chart_exists_calibrated_characteristic {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (hgood : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    {a b : ℝ} (hb : b ≤ 0)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅)
    (V : Opens K.lim.Carrier) [SigmaCompactSpace V]
    (W : ℝ) {t : ℝ} (ht : t ∈ interior K.lim.times) (x : V) :
    let A := restrictFamily P.poleRows (Ioo a b) none
    let hI : A.times.OrdConnected := (htimes none).symm ▸ ordConnected_Ioo
    let v := pullFun K.lim id (nonterminalDensity hI A.conjugate)
    let g (r : ℝ) := (K.lim.metric r).restrictOpen V
    let F (r : ℝ) (y : V) := -Real.log (v (r,y.val)) -
      (Module.finrank ℝ E : ℝ) / 2 * Real.log (4*Real.pi*(0-r)) - W
    ∃ (l r : ℝ) (γ : ℝ → V), t ∈ Ioo l r ∧ Ioo l r ⊆ interior K.lim.times ∧
      γ t = x ∧ (∀ q ∈ Ioo l r, HasMFDerivAt 𝓘(ℝ) (𝓡 K.lim.dim) γ q
        ((1 : ℝ →L[ℝ] ℝ).smulRight (-gradientFun (g q) (F q) (γ q)))) ∧
      ∀ q ∈ Ioo l r, F q (γ q) = F t x := by
  intro A hI v g F
  obtain ⟨l,r,hin,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (isOpen_interior.mem_nhds ht)
  have smooth := P.tangent_regular_chart_characteristic_field_smooth hb htimes σ hσ K V W
  have near : interior K.lim.times ×ˢ (univ : Set V) ∈ 𝓝 (t,x) :=
    (isOpen_interior.prod isOpen_univ).mem_nhds ⟨ht,mem_univ x⟩
  obtain ⟨m,n,γ,window,initial,dγ⟩ := exists_local_time_dependent_regular_characteristic
    (fun q y => -gradientFun (g q) (F q) y) t x
    ((smooth.contMDiffAt near).of_le (by simp))
  let J := Ioo (max l m) (min r n)
  have start : t ∈ J := ⟨max_lt hin.1 window.1,lt_min hin.2 window.2⟩
  have sub : J ⊆ interior K.lim.times := fun q hq => hsub
    ⟨(le_max_left l m).trans_lt hq.1,hq.2.trans_le (min_le_left r n)⟩
  have ode (q : ℝ) (hq : q ∈ J) := dγ q
    ⟨(le_max_right l m).trans_lt hq.1,hq.2.trans_le (min_le_right r n)⟩
  refine ⟨_,_,γ,start,sub,initial,ode,?_⟩
  have conserved := P.tangent_regular_chart_calibrated_potential_on_characteristic hε hgood hb
    htimes σ hσ K V W γ (J := J) isOpen_Ioo isPreconnected_Ioo sub
    (fun q hq => (ode q hq).mdifferentiableAt) (fun q hq => by
      rw [(ode q hq).mfderiv]
      change (1 : ℝ) • (-gradientFun (g q) (F q) (γ q)) = _
      exact one_smul ℝ _)
  intro q hq
  simpa only [initial] using conserved q hq t start

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation

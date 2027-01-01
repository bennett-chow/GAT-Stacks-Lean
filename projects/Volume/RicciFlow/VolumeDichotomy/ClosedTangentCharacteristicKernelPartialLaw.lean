/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentTwoPointDilationOnRegularCharts
import RicciFlow.VolumeDichotomy.ClosedNegativeGradientCharacteristicDerivative

/-! # The two partial derivatives of the ordinary kernel along its calibrated pair of paths -/
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open DifferentialGeometry.PDE.RicciFlow.Entropy RicciFlow.Geometry RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

set_option maxHeartbeats 1500000 in
-- The earlier and later actual kernel representations are dependent chart evaluations.
/-- A pair of local characteristics with the prescribed negative soliton-gradient
velocities gives genuine separate time derivatives of the actual ordinary kernel.
Their age-weighted sum is the dimension factor times its value. -/
theorem tangent_regular_kernel_separate_characteristic_law {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    {a b : ℝ} (hb : b ≤ 0)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (A B : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅) {s d : ℝ} (hs : s ∈ interior A.lim.times) (hd : d ∈ interior B.lim.times)
    (prior : s < d) (W₀ : Opens A.lim.Carrier) (W₁ : Opens B.lim.Carrier)
    (γ : ℝ → W₀) (η : ℝ → W₁) :
    let R := restrictFamily P.poleRows (Ioo a b) none
    let hI : R.times.OrdConnected := (htimes none).symm ▸ ordConnected_Ioo
    let v := nonterminalDensity hI R.conjugate
    let g₀ := (A.lim.metric s).restrictOpen W₀
    let g₁ := (B.lim.metric d).restrictOpen W₁
    let f₀ (y : W₀) := -Real.log (pullFun A.lim id v (s,y.val)) -
      (Module.finrank ℝ E : ℝ)/2 * Real.log (4*Real.pi*(0-s))
    let f₁ (x : W₁) := -Real.log (pullFun B.lim id v (d,x.val)) -
      (Module.finrank ℝ E : ℝ)/2 * Real.log (4*Real.pi*(0-d))
    let k (q : ℝ × ℝ) := B.lim.chartValue (fun z => A.lim.chartValue
      (R.flow.regularPartHeatKernel z) q.2 (γ q.2).val) q.1 (η q.1).val
    HasMFDerivAt 𝓘(ℝ) (𝓡 A.lim.dim) γ s ((1 : ℝ →L[ℝ] ℝ).smulRight
      (-gradientFun g₀ f₀ (γ s))) →
    HasMFDerivAt 𝓘(ℝ) (𝓡 B.lim.dim) η d ((1 : ℝ →L[ℝ] ℝ).smulRight
      (-gradientFun g₁ f₁ (η d))) →
    DifferentiableAt ℝ (fun t => k (t,s)) d ∧ DifferentiableAt ℝ (fun t => k (d,t)) s ∧
      (0-d)*deriv (fun t => k (t,s)) d + (0-s)*deriv (fun t => k (d,t)) s =
        (Module.finrank ℝ E : ℝ)/2 * k (d,s) := by
  intro R hI v g₀ g₁ f₀ f₁ k vel₀ vel₁
  let X := B.lim.toSpaceTime ((η d).val,⟨d,interior_subset hd⟩)
  let Y := A.lim.toSpaceTime ((γ s).val,⟨s,interior_subset hs⟩)
  let U (r : ℝ) (y : W₀) := A.lim.chartValue (R.flow.regularPartHeatKernel X) r y.val
  let V (r : ℝ) (x : W₁) := pullFun B.lim id (fun z => R.flow.regularPartHeatKernel z Y) (r,x.val)
  have earlier (t : ℝ) : k (d,t) = U t (γ t) := B.lim.chartValue_of_mem _ (interior_subset hd) _
  have later (t : ℝ) : k (t,s) = V t (η t) := by
    have point (z : R.flow.SpaceTime) :
        A.lim.chartValue (R.flow.regularPartHeatKernel z) s (γ s).val =
          R.flow.regularPartHeatKernel z Y := A.lim.chartValue_of_mem _ (interior_subset hs) _
    simp only [k,point]
    rfl
  have past (q : ℝ) (hq : q ∈ R.times) : ∃ z ∈ R.times, z < q := by
    have win := (htimes none).le hq
    obtain ⟨z,haz,hzq⟩ := exists_between win.1
    exact ⟨z,(htimes none).ge ⟨haz,hzq.trans win.2⟩,hzq⟩
  have sf := P.original_regular_chart_kernel_smooth_at_later_pole hb htimes σ hσ A B hs hd prior
    (γ s).val W₁ (η d)
  have left := closedChart_derivative_along_soliton_characteristic g₁ f₁ V η
    (sf.mdifferentiableAt (by simp)) vel₁
  have Ureg := contMDiffOn_regularPartHeatKernel hI past A.lim X
  let D := (interior A.lim.times ∩ Iio d) ×ˢ (univ : Set A.lim.Carrier)
  have sub : D ⊆ {q | q ∈ A.lim.openTimes ∧ q < X.time} ×ˢ univ := fun z hz =>
    ⟨⟨⟨interior_subset hz.1.1,mem_nhdsWithin_of_mem_nhds
      (mem_interior_iff_mem_nhds.mp hz.1.1)⟩,hz.1.2⟩,mem_univ _⟩
  have reg := (Ureg.mono sub).contMDiffAt
    (((isOpen_interior.inter isOpen_Iio).prod isOpen_univ).mem_nhds
    (show (s,(γ s).val) ∈ D from ⟨⟨hs,prior⟩,mem_univ _⟩))
  have right := closedChart_derivative_along_soliton_characteristic g₀ f₀ U γ
    ((reg.comp (s,γ s) (contMDiffAt_fst.prodMk
      (contMDiff_subtype_val.contMDiffAt.comp (s,γ s) contMDiffAt_snd))).mdifferentiableAt
        (by simp))
    vel₀
  have h := P.tangent_regular_charts_two_point_dilation hε good hb htimes σ hσ A B hs hd prior
    W₀ W₁ (γ s) (η d)
  simp_rw [later,earlier]
  refine ⟨left.differentiableAt,right.differentiableAt,?_⟩
  rw [left.deriv,right.deriv,g₁.symm (η d) (gradientFun g₁ (V d) (η d))]
  have value : V d (η d) = R.flow.regularPartHeatKernel X Y :=
    dite_eq_left (interior_subset hd)
  rw [value]
  exact h

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation

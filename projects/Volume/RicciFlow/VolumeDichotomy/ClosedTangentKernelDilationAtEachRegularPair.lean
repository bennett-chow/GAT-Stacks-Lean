/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentCharacteristicFiniteKernelDilation
import RicciFlow.VolumeDichotomy.ClosedSmoothLocalPhysicalTrajectory
import RicciFlow.VolumeDichotomy.ClosedTangentCharacteristicField

/-! # Local regular scaling of the ordinary kernel through every ordered pair -/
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

set_option maxHeartbeats 1200000 in
-- The local flow of each chart uses its own model and tangent bundle.
/-- Through every ordered pair of regular points there are smooth trajectories
and an open interval around unit dilation on which the actual two-point heat
kernel, multiplied by the square of the dilation, is constant. Both trajectories
have the negative gradient of the actual normalized limiting density potential. -/
theorem tangent_regular_kernel_scaling_near_each_ordered_pair {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (dim : Module.finrank ℝ E = 4) {a b : ℝ} (hb : b ≤ 0)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (A B : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅)
    (W₀ : Opens A.lim.Carrier) (W₁ : Opens B.lim.Carrier) {s t : ℝ}
    (hs : s ∈ interior A.lim.times) (ht : t ∈ interior B.lim.times) (prior : s < t)
    (y : W₀) (x : W₁) :
    let R := restrictFamily P.poleRows (Ioo a b) none
    let hI : R.times.OrdConnected := (htimes none).symm ▸ ordConnected_Ioo
    let dens := nonterminalDensity hI R.conjugate
    let f₀ (q : ℝ) (y : W₀) := -Real.log (pullFun A.lim id dens (q,y.val)) -
      (Module.finrank ℝ E : ℝ)/2 * Real.log (4*Real.pi*(0-q))
    let f₁ (q : ℝ) (x : W₁) := -Real.log (pullFun B.lim id dens (q,x.val)) -
      (Module.finrank ℝ E : ℝ)/2 * Real.log (4*Real.pi*(0-q))
    let S (q : ℝ) (z : W₀) := -gradientFun ((A.lim.metric q).restrictOpen W₀) (f₀ q) z
    let T (q : ℝ) (z : W₁) := -gradientFun ((B.lim.metric q).restrictOpen W₁) (f₁ q) z
    ∃ (γ : ℝ → W₀) (η : ℝ → W₁) (l u : ℝ), 1 ∈ Ioo l u ∧ γ s = y ∧ η t = x ∧
      ∀ r ∈ Ioo l u, 0 < r ∧ r*s ∈ interior A.lim.times ∧ r*t ∈ interior B.lim.times ∧
        ContMDiffAt 𝓘(ℝ) (𝓡 A.lim.dim) ∞ γ (r*s) ∧
        ContMDiffAt 𝓘(ℝ) (𝓡 B.lim.dim) ∞ η (r*t) ∧
        HasMFDerivAt 𝓘(ℝ) (𝓡 A.lim.dim) γ (r*s)
          ((1 : ℝ →L[ℝ] ℝ).smulRight (S (r*s) (γ (r*s)))) ∧
        HasMFDerivAt 𝓘(ℝ) (𝓡 B.lim.dim) η (r*t)
          ((1 : ℝ →L[ℝ] ℝ).smulRight (T (r*t) (η (r*t)))) ∧
        r^2 * B.lim.chartValue (fun z => A.lim.chartValue
          (R.flow.regularPartHeatKernel z) (r*s) (γ (r*s)).val) (r*t) (η (r*t)).val =
          R.flow.regularPartHeatKernel (B.lim.toSpaceTime (x.val,⟨t,interior_subset ht⟩))
            (A.lim.toSpaceTime (y.val,⟨s,interior_subset hs⟩)) := by
  intro R hI dens f₀ f₁ S T
  have s₀ : ContMDiffOn (𝓘(ℝ).prod (𝓡 A.lim.dim)) (𝓡 A.lim.dim).tangent ∞
      (fun p : ℝ × W₀ => (⟨p.2,S p.1 p.2⟩ : TangentBundle (𝓡 A.lim.dim) W₀))
      (interior A.lim.times ×ˢ univ) := by
    simpa only [sub_zero] using P.tangent_regular_chart_characteristic_field_smooth
      hb htimes σ hσ A W₀ 0
  have s₁ : ContMDiffOn (𝓘(ℝ).prod (𝓡 B.lim.dim)) (𝓡 B.lim.dim).tangent ∞
      (fun p : ℝ × W₁ => (⟨p.2,T p.1 p.2⟩ : TangentBundle (𝓡 B.lim.dim) W₁))
      (interior B.lim.times ×ˢ univ) := by
    simpa only [sub_zero] using P.tangent_regular_chart_characteristic_field_smooth
      hb htimes σ hσ B W₁ 0
  obtain ⟨U,γ,oU,us,src,initialY,sm₀,vel₀⟩ :=
    closedPhysicalTrajectory_exists_smooth_on_open_window S isOpen_interior hs s₀ y
  obtain ⟨V,η,oV,vt,dst,initialX,sm₁,vel₁⟩ :=
    closedPhysicalTrajectory_exists_smooth_on_open_window T isOpen_interior ht s₁ x
  let D := Ioi (0 : ℝ) ∩ ((fun r : ℝ => r*s) ⁻¹' U ∩ (fun r : ℝ => r*t) ⁻¹' V)
  have op : IsOpen D := isOpen_Ioi.inter ((oU.preimage (continuous_id.mul continuous_const)).inter
    (oV.preimage (continuous_id.mul continuous_const)))
  have one : (1 : ℝ) ∈ D := ⟨(zero_lt_one : (0 : ℝ) < 1),
    by simpa only [mem_preimage,one_mul] using us,by simpa only [mem_preimage,one_mul] using vt⟩
  obtain ⟨l,u,hin,mem⟩ := mem_nhds_iff_exists_Ioo_subset.mp (op.mem_nhds one)
  have weight := P.tangent_regular_ordinary_kernel_finite_characteristic_dilation hε good dim hb
    htimes σ hσ A B W₀ W₁ γ η oU oV isOpen_Ioo isPreconnected_Ioo src dst (sm₀.of_le (by simp))
    prior (fun r hr => mem hr) vel₀ vel₁
  refine ⟨γ,η,l,u,hin,initialY,initialX,?_⟩
  intro r hr
  obtain ⟨pos,ytime,xtime⟩ := mem hr
  refine ⟨pos,src ytime,dst xtime,sm₀.contMDiffAt (oU.mem_nhds ytime),
    sm₁.contMDiffAt (oV.mem_nhds xtime),vel₀ _ ytime,vel₁ _ xtime,?_⟩
  have h := weight r hr 1 hin
  simpa only [one_pow,one_mul,initialY,initialX,B.lim.chartValue_of_mem _ (interior_subset ht),
    A.lim.chartValue_of_mem _ (interior_subset hs)] using h

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation

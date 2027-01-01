/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentCharacteristicKernelPartialLaw
import RicciFlow.VolumeDichotomy.ClosedRegularChartEarlierPoleDerivative
import RicciFlow.VolumeDichotomy.ClosedRegularChartSpacetimePath
import RicciFlow.VolumeDichotomy.ClosedDilationFromSeparatePoleDerivatives

/-! # Finite scaling of the ordinary two-point kernel on the prescribed regular trajectories -/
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
-- The two prescribed charts carry separate dependent spatial model spaces.
/-- Along two regular soliton trajectories, simultaneous multiplication of their
physical times by a positive parameter multiplies the ordinary kernel by the
inverse square of the parameter in dimension four. The statement applies on
every connected open parameter interval on which both specified trajectories survive. -/
theorem tangent_regular_ordinary_kernel_finite_characteristic_dilation {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (dim : Module.finrank ℝ E = 4) {a b : ℝ} (hb : b ≤ 0)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (A B : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅)
    (W₀ : Opens A.lim.Carrier) (W₁ : Opens B.lim.Carrier) (γ : ℝ → W₀) (η : ℝ → W₁)
    {U V J : Set ℝ} (oU : IsOpen U) (oV : IsOpen V) (oJ : IsOpen J) (conn : IsPreconnected J)
    (src : U ⊆ interior A.lim.times) (dst : V ⊆ interior B.lim.times)
    (cγ : ContMDiffOn 𝓘(ℝ) (𝓡 A.lim.dim) 1 γ U) {s t : ℝ} (prior : s < t)
    (times : ∀ r ∈ J, 0 < r ∧ r * s ∈ U ∧ r * t ∈ V) :
    let R := restrictFamily P.poleRows (Ioo a b) none
    let hI : R.times.OrdConnected := (htimes none).symm ▸ ordConnected_Ioo
    let v := nonterminalDensity hI R.conjugate
    let f₀ (q : ℝ) (y : W₀) := -Real.log (pullFun A.lim id v (q,y.val)) -
      (Module.finrank ℝ E : ℝ)/2 * Real.log (4*Real.pi*(0-q))
    let f₁ (q : ℝ) (x : W₁) := -Real.log (pullFun B.lim id v (q,x.val)) -
      (Module.finrank ℝ E : ℝ)/2 * Real.log (4*Real.pi*(0-q))
    (∀ q ∈ U, HasMFDerivAt 𝓘(ℝ) (𝓡 A.lim.dim) γ q ((1 : ℝ →L[ℝ] ℝ).smulRight
      (-gradientFun ((A.lim.metric q).restrictOpen W₀) (f₀ q) (γ q)))) →
    (∀ q ∈ V, HasMFDerivAt 𝓘(ℝ) (𝓡 B.lim.dim) η q ((1 : ℝ →L[ℝ] ℝ).smulRight
      (-gradientFun ((B.lim.metric q).restrictOpen W₁) (f₁ q) (η q)))) →
    let k (q : ℝ × ℝ) := B.lim.chartValue (fun z => A.lim.chartValue
      (R.flow.regularPartHeatKernel z) q.2 (γ q.2).val) q.1 (η q.1).val
    ∀ m ∈ J, ∀ n ∈ J, m^2 * k (m*t,m*s) = n^2 * k (n*t,n*s) := by
  intro R hI v f₀ f₁ vel₀ vel₁ k m hm n hn
  have past (q : ℝ) (hq : q ∈ R.times) : ∃ z ∈ R.times, z < q := by
    have win := (htimes none).le hq
    obtain ⟨z,haz,hzq⟩ := exists_between win.1
    exact ⟨z,(htimes none).ge ⟨haz,hzq.trans win.2⟩,hzq⟩
  let p := A.lim.toSpaceTime ((γ (m*s)).val,⟨m*s,interior_subset (src (times m hm).2.1)⟩)
  obtain ⟨X,hX,atX⟩ := closedRegularChart_exists_spacetime_lift B.lim (fun q => (η q).val)
    (dst.trans interior_subset) (continuous_subtype_val.comp_continuousOn
      (fun q hq => (vel₁ q hq).continuousAt.continuousWithinAt)) p
  obtain ⟨Y,hY,atY⟩ := closedRegularChart_exists_spacetime_lift A.lim (fun q => (γ q).val)
    (src.trans interior_subset) (continuous_subtype_val.comp_continuousOn cγ.continuousOn) p
  let K (q : ℝ × ℝ) := R.flow.regularPartHeatKernel (X q.1) (Y q.2)
  have eqn (z : ℝ × ℝ) (hz : z ∈ V ×ˢ U) : k z = K z := by
    simp only [k,K,atX _ hz.1,atY _ hz.2,
      B.lim.chartValue_of_mem _ (interior_subset (dst hz.1)),
      A.lim.chartValue_of_mem _ (interior_subset (src hz.2))]
  have neg (q : ℝ) (hq : q ∈ V) : q < 0 :=
    ((htimes none).le (B.lim.times_subset (interior_subset (dst hq)))).2.trans_le hb
  have old (q : ℝ) (hq : q ∈ U) : q < 0 :=
    ((htimes none).le (A.lim.times_subset (interior_subset (src hq)))).2.trans_le hb
  have dimA (q : ℝ) (hq : q ∈ U) : 0 < A.lim.dim := by
    rw [P.original_window_convergence_chart_dimension htimes σ hσ A (interior_subset (src hq))
      (old q hq) (γ q).val,dim]
    decide
  have eq₁ (z : ℝ × ℝ) (hz : z ∈ V ×ˢ U) :
      (fun a => k (a,z.2)) =ᶠ[𝓝 z.1] (fun a => K (a,z.2)) :=
    Filter.Eventually.mono (oV.mem_nhds hz.1) fun a ha => eqn (a,z.2) ⟨ha,hz.2⟩
  have eq₀ (z : ℝ × ℝ) (hz : z ∈ V ×ˢ U) :
      (fun b => k (z.1,b)) =ᶠ[𝓝 z.2] (fun b => K (z.1,b)) :=
    Filter.Eventually.mono (oU.mem_nhds hz.2) fun b hb' => eqn (z.1,b) ⟨hz.1,hb'⟩
  rw [eqn _ ⟨(times m hm).2.2,(times m hm).2.1⟩,
    eqn _ ⟨(times n hn).2.2,(times n hn).2.1⟩]
  apply regular_kernel_dilation_weight_of_separate_pole_transport R.flow X Y oJ conn _ m hm n hn
  intro r hr
  obtain ⟨pos,hu,hv⟩ := times r hr
  let q := (r*t,r*s)
  have near : V ×ˢ U ∈ 𝓝 q := prod_mem_nhds (oV.mem_nhds hv) (oU.mem_nhds hu)
  have lag : q.2 < q.1 := mul_lt_mul_of_pos_left prior pos
  have sep : (Y q.2).time.val < (X q.1).time.val := by rw [atX _ hv,atY _ hu]; exact lag
  have present : R.flow.HasLocalDimension (Y q.2) A.lim.dim := by
    rw [atY _ hu]
    exact ⟨A.lim,rfl,mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp (src hu)),
      ⟨((γ q.2).val,⟨q.2,interior_subset (src hu)⟩),rfl⟩⟩
  have cx := (hX q.1 hv).continuousAt (oV.mem_nhds hv)
  have cy := (hY q.2 hu).continuousAt (oU.mem_nhds hu)
  have early : q.2 < (X q.1).time.val := by rw [atX _ hv]; exact lag
  refine ⟨(neg _ hv).ne,(continuousAt_regularPartHeatKernel hI past (dimA _ hu) present sep).comp
    (f := fun z : ℝ × ℝ => (X z.1,Y z.2)) (x := q)
    ((cx.comp continuous_fst.continuousAt).prodMk (cy.comp continuous_snd.continuousAt)),?_,?_⟩
  · have c := closedRegularChart_continuousAt_earlier_path_derivative A.lim (dimA _ hu) hI past X
      (fun b => (γ b).val) (src hu) early cx
      (contMDiff_subtype_val.contMDiffAt.comp _ (cγ.contMDiffAt (oU.mem_nhds hu)))
    apply c.congr
    filter_upwards [near] with z hz
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [oU.mem_nhds hz.2] with b hb'
    rw [atY _ hb']
    exact A.lim.chartValue_of_mem _ (interior_subset (src hb')) _
  · filter_upwards [near,(isOpen_lt continuous_snd continuous_fst).mem_nhds lag] with z hz hlt
    obtain ⟨da,db,law⟩ := P.tangent_regular_kernel_separate_characteristic_law hε good hb htimes
      σ hσ A B (src hz.2) (dst hz.1) hlt W₀ W₁ γ η (vel₀ _ hz.2) (vel₁ _ hz.1)
    have left := da.hasDerivAt.congr_of_eventuallyEq (eq₁ z hz).symm
    have right := db.hasDerivAt.congr_of_eventuallyEq (eq₀ z hz).symm
    refine ⟨left.differentiableAt.hasDerivAt,right.differentiableAt.hasDerivAt,?_⟩
    change (0-z.1)*deriv (fun a => k (a,z.2)) z.1 +
      (0-z.2)*deriv (fun b => k (z.1,b)) z.2 = (Module.finrank ℝ E : ℝ)/2 * k z at law
    rw [(eq₁ z hz).deriv_eq,(eq₀ z hz).deriv_eq,eqn z hz,dim] at law
    norm_num at law
    simpa only [neg_mul] using law

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation

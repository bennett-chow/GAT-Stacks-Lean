/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentCharacteristicFiniteKernelDilation
import RicciFlow.VolumeDichotomy.ClosedRegularKernelAlongTwoPhysicalPaths

/-! # Endpoint scaling of the ordinary kernel on two closed characteristic slabs -/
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
-- Both slab endpoints use the original physical regular charts.
/-- If two regular characteristics survive from their initial times to the
specified dilated times, the ordinary heat kernel has the inverse-square
dilation weight at those endpoints. The potential velocity is used only in
the interiors of the two closed slabs. -/
theorem tangent_ordinary_kernel_on_closed_characteristic_slabs {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (dim : Module.finrank ℝ E = 4) {a b : ℝ} (hb : b ≤ 0)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (A B : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅)
    (W₀ : Opens A.lim.Carrier) (W₁ : Opens B.lim.Carrier) (γ : ℝ → W₀) (η : ℝ → W₁)
    {s t κ : ℝ} (prior : s < t) (neg : t < 0) (pos : 0 < κ) (upper : κ ≤ 1)
    (src : Icc s (κ * s) ⊆ interior A.lim.times) (dst : Icc t (κ * t) ⊆ interior B.lim.times)
    (cγ : ∀ q ∈ Icc s (κ * s), ContMDiffAt 𝓘(ℝ) (𝓡 A.lim.dim) 1 γ q)
    (cη : ContinuousOn η (Icc t (κ * t))) :
    let R := restrictFamily P.poleRows (Ioo a b) none
    let hI : R.times.OrdConnected := (htimes none).symm ▸ ordConnected_Ioo
    let v := nonterminalDensity hI R.conjugate
    let f₀ (q : ℝ) (y : W₀) := -Real.log (pullFun A.lim id v (q,y.val)) -
      (Module.finrank ℝ E : ℝ)/2 * Real.log (4*Real.pi*(0-q))
    let f₁ (q : ℝ) (x : W₁) := -Real.log (pullFun B.lim id v (q,x.val)) -
      (Module.finrank ℝ E : ℝ)/2 * Real.log (4*Real.pi*(0-q))
    (∀ q ∈ Ioo s (κ * s), HasMFDerivAt 𝓘(ℝ) (𝓡 A.lim.dim) γ q ((1 : ℝ →L[ℝ] ℝ).smulRight
      (-gradientFun ((A.lim.metric q).restrictOpen W₀) (f₀ q) (γ q)))) →
    (∀ q ∈ Ioo t (κ * t), HasMFDerivAt 𝓘(ℝ) (𝓡 B.lim.dim) η q ((1 : ℝ →L[ℝ] ℝ).smulRight
      (-gradientFun ((B.lim.metric q).restrictOpen W₁) (f₁ q) (η q)))) →
    let k (r : ℝ) := B.lim.chartValue (fun z => A.lim.chartValue (R.flow.regularPartHeatKernel z)
      (r*s) (γ (r*s)).val) (r*t) (η (r*t)).val
    κ^2 * k κ = k 1 := by
  intro R hI v f₀ f₁ vel₀ vel₁ k
  rcases upper.eq_or_lt with rfl | strict
  · simp
  have scaled {r q : ℝ} (hr : r ∈ Icc κ 1) (hq : q < 0) : r*q ∈ Icc q (κ*q) :=
    ⟨by simpa only [one_mul] using mul_le_mul_of_nonpos_right hr.2 hq.le,
      mul_le_mul_of_nonpos_right hr.1 hq.le⟩
  have inside {r q : ℝ} (hr : r ∈ Ioo κ 1) (hq : q < 0) : r*q ∈ Ioo q (κ*q) :=
    ⟨by simpa only [one_mul] using mul_lt_mul_of_neg_right hr.2 hq,
      mul_lt_mul_of_neg_right hr.1 hq⟩
  have sn := prior.trans neg
  have past (q : ℝ) (hq : q ∈ R.times) : ∃ z ∈ R.times, z < q := by
    have win := (htimes none).le hq
    obtain ⟨z,haz,hzq⟩ := exists_between win.1
    exact ⟨z,(htimes none).ge ⟨haz,hzq.trans win.2⟩,hzq⟩
  let S (r : ℝ) := r*s
  let T (r : ℝ) := r*t
  have cS : Continuous S := continuous_id.mul continuous_const
  have cT : Continuous T := continuous_id.mul continuous_const
  have source : MapsTo S (Icc κ 1) (Icc s (κ * s)) := fun _ hr => scaled hr sn
  have target : MapsTo T (Icc κ 1) (Icc t (κ * t)) := fun _ hr => scaled hr neg
  have csource : ContinuousOn γ (Icc s (κ * s)) :=
    fun q hq => (cγ q hq).continuousAt.continuousWithinAt
  have raw : ContinuousOn k (Icc κ 1) := closedRegularChart_continuousOn_kernel_on_two_paths
    A.lim B.lim hI past S T (fun r => (γ (S r)).val) (fun r => (η (T r)).val)
    cS.continuousOn cT.continuousOn (continuous_subtype_val.comp_continuousOn
      (csource.comp cS.continuousOn source))
    (continuous_subtype_val.comp_continuousOn (cη.comp cT.continuousOn target))
    (fun r hr => src (source hr)) (fun r hr => interior_subset (dst (target hr)))
    (fun r hr => mul_lt_mul_of_pos_left prior (pos.trans_le hr.1))
  let w (r : ℝ) := r^2 * k r
  have continuous : ContinuousOn w (Icc κ 1) := (continuousOn_id.pow 2).mul raw
  have equal := P.tangent_regular_ordinary_kernel_finite_characteristic_dilation hε good dim
    hb htimes σ hσ A B W₀ W₁ γ η isOpen_Ioo isOpen_Ioo isOpen_Ioo isPreconnected_Ioo
    (Ioo_subset_Icc_self.trans src) (Ioo_subset_Icc_self.trans dst)
    (fun q hq => (cγ q (Ioo_subset_Icc_self hq)).contMDiffWithinAt) prior
    (fun r hr => ⟨pos.trans hr.1,inside hr sn,inside hr neg⟩) vel₀ vel₁
  obtain ⟨m,hm⟩ := nonempty_Ioo.mpr strict
  have interiorEq : EqOn w (fun _ => w m) (Ioo κ 1) := fun r hr => equal r hr m hm
  have all := interiorEq.of_subset_closure continuous continuousOn_const Ioo_subset_Icc_self
    (by rw [closure_Ioo strict.ne])
  have endpoints := (all (left_mem_Icc.mpr strict.le)).trans
    (all (right_mem_Icc.mpr strict.le)).symm
  simpa only [w,one_pow,one_mul] using endpoints

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation

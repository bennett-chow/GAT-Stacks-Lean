/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRegularityCompactIntegrals

/-! # An integrated compact coordinate test on the actual closed approximators -/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Structure
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace E M] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space M] [T2Space N] [SigmaCompactSpace M] [SigmaCompactSpace N]
  [CompactSpace N]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open RicciFlow.Geometry
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩


/-- Heat residual plus the one-coordinate Gram defect on a unit-scale band. -/
def unitCoordinateError {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ, E) ∞ X] (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) X)
    (J : Set ℝ) (v : ℝ → X → ℝ) (t : ℝ) (x : X) : ℝ :=
  |derivWithin (fun s => v s x) J t - laplacian (LeviCivita (g t)) (g t) (v t) x| +
    |normGradSqFun (g t) (v t) x - 1|

private theorem unitCoordinateError_continuous {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ, E) ∞ X] [T2Space X] (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) X)
    {J S : Set ℝ} (v : ℝ → X → ℝ) (hS : IsOpen S) (hJS : J ⊆ S) (hJ : UniqueDiffOn ℝ J)
    (hv : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (uncurry v) (S ×ˢ univ))
    {t : ℝ} (ht : t ∈ J) : Continuous (unitCoordinateError g J v t) := by
  have hvs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (v t) := contMDiffOn_univ.mp
    (hv.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ _ => ⟨hJS ht,mem_univ _⟩))
  exact (((scalar_time_derivWithin_continuous v hS hJS hJ hv ht).sub
    (contMDiff_laplacian_leviCivita (g t) hvs).continuous).abs).add
    (((normGradSqFun_contMDiff (g t) hvs).continuous.sub continuous_const).abs)

/-- Time integration is performed after comparison of the genuine kernel
expectations. The model assumption is a single spacetime bound, and the
error allowance is uniform over the time band. -/
theorem InnerKernelComparison.weaklySplit_of_integrated_compact_coordinate
    {l T δ : ℝ} (hdim : Module.finrank ℝ E = 4) (hδ : δ ∈ Ioo (0 : ℝ) 1)
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (h : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (Φ : ℕ → PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M N ∞) (K : ℕ → KernelFunction N)
    (cmp : InnerKernelComparison l T g h Φ) (hg : IsRicciFlowOn g (Icc l T))
    (hK : ∀ j, IsEvolvingHeatKernel (h j) (splittingStart T δ 1) T (K j))
    (p : M) (ν : ℝ → Measure M) (hν : ∀ t, IsProbabilityMeasure (ν t))
    (k : ℝ → M → ℝ) (hk : IsMinimalConjugateDensity g l T p ν k)
    {C : Set M} (hC : IsCompact C) (v : ℝ → M → ℝ) {S : Set ℝ} (hS : IsOpen S)
    (hv : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (uncurry v) (S ×ˢ univ))
    (hzero : ∀ t ∈ S, ∀ x ∉ C, v t x = 0) :
    let a := splittingStart T δ 1
    let b := splittingEnd T δ 1
    let J := Icc a b
    J ⊆ Ioo l T → J ⊆ S →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ t ∈ J, ∀ x ∈ C, |K j (Φ j p) T (Φ j x) t - k t x| < ε) →
    ∀ τ : ℝ, 0 < τ →
    (∫⁻ t in J, ENNReal.ofReal (∫ x, unitCoordinateError g J v t x ∂ν t)) +
      ENNReal.ofReal τ * volume J ≤ ENNReal.ofReal δ →
    ∀ᶠ j in atTop, IsWeaklySplit (h j) (K j) T δ 1 (Φ j p) 1 := by
  intro a b J hwin hJS hraw τ hτ hbudget
  have hab : a < b := (splitting_time_order (T := T) hδ.1 hδ.2 zero_lt_one).1
  have hJ : UniqueDiffOn ℝ J := uniqueDiffOn_Icc hab
  have htime := hwin.trans Ioo_subset_Icc_self
  have hgs :=
    (hg.locallySmooth a (htime ⟨le_rfl,hab.le⟩) b (htime ⟨hab.le,le_rfl⟩) hab.le).contMDiffOn
  let u := fun j => transportedScalar (Φ j) v
  let e := unitCoordinateError g J v
  let ej := fun j => unitCoordinateError (h j) J (u j)
  have hsp := joint_scalar_operators_continuousOn g hJ hgs v (hv.mono (prod_mono hJS Subset.rfl))
  have hec : ContinuousOn (uncurry e) (J ×ˢ C) :=
    ((((scalar_time_derivWithin_continuousOn v hS hJS hJ hv).sub hsp.fst).abs).add
      ((hsp.snd.sub continuousOn_const).abs)).mono (prod_mono Subset.rfl (subset_univ C))
  have hout (t : ℝ) (ht : t ∈ J) (x : M) (hx : x ∉ C) : e t x = 1 := by
    have hz : v t =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hx] with y hy using hzero _ (hJS ht) _ hy
    have hj := laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita (g t)) (g t) hz
    have hd : derivWithin (fun s => v s x) J t = 0 := by
      rw [derivWithin_congr (fun s hs => hzero s (hJS hs) x hx) (hzero t (hJS ht) x hx)]; simp
    dsimp only [e,unitCoordinateError]
    rw [hd,hj.1]
    change |(0:ℝ)-0| + |(g t).inner x (gradientFun (g t) (v t) x)
      (gradientFun (g t) (v t) x)-1| = 1
    rw [hj.2]
    simp
  have hchart := cmp.agrees C hC
  have hclosed : ∀ᶠ j in atTop, ∀ t ∈ J,
      Continuous (ej j t) ∧ ∀ y ∉ Φ j '' C, ej j t y = 1 := by
    filter_upwards [hchart] with j hj
    obtain ⟨U,_,hCU,hUs,_⟩ := hj
    have hu := transportedScalar_contMDiffOn (Φ j) v hC (hCU.trans hUs) hv hzero
    intro t ht
    refine ⟨unitCoordinateError_continuous (h j) (u j) hS hJS hJ hu ht,?_⟩
    intro y hy
    obtain ⟨hd,hl,hr⟩ := transportedScalar_outside_jets (Φ j) v (h j) hC (hCU.trans hUs)
      hJS hzero ht hy
    dsimp only [ej,u,unitCoordinateError]
    rw [hd,hl]
    change |(0:ℝ)-0| + |(h j t).inner y (gradientFun (h j t) (u j t) y)
      (gradientFun (h j t) (u j t) y)-1| = 1
    change gradientFun (h j t) (u j t) y = 0 at hr
    rw [hr]
    simp
  have heconv (ε : ℝ) (hε : 0 < ε) : ∀ᶠ j in atTop, ∀ t ∈ J, ∀ x ∈ C,
      |ej j t (Φ j x) - e t x| ≤ ε := by
    have hjets (D : Set M) (hD : IsCompact D) (m : ℕ) (η : ℝ) (hη : 0 < η) :=
      eventually_atTop.mp ((cmp.jets D hD m η hη).mono fun j hj t (ht : t ∈ J) => hj t (htime ht))
    have hop := eventually_compact_scalar_operator_error_le cmp.reference cmp.extensionMetric g
      isCompact_Icc hJ hjets hgs v (hv.mono (prod_mono hJS Subset.rfl)) hC (half_pos hε)
    filter_upwards [hchart,hop] with j hj hOp
    obtain ⟨U,hU,hCU,hUs,hm⟩ := hj
    intro t ht x hx
    have hvs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (v t) := contMDiffOn_univ.mp
      (hv.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ _ => ⟨hJS ht,mem_univ _⟩))
    have hxs := hUs (hCU hx)
    have hl := transportedScalar_laplacian (Φ j) v (cmp.extensionMetric j t) (h j t) hxs t
      hvs.contMDiffAt (eventually_nhds_iff.mpr ⟨U,hm t (htime ht),hU,hCU hx⟩)
    have hgrad := transportedScalar_normGradSq (Φ j) v (cmp.extensionMetric j t) (h j t) hxs t
      hvs.contMDiffAt (hm t (htime ht) x (hCU hx))
    dsimp only [ej,e,u,unitCoordinateError]
    rw [transportedScalar_derivWithin (Φ j) v hxs J t,hl,hgrad]
    have habs (α β γ θ : ℝ) : |(|α|+|β|)-(|γ|+|θ|)| ≤ |α-γ|+|β-θ| := by
      rw [show (|α|+|β|)-(|γ|+|θ|) = (|α|-|γ|)+(|β|-|θ|) by ring]
      exact (abs_add_le _ _).trans (add_le_add (abs_abs_sub_abs_le_abs_sub _ _)
        (abs_abs_sub_abs_le_abs_sub _ _))
    apply (habs _ _ _ _).trans
    rw [sub_sub_sub_cancel_left,sub_sub_sub_cancel_right]
    rw [abs_sub_comm (laplacian (LeviCivita (g t)) (g t) (v t) x)]
    linarith only [(hOp t ht x hx).1,(hOp t ht x hx).2]
  have hi := cmp.eventually_integral_sub_le hdim hab.le hwin g h Φ K hg hK p ν hν k hk hC hraw
    1 e ej (fun t ht => unitCoordinateError_continuous g v hS hJS hJ hv ht)
    hec hout hclosed heconv hτ
  filter_upwards [hi,hclosed,hchart] with j hj hc hchartj
  obtain ⟨U,_,hCU,hUs,_⟩ := hchartj
  have hu := transportedScalar_contMDiffOn (Φ j) v hC (hCU.trans hUs) hv hzero
  let μ := conjugateKernelMeasure (h j) (K j) T (Φ j p)
  have hband : (∫⁻ t in J, ∫⁻ y, ENNReal.ofReal (ej j t y) ∂μ t) ≤ ENNReal.ofReal δ := by
    apply le_trans (setLIntegral_mono' measurableSet_Icc (g := fun t =>
      ENNReal.ofReal (∫ x, e t x ∂ν t) + ENNReal.ofReal τ) ?_)
    · rw [lintegral_add_right _ measurable_const,lintegral_const,Measure.restrict_apply_univ]
      exact hbudget
    · intro t ht
      let : IsProbabilityMeasure (μ t) := (hK j).isProbabilityMeasure_conjugate ht.1
        (hwin ht).2.le le_rfl (Φ j p)
      have hh := (hc t ht).1.integrable_of_hasCompactSupport (μ := μ t)
        (HasCompactSupport.of_compactSpace _)
      have hn (y : N) : 0 ≤ ej j t y := add_nonneg (abs_nonneg _) (abs_nonneg _)
      rw [← ofReal_integral_eq_lintegral_ofReal hh (Eventually.of_forall hn)]
      exact (ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.mp (abs_le.mp (hj t ht)).2)).trans
        ENNReal.ofReal_add_le
  refine ⟨fun _ : Fin 1 => u j,fun _ => hu.mono (prod_mono hJS Subset.rfl),?_,?_⟩
  · intro i
    simp only [splittingHeatError,inv_one,ENNReal.ofReal_one,one_mul]
    exact (lintegral_mono fun t => lintegral_mono fun y =>
      ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (abs_nonneg _))).trans hband
  · intro i k'
    have heq : i = k' := Subsingleton.elim (α := Fin 1) _ _
    subst k'
    simp only [splittingGramError,inv_one,one_pow,ENNReal.ofReal_one,one_mul,ite_true]
    exact (lintegral_mono fun t => lintegral_mono fun y =>
      ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (abs_nonneg _))).trans hband

end RicciFlow.VolumeDichotomy

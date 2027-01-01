/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeEveryChartSlice
import RicciFlow.Geometry.Flow.RicciFlow.NativeHeatIntrinsicGluing

/-! # Intrinsic adjoint equation on the physical manifold -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Laplacian.MetricExtension
local notation "Eucl" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

open DifferentialGeometry.Geometry.Connection

/-- Glue compatible physical slices and convert the chart flux to the
intrinsic Laplacian with its scalar curvature reaction. -/
def nativeAdjointGluingContract (g : ℝ → SmoothRiemannianMetric I M) : Prop :=
  ∀ T : RealTimeInterval, MetricFamilySmoothOn T g → ∀ d : ℝ, Ioo 0 d ⊆ T.regular →
    let μ := fun r => riemannianVolumeMeasure I M (g r)
    ∀ (k : ∀ r, Lp ℝ 2 (μ r)) (C : ℝ → ℝ),
      (∀ (β : M) (V : Set Eucl), IsOpen V → IsCompact (closure V) →
        closure V ⊆ Chart.chartTargetEuclid (I := I) β →
        ∀ l u : ℝ, 0 < l → l < u → u < d →
        let κ := scalarHeatChartInverse (I := I) β
        let ρ := fun p : ℝ × Eucl => densityOnEuclid (g p.1) β p.2
        let A := fun i j (p : ℝ × Eucl) => weightedInvGramOnEuclid (g p.1) β i j p.2
        let R := fun p : ℝ × Eucl => metricScalarAt (g p.1) (κ p.2)
        ∃ v : ℝ × Eucl → ℝ, ContDiffOn ℝ ∞ v (Ioo l u ×ˢ V) ∧
          (∀ r ∈ Ioo l u,
            ((fun y => v (r, y)) =ᵐ[volume.restrict V] fun y => k r (κ y)) ∧
            ∀ y ∈ V, 0 ≤ v (r, y) ∧ v (r, y) ≤ C r) ∧
          ∀ p ∈ Ioo l u ×ˢ V, nativeChartHeatResidual ρ A v p = ρ p * (-R p * v p)) →
      ∃ f : ℝ → M → ℝ,
        ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (fun p : ℝ × M => f p.1 p.2)
          (Ioo 0 d ×ˢ univ) ∧
        ∀ r ∈ Ioo 0 d, ContMDiff I 𝓘(ℝ) ∞ (f r) ∧ f r =ᵐ[μ r] k r ∧
          (∀ w : M → ℝ, Continuous w → w =ᵐ[μ r] k r → w = f r) ∧
          ∀ x, (0 ≤ f r x ∧ f r x ≤ C r) ∧
            HasDerivAt (fun s => f s x)
              (laplacian (LeviCivita (g r)) (g r) (f r) x - metricScalarAt (g r) x * f r x) r

private def AdjointCharts (g : ℝ → SmoothRiemannianMetric I M) (d : ℝ)
    (k : ∀ r, Lp ℝ 2 (riemannianVolumeMeasure I M (g r))) (C : ℝ → ℝ) : Prop :=
  ∀ (β : M) (V : Set Eucl), IsOpen V → IsCompact (closure V) →
        closure V ⊆ Chart.chartTargetEuclid (I := I) β →
        ∀ l u : ℝ, 0 < l → l < u → u < d →
        let κ := scalarHeatChartInverse (I := I) β
        let ρ := fun p : ℝ × Eucl => densityOnEuclid (g p.1) β p.2
        let A := fun i j (p : ℝ × Eucl) => weightedInvGramOnEuclid (g p.1) β i j p.2
        let R := fun p : ℝ × Eucl => metricScalarAt (g p.1) (κ p.2)
        ∃ v : ℝ × Eucl → ℝ, ContDiffOn ℝ ∞ v (Ioo l u ×ˢ V) ∧
          (∀ r ∈ Ioo l u,
            ((fun y => v (r, y)) =ᵐ[volume.restrict V] fun y => k r (κ y)) ∧
            ∀ y ∈ V, 0 ≤ v (r, y) ∧ v (r, y) ≤ C r) ∧
          ∀ p ∈ Ioo l u ×ˢ V, nativeChartHeatResidual ρ A v p = ρ p * (-R p * v p)

open private ae_on_chart_of_ae_inverse from
  RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryJetBootstrap
open private equal_residual from RicciFlow.Geometry.Flow.RicciFlow.NativeHeatIntrinsicGluing
open private field_flux_slice field_time_deriv from
  RicciFlow.Geometry.Flow.RicciFlow.NativeHeatChartField
open private native_chart_coefficients from
  RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryJetBootstrap

variable {g : ℝ → SmoothRiemannianMetric I M} {d : ℝ}
variable {k : ∀ r, Lp ℝ 2 (riemannianVolumeMeasure I M (g r))} {C : ℝ → ℝ}

private lemma adjoint_patch (hu : AdjointCharts g d k C)
    {t : ℝ} (ht : t ∈ Ioo 0 d) (α : M) :
    ∃ (A : Set ℝ) (W : Set M) (f : ℝ × M → ℝ),
      IsOpen A ∧ t ∈ A ∧ A ⊆ Ioo 0 d ∧ IsOpen W ∧ α ∈ W ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ f (A ×ˢ W) ∧
      ∀ r ∈ A, (fun x => f (r, x)) =ᵐ[(riemannianVolumeMeasure I M (g r)).restrict W] k r := by
  let e := fun x=> toEuclidean (extChartAt I α x)
  have hα : e α ∈ Chart.chartTargetEuclid (I := I) α :=
    ⟨_, (extChartAt I α).map_source (mem_extChartAt_source α), rfl⟩
  obtain ⟨O, hO, hαO, hOs, hOc⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton : IsCompact {e α}) (chartTargetEuclid_isOpen (I := I) α)
    (singleton_subset_iff.mpr hα)
  obtain ⟨a, ha, hat⟩ := exists_between ht.1
  obtain ⟨b, htb, hb⟩ := exists_between ht.2
  obtain ⟨v, hv, he, _⟩ := hu α O hO hOc hOs a b ha (hat.trans htb) hb
  let W := (extChartAt I α).source ∩ e ⁻¹' O
  have hec : ContMDiffOn I 𝓘(ℝ, Eucl) ∞ e (extChartAt I α).source := by
    have hlin : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Eucl) ∞ (toEuclidean (E := E)) :=
      (toEuclidean (E := E)).contDiff.contMDiff
    simpa only [extChartAt_source, e, Function.comp_def] using hlin.comp_contMDiffOn
      (contMDiffOn_extChartAt (I := I) (x := α) (n := ∞))
  have hW : IsOpen W := hec.continuousOn.isOpen_inter_preimage
    (by rw [extChartAt_source]; exact (chartAt H α).open_source) hO
  refine ⟨Ioo a b, W, fun p => v (p.1, e p.2), isOpen_Ioo, ⟨hat, htb⟩,
    Ioo_subset_Ioo ha.le hb.le, hW,
    ⟨mem_extChartAt_source α, hαO (mem_singleton _)⟩, ?_, ?_⟩
  · have hp : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ × Eucl) ∞
        (fun p : ℝ × M => (p.1, e p.2)) (Ioo a b ×ˢ W) := by
      have hh : ContMDiffOn (𝓘(ℝ, ℝ).prod I)
          (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Eucl)) ∞ (Prod.map id e) (Ioo a b ×ˢ W) :=
        ((contMDiffOn_id : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ id (Ioo a b)).prodMap
          hec).mono (fun _ hp => ⟨hp.1, hp.2.1⟩)
      exact (contMDiffOn_prod_module_iff _).mpr ((contMDiffOn_prod_iff _).mp hh)
    exact hv.contMDiffOn.comp hp (fun _ h => ⟨h.1, h.2.2⟩)
  · intro r hr
    apply ae_on_chart_of_ae_inverse (g r) α hO.measurableSet hOc hOs
      hW.measurableSet inter_subset_left (fun _ h => h.2)
    filter_upwards [(he r hr).1, ae_restrict_mem hO.measurableSet] with z hz hm
    have hzt := toEuclidean_symm_mem_target (I := I) (hOs (subset_closure hm))
    dsimp only [e]
    rw [(extChartAt I α).right_inv hzt, ContinuousLinearEquiv.apply_symm_apply]
    exact hz

local notation "P" => ℝ × Eucl

omit [SigmaCompactSpace M] in
private lemma adjoint_field {T : RealTimeInterval} (hg : MetricFamilySmoothOn T g)
    {J : Set ℝ} (hJ : IsOpen J) (hr : J ⊆ T.regular)
    (α : M) {O : Set Eucl} (hO : IsOpen O)
    (hs : O ⊆ Chart.chartTargetEuclid (I := I) α)
    (u : ℝ → M → ℝ) (hu : ∀ t ∈ J, ContMDiff I 𝓘(ℝ) ∞ (u t)) :
    let κ := scalarHeatChartInverse (I := I) α
    let ρ := fun p : P => densityOnEuclid (g p.1) α p.2
    let A := fun i j (p : P) => weightedInvGramOnEuclid (g p.1) α i j p.2
    let w := fun p : P => u p.1 (κ p.2)
    ContDiffOn ℝ ∞ w (J ×ˢ O) →
    ∀ t ∈ J, ∀ y ∈ O,
      nativeChartHeatResidual ρ A w (t, y) =
        ρ (t, y) * (-metricScalarAt (g t) (κ y) * w (t, y)) →
      HasDerivAt (fun r => u r (κ y))
        (laplacian (LeviCivita (g t)) (g t) (u t) (κ y) -
          metricScalarAt (g t) (κ y) * u t (κ y)) t := by
  intro κ ρ A w hw t ht y hy he
  have hA (i j) : ContDiffOn ℝ ∞ (A i j) (J ×ˢ O) :=
    ((native_chart_coefficients hg α).2.2.1 i j).mono (Set.prod_mono hr hs)
  have hl := laplacian_eq_canonicalEuclid_divergence (g t) α isOpen_univ (hu t ht).contMDiffOn
    (hs hy) (mem_univ _)
  have hsum : (∑ i, ∑ j, fderiv ℝ (fun q : P =>
      A i j q * fderiv ℝ w q (0, EuclideanSpace.single i 1)) (t, y)
        (0, EuclideanSpace.single j 1)) =
      ∑ i, ∑ j, fderiv ℝ (fun z => A i j (t, z) *
        fderiv ℝ (fun z => w (t, z)) z (EuclideanSpace.single i 1)) y
          (EuclideanSpace.single j 1) := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact field_flux_slice hJ hO (hw.of_le (by simp)) ((hA i j).of_le (by simp)) ht hy _ _
  have hpos : 0 < ρ (t, y) := densityOnEuclid_pos (g t) α (hs hy)
  have hd : HasDerivAt (fun r => u r (κ y)) (fderiv ℝ w (t, y) (1, 0)) t :=
    field_time_deriv ((hw.contDiffAt ((hJ.prod hO).mem_nhds ⟨ht, hy⟩)).differentiableAt
      (by simp))
  simp only [nativeChartHeatResidual, jetDirection] at he
  rw [hsum] at he
  apply hd.congr_deriv
  rw [hl]
  change _ = (ρ (t, y))⁻¹ * _ - metricScalarAt (g t) (κ y) * w (t, y)
  apply mul_left_cancel₀ hpos.ne'
  rw [mul_sub, mul_inv_cancel_left₀ hpos.ne']
  rw [neg_mul, mul_neg] at he
  linarith only [he]

private lemma adjoint_intrinsic {T : RealTimeInterval} (hg : MetricFamilySmoothOn T g)
    (hr : Ioo 0 d ⊆ T.regular) (hc : AdjointCharts g d k C) {f : ℝ → M → ℝ}
    (hf : ∀ r ∈ Ioo 0 d, ContMDiff I 𝓘(ℝ) ∞ (f r))
    (he : ∀ r ∈ Ioo 0 d, f r =ᵐ[riemannianVolumeMeasure I M (g r)] k r)
    (t : ℝ) (ht : t ∈ Ioo 0 d) (x : M) :
    (0 ≤ f t x ∧ f t x ≤ C t) ∧
      HasDerivAt (fun r => f r x)
        (laplacian (LeviCivita (g t)) (g t) (f t) x - metricScalarAt (g t) x * f t x) t := by
  let y := toEuclidean (extChartAt I x x)
  let κ := scalarHeatChartInverse (I := I) x
  have hy : y ∈ Chart.chartTargetEuclid (I := I) x :=
    ⟨_, (extChartAt I x).map_source (mem_extChartAt_source x), rfl⟩
  have hx : κ y = x := by
    simp only [κ, y, scalarHeatChartInverse, ContinuousLinearEquiv.symm_apply_apply,
      (extChartAt I x).left_inv (mem_extChartAt_source x)]
  obtain ⟨O, ho, hyo, hs, hco⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton : IsCompact {y}) (chartTargetEuclid_isOpen (I := I) x)
    (singleton_subset_iff.mpr hy)
  obtain ⟨a, ha, hat⟩ := exists_between ht.1
  obtain ⟨b, htb, hb⟩ := exists_between ht.2
  obtain ⟨w, hw, hwv, hp⟩ := hc x O ho hco hs a b ha (hat.trans htb) hb
  have hi : Ioo a b ⊆ Ioo 0 d := Ioo_subset_Ioo ha.le hb.le
  have hk : ContinuousOn κ O :=
    (contMDiffOn_chart_symm (I := I) x).continuousOn.mono (subset_closure.trans hs)
  let u := fun p : P => f p.1 (κ p.2)
  have heq : EqOn u w (Ioo a b ×ˢ O) := by
    rintro ⟨r, z⟩ ⟨hrt, hz⟩
    have he' : (fun q => f r (κ q)) =ᵐ[volume.restrict O] fun q => w (r, q) :=
      EventuallyEq.trans (ae_chartInverse_of_ae (g r) x ho.measurableSet
        hco hs (he r (hi hrt))) (hwv r hrt).1.symm
    exact Measure.eqOn_open_of_ae_eq he' ho ((hf r (hi hrt)).continuous.comp_continuousOn hk)
      (hw.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ hq => ⟨hrt, hq⟩)) hz
  have hmem : (t, y) ∈ Ioo a b ×ˢ O := ⟨⟨hat, htb⟩, hyo (mem_singleton _)⟩
  have hnear : u =ᶠ[𝓝 (t, y)] w :=
    ((isOpen_Ioo.prod ho).eventually_mem hmem).mono fun _ h => heq h
  have bound := (hwv t hmem.1).2 y hmem.2
  have hu : f t (κ y) = w (t, y) := heq hmem
  have hd := adjoint_field hg isOpen_Ioo (hi.trans hr) x ho (subset_closure.trans hs) f
    (fun r h => hf r (hi h)) (hw.congr heq) t hmem.1 y hmem.2
  have hid : HasDerivAt (fun r => f r (κ y))
      (laplacian (LeviCivita (g t)) (g t) (f t) (κ y) -
        metricScalarAt (g t) (κ y) * f t (κ y)) t := by
    apply hd
    exact (equal_residual hnear).trans ((hp _ hmem).trans (by rw [← hu]))
  rw [← hu, hx] at bound
  rw [hx] at hid
  exact ⟨bound, hid⟩

/-- Use the moving measure at each overlap. Its open sets have positive
volume, so equality of continuous slices holds throughout the overlap. -/
theorem native_adjoint_gluing (g : ℝ → SmoothRiemannianMetric I M) :
    nativeAdjointGluingContract g := by
  classical
  intro T hg d hr μ k C hu
  let (t : ℝ) : (μ t).IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure (g t)
  have hloc (t : ℝ) (ht : t ∈ Ioo 0 d) :
      ∃ z : M → ℝ, Continuous z ∧ z =ᵐ[μ t] k t := by
    have h : ∃ z : M → ℝ, ContinuousOn z univ ∧ z =ᵐ[(μ t).restrict univ] k t := by
      apply exists_continuousOn_ae_eq_of_isLindelof (μ t) isLindelof_univ
      intro x _
      obtain ⟨A, W, w, _, htA, _, hW, hxW, hw, he⟩ :=
        adjoint_patch (g := g) (k := k) (C := C) hu ht x
      exact ⟨W, fun y => w (t, y), hW, hxW, subset_univ _,
        hw.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun _ hy => ⟨htA, hy⟩), he t htA⟩
    simpa only [continuousOn_univ, Measure.restrict_univ] using h
  choose! f hf he using hloc
  have hsm : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (fun p : ℝ × M => f p.1 p.2)
      (Ioo 0 d ×ˢ univ) := by
    apply contMDiffOn_of_locally_contMDiffOn
    intro p hp
    obtain ⟨A, W, w, hA, htA, hsub, hW, hxW, hw, hew⟩ :=
      adjoint_patch (g := g) (k := k) (C := C) hu hp.1 p.2
    have hEq : EqOn (fun p : ℝ × M => f p.1 p.2) w (A ×ˢ W) := by
      rintro ⟨t, x⟩ ⟨ht, hx⟩
      have hft : f t =ᵐ[(μ t).restrict W] k t := ae_restrict_of_ae (he t (hsub ht))
      have hwt : ContinuousOn (fun y => w (t, y)) W :=
        hw.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun _ hy => ⟨ht, hy⟩)
      exact (μ t).eqOn_open_of_ae_eq (hft.trans (hew t ht).symm) hW
        (hf t (hsub ht)).continuousOn hwt hx
    exact ⟨A ×ˢ W, hA.prod hW, ⟨htA, hxW⟩, (hw.congr hEq).mono inter_subset_right⟩
  have hs (t : ℝ) (ht : t ∈ Ioo 0 d) : ContMDiff I 𝓘(ℝ) ∞ (f t) := by
    intro x
    have hp := hsm.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
      (show (t, x) ∈ Ioo 0 d ×ˢ (univ : Set M) from ⟨ht, mem_univ x⟩))
    exact hp.comp x ((contMDiffAt_const (c := t)).prodMk contMDiffAt_id)
  refine ⟨f, hsm, ?_⟩
  intro t ht
  refine ⟨hs t ht, he t ht, ?_, adjoint_intrinsic hg hr hu hs he t ht⟩
  intro w hw hwe
  exact (μ t).eq_of_ae_eq (hwe.trans (he t ht).symm) hw (hf t ht)

end DifferentialGeometry.PDE.RicciFlow
end

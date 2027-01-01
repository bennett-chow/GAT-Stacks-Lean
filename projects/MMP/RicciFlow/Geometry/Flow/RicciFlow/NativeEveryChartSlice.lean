/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeReactionPointwise

/-! # Identification at every chart time -/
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

/-- Physical weak continuity suffices to identify a continuous lift
on every interior slice, including its pointwise bounds. -/
def nativeEveryChartSliceContract (g : ℝ → SmoothRiemannianMetric I M) : Prop :=
  ∀ T : RealTimeInterval, MetricFamilySmoothOn T g →
    ∀ a b : ℝ, Ioo a b ⊆ T.regular →
    let μ := fun t => riemannianVolumeMeasure I M (g t)
    ∀ (k : ∀ t, Lp ℝ 2 (μ t)) (C : ℝ → ℝ),
      (∀ t ∈ Ioo a b, ∀ᵐ x ∂μ t, 0 ≤ k t x ∧ k t x ≤ C t) →
      (∀ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f → HasCompactSupport f →
        ContinuousOn (fun t => ∫ x, k t x * f x ∂μ t) (Ioo a b)) →
      ∀ (β : M) (O : Set Eucl), IsOpen O → IsCompact (closure O) →
        closure O ⊆ Chart.chartTargetEuclid (I := I) β →
        let κ := scalarHeatChartInverse (I := I) β
        ∀ v : ℝ × Eucl → ℝ, ContinuousOn v (Ioo a b ×ˢ O) →
          (∀ᵐ t ∂volume.restrict (Icc a b),
            (fun y => v (t, y)) =ᵐ[volume.restrict O] fun y => k t (κ y)) →
          ∀ t ∈ Ioo a b,
            ((fun y => v (t, y)) =ᵐ[volume.restrict O] fun y => k t (κ y)) ∧
            ∀ y ∈ O, 0 ≤ v (t, y) ∧ v (t, y) ≤ C t

open private chartPullback_support integral_chartPullback from
  RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryChartEquation
open private native_chart_coefficients from
  RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryJetBootstrap

private lemma compact_slice_pair {n : ℕ} {O : Set (EuclideanSpace ℝ (Fin n))}
    {J : Set ℝ} (ho : IsOpen O) (hj : IsOpen J)
    {v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContinuousOn v (J ×ˢ O))
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hp : Continuous φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ O) :
    ContinuousOn (fun r => ∫ y in O, v (r, y) * φ y) J := by
  let Z := fun r y => v (r, y) * φ y
  apply continuousOn_integral_of_compact_support (f := Z) hc _ (fun r y _ hy =>
    mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport hy))
  intro p h
  by_cases hy : p.2 ∈ O
  · exact ((hv.continuousAt ((hj.prod ho).mem_nhds ⟨h.1, hy⟩)).mul
      (hp.continuousAt.comp (continuousAt_snd (p := p)))).continuousWithinAt
  · have hz : Z.uncurry =ᶠ[𝓝 p] (fun _ => (0 : ℝ)) := by
      filter_upwards [continuousAt_snd (p := p) |>.eventually
        ((isClosed_tsupport φ).isOpen_compl.mem_nhds (mt (@hs p.2) hy))] with q hq
      exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport hq)
    exact (continuousAt_const.congr_of_eventuallyEq hz).continuousWithinAt

private lemma slice_separation {n : ℕ} {O : Set (EuclideanSpace ℝ (Fin n))}
    (ho : IsOpen O) (v k : EuclideanSpace ℝ (Fin n) → ℝ) (hv : ContinuousOn v O)
    (hk : MemLp k 2 (volume.restrict O))
    (he : ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ O → (∫ y in O, v y * φ y) = ∫ y in O, k y * φ y) :
    v =ᵐ[volume.restrict O] k := by
  have hl := hk.locallyIntegrable (by norm_num)
  have hj : LocallyIntegrableOn k O volume := locallyIntegrableOn_of_locallyIntegrable_restrict hl
  have hh : LocallyIntegrableOn (v - k) O volume := (hv.locallyIntegrableOn ho.measurableSet).sub hj
  suffices hz : ∀ᵐ y ∂volume, y ∈ O → (v - k) y = 0 by
    filter_upwards [(ae_restrict_iff' ho.measurableSet).mpr hz] with y hy
    exact sub_eq_zero.mp hy
  apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero hh
  intro φ hp hc hs
  have hvφ : Continuous (fun y => v y * φ y) := by
    exact (hv.mul hp.continuous.continuousOn).continuous_of_tsupport_subset ho
      (tsupport_mul_subset_right.trans hs)
  have hi := hvφ.integrable_of_hasCompactSupport (μ := volume) hc.mul_left
  have hjφ : Integrable (fun y => k y * φ y) (volume.restrict O) :=
    hl.integrable_smul_right_of_hasCompactSupport hp.continuous hc
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := O) (fun y hy => by
    rw [image_eq_zero_of_notMem_tsupport (mt (@hs y) hy), zero_smul])]
  simp only [smul_eq_mul, Pi.sub_apply]
  simp_rw [mul_comm (φ _), sub_mul]
  rw [integral_sub hi.restrict hjφ, he φ hp hc hs, sub_self]

/-- Compact spatial tests determine the physical slice at every interior
time. Both comparisons use the moving metric volume. -/
theorem native_every_chart_slice (g : ℝ → SmoothRiemannianMetric I M) :
    nativeEveryChartSliceContract g := by
  intro T hg a b ht μ k C hk hw β O ho hc hs κ v hv he t h
  let ρ := fun p : ℝ × Eucl => densityOnEuclid (g p.1) β p.2
  let w := fun r y => k r (κ y)
  have hO := subset_closure.trans hs
  obtain ⟨_, hρ, _, hne⟩ := native_chart_coefficients hg β
  have hd : ContinuousOn ρ (Ioo a b ×ˢ O) :=
    hρ.continuousOn.mono (Set.prod_mono ht hO)
  have hv' : ContinuousOn (fun y => v (t, y)) O :=
    hv.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => ⟨h, hy⟩)
  have hd' : ContinuousOn (fun y => ρ (t, y)) (closure O) :=
    hρ.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hy => ⟨ht h, hs hy⟩)
  have hx : MemLp (fun y => ρ (t, y)) ∞ (volume.restrict O) :=
    hd'.memLp_top_of_subset_isCompact hc ho.measurableSet subset_closure
  have hy : MemLp (w t) 2 (volume.restrict O) :=
    (Lp.memLp _).ae_eq (chartRestrictionLp_coeFn (g t) β ho.measurableSet hc hs 2 (k t))
  have hpair : (fun y => ρ (t, y) * v (t, y)) =ᵐ[volume.restrict O]
      fun y => ρ (t, y) * w t y := by
    apply slice_separation ho _ _ ((hd'.mono subset_closure).mul hv') (hx.fun_mul hy)
    intro φ hp hpc hps
    let ψ := Chart.chartPullback I β φ
    have hp' : ContMDiff I 𝓘(ℝ) ∞ ψ := Chart.chartPullback_contMDiff β hp hpc (hps.trans hO)
    have hpc' : HasCompactSupport ψ := (chartPullback_support β hpc (hps.trans hO)).1
    have hh (r : ℝ) : (∫ x, k r x * ψ x ∂μ r) = ∫ y in O, ρ (r, y) * w r y * φ y :=
      integral_chartPullback (g r) β (Lp.stronglyMeasurable (k r)).measurable
        hp.continuous.measurable hpc hO hps
    have hs₁ : ContinuousOn (fun r => ∫ y in O, ρ (r, y) * w r y * φ y) (Ioo a b) :=
      (hw ψ hp' hpc').congr (fun r _ => (hh r).symm)
    have hs₂ := compact_slice_pair ho isOpen_Ioo (hd.mul hv) hp.continuous hpc hps
    have hlim : (fun r => ∫ y in O, ρ (r, y) * v (r, y) * φ y) =ᵐ[volume.restrict (Ioo a b)]
        fun r => ∫ y in O, ρ (r, y) * w r y * φ y := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self he] with r hr
      apply integral_congr_ae
      filter_upwards [hr] with y hy'
      exact congrArg (fun z => ρ (r, y) * z * φ y) hy'
    exact Measure.eqOn_open_of_ae_eq hlim isOpen_Ioo hs₂ hs₁ h
  have heq : (fun y => v (t, y)) =ᵐ[volume.restrict O] w t := by
    filter_upwards [hpair, ae_restrict_mem ho.measurableSet] with y hy₁ hy₂
    exact mul_left_cancel₀ (hne (t, y) ⟨ht h, hO hy₂⟩) hy₁
  refine ⟨heq, ?_⟩
  have hb : ∀ᵐ y ∂volume.restrict O, 0 ≤ v (t, y) ∧ v (t, y) ≤ C t := by
    filter_upwards [heq, ae_chartInverse_of_ae (g t) β ho.measurableSet hc hs (hk t h)]
      with y hy' hy₁
    rw [hy']
    exact hy₁
  have hl : (fun y => max 0 (v (t, y))) =ᵐ[volume.restrict O] fun y => v (t, y) :=
    hb.mono fun _ hy' => max_eq_right hy'.1
  have hu : (fun y => min (v (t, y)) (C t)) =ᵐ[volume.restrict O] fun y => v (t, y) :=
    hb.mono fun _ hy' => min_eq_left hy'.2
  intro y hy'
  exact ⟨max_eq_right_iff.mp (Measure.eqOn_open_of_ae_eq hl ho
    (continuousOn_const.sup hv') hv' hy'), min_eq_left_iff.mp
      (Measure.eqOn_open_of_ae_eq hu ho (hv'.inf continuousOn_const) hv' hy')⟩

end DifferentialGeometry.PDE.RicciFlow
end

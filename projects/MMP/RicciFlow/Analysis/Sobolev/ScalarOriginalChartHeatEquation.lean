/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarOriginalChartSmoothRepresentative
import RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryChartEquation
import DifferentialGeometry.Geometry.Operator.Laplacian.LocalVossWeyl
import DifferentialGeometry.Analysis.Parabolic.WeakEquationClassical

/-! The native Laplace–Beltrami operator and the physical heat equation in canonical charts. -/
noncomputable section
open Bundle Set MeasureTheory Filter Manifold
open scoped Manifold ContDiff Topology ENNReal BigOperators
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral


namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral

section Coordinates
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

open DifferentialGeometry.Tensor.Coordinates

/-- The inverse of the canonical Euclidean manifold chart. -/
def scalarHeatChartInverse (α : M)
    (z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) : M :=
  (extChartAt I α).symm ((toEuclidean (E := E)).symm z)

private lemma partial_canonical (i : Fin (Module.finrank ℝ E)) (f : E → ℝ)
    (z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    partialDeriv i f ((toEuclidean (E := E)).symm z) =
      fderiv ℝ (fun y => f ((toEuclidean (E := E)).symm y)) z
        (EuclideanSpace.single i 1) := by
  change _ = fderiv ℝ (f ∘ (toEuclidean (E := E)).symm) z _
  rw [partialDeriv, (toEuclidean (E := E)).symm.comp_right_fderiv,
    ContinuousLinearMap.comp_apply, chartModelBasis_apply]
  rfl

/-- The positive div–grad Laplacian, in the exact canonical coordinates of the
physical weak equation. This includes rank zero and arbitrary local smooth scalars. -/
theorem laplacian_eq_canonicalEuclid_divergence
    (g : SmoothRiemannianMetric I M) (α : M) {W : Set M} {f : M → ℝ}
    (hW : IsOpen W) (hf : ContMDiffOn I 𝓘(ℝ) ∞ f W)
    {z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hz : z ∈ Chart.chartTargetEuclid (I := I) α)
    (hzW : scalarHeatChartInverse (I := I) α z ∈ W) :
    laplacian (LeviCivita g) g f (scalarHeatChartInverse (I := I) α z) =
      (densityOnEuclid (I := I) g α z)⁻¹ *
        ∑ i, ∑ j, fderiv ℝ (fun y =>
          weightedInvGramOnEuclid (I := I) g α i j y *
            fderiv ℝ (fun w => f (scalarHeatChartInverse (I := I) α w)) y
              (EuclideanSpace.single i 1)) z (EuclideanSpace.single j 1) := by
  classical
  have hzt : (toEuclidean (E := E)).symm z ∈ (extChartAt I α).target :=
    toEuclidean_symm_mem_target hz
  have hzs : scalarHeatChartInverse (I := I) α z ∈ (chartAt H α).source := by
    simpa only [scalarHeatChartInverse, extChartAt_source] using (extChartAt I α).map_target hzt
  have hn : chartTargetEuclid (I := I) α ∈ 𝓝 z :=
    (chartTargetEuclid_isOpen α).mem_nhds hz
  have hcs : ContDiffAt ℝ ∞ (fun w => f (scalarHeatChartInverse (I := I) α w)) z :=
    ((hf.contMDiffAt (hW.mem_nhds hzW)).comp z
      ((Laplacian.MetricExtension.contMDiffOn_chart_symm α).contMDiffAt hn)).contDiffAt
  have hd (i : Fin (Module.finrank ℝ E)) : DifferentiableAt ℝ
      (fun w => fderiv ℝ (fun w => f (scalarHeatChartInverse (I := I) α w)) w
        (EuclideanSpace.single i 1)) z :=
    (hcs.fderiv_right (m := 1) (by simp)).differentiableAt (by norm_num) |>.clm_apply
      (differentiableAt_const _)
  have hB (i j : Fin (Module.finrank ℝ E)) : DifferentiableAt ℝ
      (weightedInvGramOnEuclid (I := I) g α i j) z :=
    ((weightedInvGramOnEuclid_contDiffOn g α i j).contDiffAt hn).differentiableAt (by simp)
  have hfun (j : Fin (Module.finrank ℝ E)) :
      (fun y => chartVossWeylIntegrand g α f j ((toEuclidean (E := E)).symm y)) =
        fun y => ∑ i, weightedInvGramOnEuclid (I := I) g α j i y *
          fderiv ℝ (fun w => f (scalarHeatChartInverse (I := I) α w)) y
            (EuclideanSpace.single i 1) := by
    funext y
    simp only [chartVossWeylIntegrand, gradChartCoeffOnE, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [partial_canonical]
    simp only [weightedInvGramOnEuclid, densityOnEuclid, invGramOnEuclid,
      chartInvGramOnE, chartDensityOnE, scalarOnE, scalarHeatChartInverse]
    ring
  rw [laplacian_eq_chartVossWeyl_of_contMDiffOn g α hW hzW hf hzs,
    chartVossWeylLaplacian, show extChartAt I α (scalarHeatChartInverse (I := I) α z) =
      (toEuclidean (E := E)).symm z from (extChartAt I α).right_inv hzt,
    div_eq_inv_mul]
  change _ * _ = _ * _
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [partial_canonical, hfun]
  have hs := fderiv_fun_sum (u := Finset.univ) (fun i _ => (hB j i).mul (hd i))
  simp only [Pi.mul_apply] at hs
  rw [hs]
  simp only [sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  have he : (fun y => weightedInvGramOnEuclid (I := I) g α j i y *
      fderiv ℝ (fun w => f (scalarHeatChartInverse (I := I) α w)) y
        (EuclideanSpace.single i 1)) =ᶠ[𝓝 z]
      (fun y => weightedInvGramOnEuclid (I := I) g α i j y *
      fderiv ℝ (fun w => f (scalarHeatChartInverse (I := I) α w)) y
        (EuclideanSpace.single i 1)) := by
    filter_upwards [hn] with y hy
    rw [weightedInvGramOnEuclid_symm_of_mem g α j i hy]
  exact congrArg (fun L => L (EuclideanSpace.single j 1)) (he.fderiv_eq (𝕜 := ℝ))

end Coordinates
/-- The original Euclidean manifold model, including rank zero. -/
abbrev ScalarHeatModel (n : ℕ) := EuclideanSpace ℝ (Fin n)
section Physical
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (ScalarHeatModel n) M]
  [IsManifold 𝓘(ℝ, ScalarHeatModel n) ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "I0" => 𝓘(ℝ, ScalarHeatModel n)
local notation "Eucl" => EuclideanSpace ℝ (Fin (Module.finrank ℝ (ScalarHeatModel n)))

/-- Actual #691 local product-L² data, with the original metric coefficients,
physical source and curvature sign. Local weak derivatives and the weak equation
are inputs from the existing producer; a classical equation is NOT an input. -/
def HasLocalPhysicalHeatData (g : ℝ → SmoothRiemannianMetric I0 M)
    (A : Set ℝ) (u h : ℝ × M → ℝ) : Prop :=
  ∀ t ∈ A, ∀ x : M, ∃ (α : M) (c d : ℝ) (O : Set Eucl),
    c < t ∧ t < d ∧ Icc c d ⊆ A ∧ IsOpen O ∧ IsCompact (closure O) ∧
    closure O ⊆ Chart.chartTargetEuclid (I := I0) α ∧
    x ∈ (extChartAt I0 α).source ∧ toEuclidean (extChartAt I0 α x) ∈ O ∧
    let μ := (volume.restrict (Icc c d)).prod (volume.restrict O)
    let κ := scalarHeatChartInverse (I := I0) α
    let ρ := fun p : ℝ × Eucl => densityOnEuclid (I := I0) (g p.1) α p.2
    let B := fun i j (p : ℝ × Eucl) => weightedInvGramOnEuclid (I := I0) (g p.1) α i j p.2
    let S := fun p : ℝ × Eucl => metricScalarAt (g p.1) (κ p.2)
    ∃ (U Hsrc : Lp ℝ 2 μ) (DU : Fin (Module.finrank ℝ (ScalarHeatModel n)) → Lp ℝ 2 μ),
      (U =ᵐ[μ] fun p => u (p.1, κ p.2)) ∧
      (Hsrc =ᵐ[μ] fun p => h (p.1, κ p.2)) ∧
      (∀ i, ∀ᵐ r ∂volume.restrict (Icc c d),
        _root_.DeGiorgi.HasWeakPartialDeriv i
          (fun y => DU i (r, y)) (fun y => U (r, y)) O) ∧
      ∀ φ : ℝ × Eucl → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo c d ×ˢ O →
        let T := fun p => ρ p * U p * fderiv ℝ φ p (1, 0)
        let G := fun p => ∑ i, ∑ j, B i j p * DU i p *
          fderiv ℝ φ p (0, EuclideanSpace.single j 1)
        let F := fun p => ρ p * (Hsrc p - S p * U p) * φ p
        Integrable T μ ∧ Integrable G μ ∧ Integrable F μ ∧
          (∫ p, T p ∂μ) = (∫ p, G p ∂μ) - ∫ p, F p ∂μ

/-- Full #766 same-representative conclusion, retained rather than replacing its
raw physical measure or every-chart/every-jet quantifiers. -/
def RepresentsScalarHeatData (g₀ : SmoothRiemannianMetric I0 M) (A : Set ℝ)
    (u U : ℝ × M → ℝ) : Prop :=
  ContMDiffOn (𝓘(ℝ).prod I0) 𝓘(ℝ) ∞ U (A ×ˢ univ) ∧
  u =ᵐ[(volume.restrict A).prod (riemannianVolumeMeasure I0 M g₀)] U ∧
  (∀ z : ℝ × M → ℝ, ContinuousOn z (A ×ˢ univ) →
    z =ᵐ[(volume.restrict A).prod (riemannianVolumeMeasure I0 M g₀)] u → EqOn z U (A ×ˢ univ)) ∧
  ∀ (x : M) (c d : ℝ), c < d → Icc c d ⊆ A →
    ∀ O : Set (ScalarHeatModel n), IsOpen O → O ⊆ (extChartAt I0 x).target →
      ContDiffOn ℝ ∞ (manifoldChartPullback x U) (Ioo c d ×ˢ O) ∧
      (manifoldChartPullback x u =ᵐ[(volume.restrict (Icc c d)).prod (volume.restrict O)]
        manifoldChartPullback x U) ∧
      ∀ (m : ℕ) (J : List (JetDirection n) →
          Lp ℝ 2 ((volume.restrict (Icc c d)).prod (volume.restrict O))),
        HasProductWeakJet m ((volume.restrict (Icc c d)).prod (volume.restrict O))
          (Ioo c d ×ˢ O) (manifoldChartPullback x u) J →
        ∀ w, w.length ≤ m → J w =ᵐ[(volume.restrict (Icc c d)).prod (volume.restrict O)]
          coefficientJet (manifoldChartPullback x U) w

/-- Actual physical forced heat equation, positive div-grad convention. -/
def SolvesPhysicalHeat (g : ℝ → SmoothRiemannianMetric I0 M)
    (A : Set ℝ) (h U : ℝ × M → ℝ) : Prop :=
  ∀ t ∈ A, ∀ x : M, HasDerivAt (fun r => U (r, x))
    (laplacian (LeviCivita (g t)) (g t) (fun y => U (t, y)) x + h (t, x)) t


private def heatMetricFamily (D : RealTimeInterval)
    (g : ℝ → SmoothRiemannianMetric I0 M) : MetricConnectionFamilyOn (I := I0) (M := M) D where
  metric := g
  connection t := leviCivitaConnectionOfMetric (g t)
  metricCompatible t := leviCivitaConnectionOfMetric_isMetricCompatible (g t)

private lemma canonical_pullback_represents {g₀ : SmoothRiemannianMetric I0 M}
    {A : Set ℝ} {u U : ℝ × M → ℝ} (hU : RepresentsScalarHeatData g₀ A u U)
    (α : M) {c d : ℝ} (hcd : c < d) (hc : Icc c d ⊆ A)
    {O : Set Eucl} (hO : IsOpen O) (hOs : O ⊆ Chart.chartTargetEuclid (I := I0) α) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Eucl => U (p.1, scalarHeatChartInverse (I := I0) α p.2))
      (Ioo c d ×ˢ O) ∧
    (fun p : ℝ × Eucl => u (p.1, scalarHeatChartInverse (I := I0) α p.2)) =ᵐ[
      (volume.restrict (Icc c d)).prod (volume.restrict O)]
      (fun p => U (p.1, scalarHeatChartInverse (I := I0) α p.2)) := by
  let e := toEuclidean (E := ScalarHeatModel n)
  let O' : Set (ScalarHeatModel n) := e ⁻¹' O
  have hO' : IsOpen O' := hO.preimage e.continuous
  have hOs' : O' ⊆ (extChartAt I0 α).target := by
    intro y hy
    simpa only [e, ContinuousLinearEquiv.symm_apply_apply] using
      (toEuclidean_symm_mem_target (I := I0) (hOs hy))
  obtain ⟨hsm, hae, _⟩ := hU.2.2.2 α c d hcd hc O' hO' hOs'
  let T : (ℝ × ScalarHeatModel n) ≃L[ℝ] (ℝ × Eucl) :=
    (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr e
  have : (Measure.map e.symm (volume : Measure Eucl)).IsAddHaarMeasure :=
    e.symm.isAddHaarMeasure_map volume
  have hq : Measure.QuasiMeasurePreserving e.symm (volume : Measure Eucl)
      (volume : Measure (ScalarHeatModel n)) :=
    ⟨e.symm.continuous.measurable, Measure.absolutelyContinuous_isAddHaarMeasure _ _⟩
  have hqR := hq.restrict (s := O) (t := O') (by
    intro y hy; simpa only [O', mem_preimage, ContinuousLinearEquiv.apply_symm_apply] using hy)
  have hae' := (MeasureTheory.QuasiMeasurePreserving.prodMap
    (MeasurePreserving.id (volume.restrict (Icc c d))).quasiMeasurePreserving hqR).ae_eq_comp hae
  refine ⟨?_, ?_⟩
  · exact hsm.comp T.symm.contDiff.contDiffOn (fun p hp => by
      exact ⟨hp.1, by simpa only [O', T, ContinuousLinearEquiv.prodCongr_symm,
      ContinuousLinearEquiv.prodCongr_apply,
        ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.refl_apply,
        mem_preimage, ContinuousLinearEquiv.apply_symm_apply] using hp.2⟩)
  · exact hae'

omit [T2Space M] [SigmaCompactSpace M] in
private lemma heat_density_smooth {D : RealTimeInterval}
    {g : ℝ → SmoothRiemannianMetric I0 M} (hg : MetricFamilySmoothOn D g)
    {J : Set ℝ} (hJ : J ⊆ D.regular) (α : M) {O : Set Eucl}
    (hOs : O ⊆ Chart.chartTargetEuclid (I := I0) α) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Eucl => densityOnEuclid (g p.1) α p.2) (J ×ˢ O) :=
  (densityOnEuclid_family_contDiffOn (G := heatMetricFamily D g) hg hJ α).mono
    (prod_mono Subset.rfl hOs)

omit [T2Space M] [SigmaCompactSpace M] in
private lemma heat_weighted_smooth {D : RealTimeInterval}
    {g : ℝ → SmoothRiemannianMetric I0 M} (hg : MetricFamilySmoothOn D g)
    {J : Set ℝ} (hJ : J ⊆ D.regular) (α : M) {O : Set Eucl}
    (hOs : O ⊆ Chart.chartTargetEuclid (I := I0) α) (i j : Fin (Module.finrank ℝ (ScalarHeatModel
      n))) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Eucl => weightedInvGramOnEuclid (g p.1) α i j p.2)
      (J ×ˢ O) := by
  apply weightedInvGramOnEuclid_family_contDiffOn (G := heatMetricFamily D g) hg hJ α _ i j
  simpa only [Chart.chartTargetEuclid, (isOpen_extChartAt_target (I := I0) α).interior_eq] using hOs

omit [SigmaCompactSpace M] in
private lemma heat_density_derivative {D : RealTimeInterval}
    {g : ℝ → SmoothRiemannianMetric I0 M} (hg : MetricFamilySmoothOn D g)
    {t : ℝ} (ht : t ∈ D.regular)
    (hpde : ∀ (x : M) (v w : TangentSpace I0 x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (α : M) {y : Eucl} (hy : y ∈ Chart.chartTargetEuclid (I := I0) α) :
    HasDerivAt (fun r => densityOnEuclid (g r) α y)
      (-metricScalarAt (g t) (scalarHeatChartInverse (I := I0) α y) *
        densityOnEuclid (g t) α y) t := by
  have hd := hasDerivAt_densityOnEuclid (G := heatMetricFamily D g) hg ht α hy
  change HasDerivAt _ (((1 / 2) * traceTimeDerivMetric (I := I0) g t _) * _) t at hd
  rw [PDE.RicciFlow.traceTimeDerivMetric_eq_neg_two_scalar_of_ricciFlow g hpde] at hd
  exact hd.congr_deriv (by dsimp only [scalarHeatChartInverse, heatMetricFamily]; ring)

omit [SigmaCompactSpace M] in
private lemma heat_scalar_continuous {D : RealTimeInterval}
    {g : ℝ → SmoothRiemannianMetric I0 M} (hg : MetricFamilySmoothOn D g)
    {J : Set ℝ} (hJ : J ⊆ D.regular)
    (hpde : ∀ t ∈ J, ∀ (x : M) (v w : TangentSpace I0 x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (α : M) {O : Set Eucl} (hOs : O ⊆ Chart.chartTargetEuclid (I := I0) α) :
    ContinuousOn (fun p : ℝ × Eucl => metricScalarAt (g p.1)
      (scalarHeatChartInverse (I := I0) α p.2)) (J ×ˢ O) := by
  have ht := (traceTimeDerivMetric_comp_chartInverse_continuousOn
    (G := heatMetricFamily D g) hg hJ α).mono (prod_mono Subset.rfl hOs)
  apply (ht.const_mul (-1/2)).congr
  intro p hp
  change metricScalarAt (g p.1) _ = (-1/2) * traceTimeDerivMetric (I := I0) g p.1 _
  rw [PDE.RicciFlow.traceTimeDerivMetric_eq_neg_two_scalar_of_ricciFlow g (hpde p.1 hp.1)]
  dsimp only [scalarHeatChartInverse]
  ring

omit [T2Space M] [SigmaCompactSpace M] in
private lemma heat_pullback_continuous {A J : Set ℝ} {h : ℝ × M → ℝ}
    (hh : ContinuousOn h (A ×ˢ univ)) (hJ : J ⊆ A) (α : M)
    {O : Set Eucl} (hOs : O ⊆ Chart.chartTargetEuclid (I := I0) α) :
    ContinuousOn (fun p : ℝ × Eucl => h (p.1, scalarHeatChartInverse (I := I0) α p.2))
      (J ×ˢ O) := by
  have hi := (continuousOn_id : ContinuousOn (id : ℝ → ℝ) J).prodMap
    ((Laplacian.MetricExtension.contMDiffOn_chart_symm (I := I0) α).continuousOn.mono hOs)
  exact hh.comp hi (fun p hp => ⟨hJ hp.1, mem_univ _⟩)

private lemma heat_local_balance {g₀ : SmoothRiemannianMetric I0 M}
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I0 M}
    (hg : MetricFamilySmoothOn D g) {A : Set ℝ} (hAD : A ⊆ D.regular)
    (hpde : ∀ t ∈ A, ∀ (x : M) (v w : TangentSpace I0 x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    {u h v : ℝ × M → ℝ} (hv : RepresentsScalarHeatData g₀ A u v)
    (hh : ContinuousOn h (A ×ˢ univ)) (α : M) {c d : ℝ}
    (hcd : c < d) (hJA : Icc c d ⊆ A) {O : Set Eucl}
    (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I0) α)
    (U Hsrc : Lp ℝ 2 ((volume.restrict (Icc c d)).prod (volume.restrict O)))
    (DU : Fin (Module.finrank ℝ (ScalarHeatModel n)) →
      Lp ℝ 2 ((volume.restrict (Icc c d)).prod (volume.restrict O)))
    (hU : U =ᵐ[(volume.restrict (Icc c d)).prod (volume.restrict O)]
      fun p => u (p.1, scalarHeatChartInverse (I := I0) α p.2))
    (hH : Hsrc =ᵐ[(volume.restrict (Icc c d)).prod (volume.restrict O)]
      fun p => h (p.1, scalarHeatChartInverse (I := I0) α p.2))
    (hDU : ∀ i, ∀ᵐ r ∂volume.restrict (Icc c d),
      _root_.DeGiorgi.HasWeakPartialDeriv i (fun y => DU i (r, y)) (fun y => U (r, y)) O)
    (hw : ∀ φ : ℝ × Eucl → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo c d ×ˢ O →
      let ρ := fun p : ℝ × Eucl => densityOnEuclid (g p.1) α p.2
      let B := fun i j (p : ℝ × Eucl) => weightedInvGramOnEuclid (g p.1) α i j p.2
      let S := fun p : ℝ × Eucl => metricScalarAt (g p.1) (scalarHeatChartInverse (I := I0) α p.2)
      let μ := (volume.restrict (Icc c d)).prod (volume.restrict O)
      Integrable (fun p => ρ p * U p * fderiv ℝ φ p (1, 0)) μ ∧
      Integrable (fun p => ∑ i, ∑ j, B i j p * DU i p *
        fderiv ℝ φ p (0, EuclideanSpace.single j 1)) μ ∧
      Integrable (fun p => ρ p * (Hsrc p - S p * U p) * φ p) μ ∧
      (∫ p, ρ p * U p * fderiv ℝ φ p (1, 0) ∂μ) =
        (∫ p, ∑ i, ∑ j, B i j p * DU i p *
          fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂μ) -
        ∫ p, ρ p * (Hsrc p - S p * U p) * φ p ∂μ) :
    let w := fun p : ℝ × Eucl => v (p.1, scalarHeatChartInverse (I := I0) α p.2)
    let ρ := fun p : ℝ × Eucl => densityOnEuclid (g p.1) α p.2
    let B := fun i j (p : ℝ × Eucl) => weightedInvGramOnEuclid (g p.1) α i j p.2
    ∀ p ∈ Ioo c d ×ˢ O,
      fderiv ℝ (fun q => ρ q * w q) p (1, 0) =
        (∑ i, ∑ j, fderiv ℝ (fun q => B i j q *
          fderiv ℝ w q (0, EuclideanSpace.single i 1)) p (0, EuclideanSpace.single j 1)) +
        ρ p * (h (p.1, scalarHeatChartInverse (I := I0) α p.2) -
          metricScalarAt (g p.1) (scalarHeatChartInverse (I := I0) α p.2) * w p) := by
  classical
  intro w ρ B
  let μ := (volume.restrict (Icc c d)).prod (volume.restrict O)
  have hm : (volume.restrict (Ioo c d)).prod (volume.restrict O) = μ := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc]
  have : Fact ((volume : Measure Eucl) O < (⊤ : ℝ≥0∞)) :=
    ⟨(measure_mono subset_closure).trans_lt hOc.measure_lt_top⟩
  have hJD : Icc c d ⊆ D.regular := hJA.trans hAD
  have hJD' : Ioo c d ⊆ D.regular := Ioo_subset_Icc_self.trans hJD
  have hOst : O ⊆ Chart.chartTargetEuclid (I := I0) α := subset_closure.trans hOs
  obtain ⟨hwsm, huva⟩ := canonical_pullback_represents hv α hcd hJA hO hOst
  have hUv : U =ᵐ[μ] w := hU.trans huva
  have hρ := heat_density_smooth hg hJD' α hOst
  have hB := heat_weighted_smooth hg hJD' α hOst
  have hS := heat_scalar_continuous hg hJD' (fun t ht => hpde t (hJA (Ioo_subset_Icc_self ht))) α
      hOst
  have hhc := heat_pullback_continuous hh (Ioo_subset_Icc_self.trans hJA) α hOst
  apply weighted_divergence_eq_of_contDiffOn_ae_eq isOpen_Ioo hO (p := 2) (by norm_num)
    (U := U) (K := fun i => DU i)
  · intro i
    rw [hm]
    exact Lp.memLp (DU i)
  · intro i
    exact ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self (hDU i)
  · exact hwsm.of_le (by simp)
  · rwa [hm]
  · exact hρ.of_le (by simp)
  · exact fun i j => (hB i j).of_le (by simp)
  · exact hρ.continuousOn.mul (hhc.sub (hS.mul hwsm.continuousOn))
  · intro φ hφ hφc hφs
    rw [hm]
    obtain ⟨_, _, _, hweak⟩ := hw φ hφ hφc hφs
    have htop (f : ℝ × Eucl → ℝ) (hf : ContinuousOn f (Icc c d ×ˢ closure O)) :
        MemLp f ∞ μ := by
      rw [show μ = (volume.prod (volume : Measure Eucl)).restrict (Icc c d ×ˢ O) from
        Measure.prod_restrict _ _]
      exact hf.memLp_top_of_subset_isCompact (isCompact_Icc.prod hOc)
        (measurableSet_Icc.prod hO.measurableSet) (prod_mono Subset.rfl subset_closure)
    have hi (i j) : Integrable (fun p => B i j p * DU i p *
        fderiv ℝ φ p (0, EuclideanSpace.single j 1)) μ := by
      exact (((htop _ (heat_weighted_smooth hg hJD α hOs i j).continuousOn).fun_mul
        (r := 2) (Lp.memLp (DU i))).fun_mul (r := 2)
          (htop _ ((hφ.continuous_fderiv (by simp)).clm_apply
      continuous_const).continuousOn)).integrable
            (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    rw [hweak]
    congr 1
    · rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_finsetSum _ (fun j _ => hi i j)]
    · apply integral_congr_ae
      filter_upwards [hUv, hH] with p hUp hHp
      dsimp only [ρ, w]
      rw [hUp, hHp]

private lemma heat_spatial_fderiv {f : ℝ × Eucl → ℝ} {t : ℝ} {y : Eucl}
    (hf : DifferentiableAt ℝ f (t, y)) (v : Eucl) :
    fderiv ℝ (fun z => f (t, z)) y v = fderiv ℝ f (t, y) (0, v) := by
  have h := hf.hasFDerivAt.comp y ((hasFDerivAt_const (c := t) y).prodMk (hasFDerivAt_id y))
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    zero_apply, ContinuousLinearMap.id_apply] using
      congrArg (fun L => L v) h.fderiv

private lemma heat_time_deriv {f : ℝ × Eucl → ℝ} {t : ℝ} {y : Eucl}
    (hf : DifferentiableAt ℝ f (t, y)) :
    HasDerivAt (fun r => f (r, y)) (fderiv ℝ f (t, y) (1, 0)) t := by
  exact hf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))

private lemma heat_flux_slice {J : Set ℝ} {O : Set Eucl}
    (hJ : IsOpen J) (hO : IsOpen O) {w B : ℝ × Eucl → ℝ}
    (hw : ContDiffOn ℝ 2 w (J ×ˢ O)) (hB : ContDiffOn ℝ 1 B (J ×ˢ O))
    {t : ℝ} {y : Eucl} (ht : t ∈ J) (hy : y ∈ O)
    (i j : Fin (Module.finrank ℝ (ScalarHeatModel n))) :
    fderiv ℝ (fun q => B q * fderiv ℝ w q (0, EuclideanSpace.single i 1)) (t, y)
      (0, EuclideanSpace.single j 1) =
      fderiv ℝ (fun z => B (t, z) * fderiv ℝ (fun z => w (t, z)) z
        (EuclideanSpace.single i 1)) y (EuclideanSpace.single j 1) := by
  have hG : ContDiffOn ℝ 1 (fun q => B q * fderiv ℝ w q (0, EuclideanSpace.single i 1)) (J ×ˢ O) :=
    hB.mul ((hw.fderiv_of_isOpen (hJ.prod hO) (by norm_num)).clm_apply contDiffOn_const)
  rw [← heat_spatial_fderiv ((hG.contDiffAt ((hJ.prod hO).mem_nhds ⟨ht, hy⟩)).differentiableAt
    (by norm_num))]
  have he : (fun z => B (t, z) * fderiv ℝ w (t, z) (0, EuclideanSpace.single i 1)) =ᶠ[𝓝 y]
      (fun z => B (t, z) * fderiv ℝ (fun z => w (t, z)) z (EuclideanSpace.single i 1)) := by
    filter_upwards [hO.mem_nhds hy] with z hz
    rw [heat_spatial_fderiv ((hw.contDiffAt ((hJ.prod hO).mem_nhds ⟨ht, hz⟩)).differentiableAt
      (by norm_num))]
  exact congrArg (fun L => L (EuclideanSpace.single j 1)) (he.fderiv_eq (𝕜 := ℝ))

/-- The original smooth representative solves the forced physical heat equation.
Its measure, uniqueness and every finite chart jet are the original ones. -/
theorem exists_smooth_physical_heat
    (g₀ : SmoothRiemannianMetric I0 M) (D : RealTimeInterval)
    (g : ℝ → SmoothRiemannianMetric I0 M) (hg : MetricFamilySmoothOn D g)
    (A : Set ℝ) (hA : IsOpen A) (hAD : A ⊆ D.regular)
    (hpde : ∀ t ∈ A, ∀ (x : M) (v w : TangentSpace I0 x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (u h : ℝ × M → ℝ) (hu : HasLocalChartWeakJets (n := n) A u)
    (hh : ContinuousOn h (A ×ˢ univ)) (hdata : HasLocalPhysicalHeatData g A u h) :
    ∃ U : ℝ × M → ℝ, RepresentsScalarHeatData g₀ A u U ∧ SolvesPhysicalHeat g A h U := by
  obtain ⟨v, hv⟩ := exists_contMDiffOn_of_localChartWeakJets g₀ A hA u hu
  have hrep : RepresentsScalarHeatData g₀ A u v := hv
  refine ⟨v, hrep, ?_⟩
  intro t ht x
  obtain ⟨α, c, d, O, hct, htd, hJA, hO, hOc, hOs, hx, hxz, U, Hsrc, DU, hU, hH, hDU, hw⟩ :=
      hdata t ht x
  let y := toEuclidean (extChartAt I0 α x)
  let w := fun p : ℝ × Eucl => v (p.1, scalarHeatChartInverse (I := I0) α p.2)
  let ρ := fun p : ℝ × Eucl => densityOnEuclid (g p.1) α p.2
  have hcd : c < d := hct.trans htd
  have hOst : O ⊆ Chart.chartTargetEuclid (I := I0) α := subset_closure.trans hOs
  have hxinv : scalarHeatChartInverse (I := I0) α y = x := by
    simp only [scalarHeatChartInverse, y, ContinuousLinearEquiv.symm_apply_apply,
      (extChartAt I0 α).left_inv hx]
  have hwp := (canonical_pullback_represents hrep α hcd hJA hO hOst).1
  have hwd : DifferentiableAt ℝ w (t, y) :=
    (hwp.contDiffAt ((isOpen_Ioo.prod hO).mem_nhds ⟨⟨hct, htd⟩, hxz⟩)).differentiableAt (by simp)
  have hdv := heat_time_deriv hwd
  have hdr := heat_density_derivative hg (hAD ht) (hpde t ht) α (hOst hxz)
  have hρsm := heat_density_smooth hg (Ioo_subset_Icc_self.trans (hJA.trans hAD)) α hOst
  have hρd : DifferentiableAt ℝ ρ (t, y) :=
    (hρsm.contDiffAt ((isOpen_Ioo.prod hO).mem_nhds ⟨⟨hct, htd⟩, hxz⟩)).differentiableAt (by simp)
  have hprod := heat_time_deriv (hρd.mul hwd)
  have hprod' := hdr.mul hdv
  have hpder : fderiv ℝ (fun q => ρ q * w q) (t, y) (1, 0) =
      -metricScalarAt (g t) x * ρ (t, y) * w (t, y) +
        ρ (t, y) * fderiv ℝ w (t, y) (1, 0) := by
    have he := hprod.unique hprod'
    change fderiv ℝ (fun q => ρ q * w q) (t, y) (1, 0) =
      (-metricScalarAt (g t) (scalarHeatChartInverse (I := I0) α y) * ρ (t, y)) * w (t, y) +
        ρ (t, y) * fderiv ℝ w (t, y) (1, 0) at he
    rw [hxinv] at he
    exact he
  have hbal := heat_local_balance hg hAD hpde hrep hh α hcd hJA hO hOc hOs
    U Hsrc DU hU hH hDU hw (t, y) ⟨⟨hct, htd⟩, hxz⟩
  change fderiv ℝ (fun q => ρ q * w q) (t, y) (1, 0) = _ at hbal
  rw [hpder] at hbal
  have hvsp : ContMDiffOn I0 𝓘(ℝ) ∞ (fun z => v (t, z)) univ :=
    hv.1.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun z _ => ⟨ht, mem_univ z⟩)
  have hlap := laplacian_eq_canonicalEuclid_divergence (g t) α isOpen_univ hvsp
    (hOst hxz) (mem_univ (scalarHeatChartInverse (I := I0) α y))
  rw [hxinv] at hlap
  have hsum : (∑ i, ∑ j, fderiv ℝ (fun q : ℝ × Eucl =>
      weightedInvGramOnEuclid (g q.1) α i j q.2 *
        fderiv ℝ w q (0, EuclideanSpace.single i 1)) (t, y) (0, EuclideanSpace.single j 1)) =
      ∑ i, ∑ j, fderiv ℝ (fun z => weightedInvGramOnEuclid (g t) α i j z *
        fderiv ℝ (fun z => w (t, z)) z (EuclideanSpace.single i 1)) y (EuclideanSpace.single j 1)
      := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact heat_flux_slice isOpen_Ioo hO (hwp.of_le (by simp))
      ((heat_weighted_smooth hg (Ioo_subset_Icc_self.trans (hJA.trans hAD)) α hOst i j).of_le
        (by simp)) ⟨hct, htd⟩ hxz i j
  have hρpos : 0 < ρ (t, y) := densityOnEuclid_pos (g t) α (hOst hxz)
  have hle : (∑ i, ∑ j, fderiv ℝ (fun q : ℝ × Eucl =>
      weightedInvGramOnEuclid (g q.1) α i j q.2 *
        fderiv ℝ w q (0, EuclideanSpace.single i 1)) (t, y) (0, EuclideanSpace.single j 1)) =
      ρ (t, y) * laplacian (LeviCivita (g t)) (g t) (fun z => v (t, z)) x := by
    rw [hsum, hlap]
    dsimp only [ρ, w]
    rw [← mul_assoc, mul_inv_cancel₀ hρpos.ne', one_mul]
  change _ = (∑ i, ∑ j, fderiv ℝ (fun q : ℝ × Eucl =>
      weightedInvGramOnEuclid (g q.1) α i j q.2 *
        fderiv ℝ w q (0, EuclideanSpace.single i 1)) (t, y) (0, EuclideanSpace.single j 1)) +
      ρ (t, y) * (h (t, scalarHeatChartInverse (I := I0) α y) -
        metricScalarAt (g t) (scalarHeatChartInverse (I := I0) α y) * w (t, y)) at hbal
  rw [hle, hxinv] at hbal
  have hdveq : fderiv ℝ w (t, y) (1, 0) =
      laplacian (LeviCivita (g t)) (g t) (fun z => v (t, z)) x + h (t, x) := by
    apply (mul_left_cancel₀ hρpos.ne')
    nlinarith [hbal]
  have hdv' := hdv.congr_deriv hdveq
  simpa only [w, hxinv] using hdv'

end Physical
end DifferentialGeometry.Analysis.Parabolic.TensorSpectral

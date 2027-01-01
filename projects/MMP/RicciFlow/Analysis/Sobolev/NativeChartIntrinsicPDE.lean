/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.CoframeIntrinsicPDE
import RicciFlow.Analysis.Sobolev.ChartIntrinsicOperator
import RicciFlow.Geometry.Manifold.NativeSmoothTangentTime
import RicciFlow.Analysis.Sobolev.NativeNormalizedCoupling
import RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalCoordinateFirstJet
import RicciFlow.Analysis.Sobolev.ScalarChartPartial

/-! # The actual normalized coframe chart PDE implies intrinsic vector evolution -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.TensorMetric DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology InnerProductSpace BigOperators
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace
local notation "Eucl" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- The actual normalized chart system yields the intrinsic PDE for that same native field. -/
def nativeChartIntrinsicPDEContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (q : SmoothRiemannianMetric I M) (c : ℝ) : Prop :=
  let g := fun r => S.family.metric (c - r)
  ∀ (J : Set ℝ), IsOpen J → (∀ r ∈ J, c - r ∈ D.regular) →
    ∀ (α : M) (Ω : Set Eucl), IsOpen Ω → Ω ⊆ Chart.chartTargetEuclid (I := I) α →
    let κ := fun y : Eucl => (extChartAt I α).symm ((toEuclidean (E := E)).symm y)
    ∀ (V : Fin (Module.finrank ℝ E) →
      compactlySupportedSmoothTangentSections (I := I) (M := M))
      (ξ : Fin (Module.finrank ℝ E) → C^∞⟮I, M; ℝ⟯) (W : Set M), IsOpen W →
      (∀ y ∈ Ω, κ y ∈ W) →
      (∀ x ∈ W, ∀ v : TangentSpace I x, v = ∑ l, mvfderiv I (ξ l) x v • (V l).val x) →
      (∀ y ∈ Ω, ∀ l, (V l).val (κ y) = chartBasisVecFiber (I := I) α l (κ y)) →
    ∀ (Γ A : Fin (Module.finrank ℝ E) → ℝ →
      compactlySupportedSmoothTangentSections (I := I) (M := M)),
      (∀ i r x, (Γ i r).val x =
        Pro.MovingMass.vecCoefficient (g r) q x (gradFun q (ξ i) x)) →
      (∀ i r x, (A i r).val x = -vectorReconstructionAt x
        (rawTensorConnLap (g r) 1 0
          (fun y => (compactTangentTensorEquiv (g r) (Γ i r)).toSection y) x) +
        ricciSharp (g r) x ((Γ i r).val x) + metricScalarAt (g r) x • (Γ i r).val x) →
    ∀ hF : ∀ i r, compactFrameForcingContract (g r) (Γ i r) (A i r) V ξ W,
    let aa := fun i r => (hF i r).choose
    let bb := fun i r => (hF i r).choose_spec.choose
    let A₀ := fun i j (p : ℝ × Eucl) => (aa i p.1 j).val (κ p.2)
    let B₀ := fun i j l (p : ℝ × Eucl) => (bb i p.1 j l).val (κ p.2)
    let θ := fun p : ℝ × Eucl => riemannianVolumeDensity q (g p.1) (κ p.2)
    let ρ := fun p : ℝ × Eucl => densityOnEuclid (g p.1) α p.2
    let χ := fun p => (ρ p)⁻¹ * coefficientJet ρ [none] p
    let Am := fun l j (p : ℝ × Eucl) => weightedInvGramOnEuclid (g p.1) α l j p.2
    let a₀ := nativeCouplingZeroCoeff A₀ B₀ θ χ
    let b₀ := nativeCouplingFirstCoeff B₀ θ
    ∀ Y : ℝ → ∀ x : M, TangentSpace I x,
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
        (fun p : ℝ × M => (⟨p.2, Y p.1 p.2⟩ : TangentBundle I M)) (J ×ˢ univ) →
    let U := fun i (p : ℝ × Eucl) => (θ p)⁻¹ *
      q.inner (κ p.2) (gradFun q (ξ i) (κ p.2)) (Y p.1 (κ p.2))
    (∀ i, ContDiffOn ℝ ∞ (U i) (J ×ˢ Ω)) →
    (∀ i p, p ∈ J ×ˢ Ω → coefficientJet (U i) [none] p =
      (∑ l, ∑ j, ((ρ p)⁻¹ * Am l j p) * coefficientJet (U i) [some j, some l] p) +
      (∑ l, ((ρ p)⁻¹ * ∑ j, fderiv ℝ (fun y => Am l j (p.1, y)) p.2
        (EuclideanSpace.single j 1)) * coefficientJet (U i) [some l] p) +
      ((∑ j, a₀ i j p * U j p) +
        ∑ j, ∑ l, b₀ i j l p * coefficientJet (U j) [some l] p)) →
    ∀ p ∈ J ×ˢ Ω, deriv (fun r => Y r (κ p.2)) p.1 =
      rawBundleConnLap (g p.1) (LeviCivita (g p.1)) (Y p.1) (κ p.2) -
      ricciSharp (g p.1) (κ p.2) (Y p.1 (κ p.2)) -
      metricScalarAt (g p.1) (κ p.2) • Y p.1 (κ p.2)

open private coupling_algebra from RicciFlow.Analysis.Sobolev.NativeNormalizedCoupling
open private raw_partial_eq from RicciFlow.Analysis.Sobolev.ScalarChartPartial
open private reversedInterval reversed_metric_smooth reversed_chart_density_derivative from
  RicciFlow.Geometry.Flow.RicciFlow.NativeReversedScalarChartNormalization
open private native_chart_coefficients from
  RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryJetBootstrap
open private density_chart_smooth from
  RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalCoordinateFirstJet

private lemma classical_coupling {n k : ℕ}
    (a : Fin k → Fin k → ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (b : Fin k → Fin k → Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (w χ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (U : Fin k → ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin n))
    (hw : DifferentiableAt ℝ w p) (hU : ∀ j, DifferentiableAt ℝ (U j) p) (i : Fin k) :
    (∑ j, nativeCouplingZeroCoeff a b w χ i j p * U j p) +
      (∑ j, ∑ l, nativeCouplingFirstCoeff b w i j l p * coefficientJet (U j) [some l] p) =
    ((∑ j, a i j p * (w p * U j p)) +
      ∑ j, ∑ l, b i j l p * coefficientJet (fun z => w z * U j z) [some l] p) -
      χ p * U i p := by
  have hprod (j l) : coefficientJet (fun z => w z * U j z) [some l] p =
      w p * coefficientJet (U j) [some l] p + coefficientJet w [some l] p * U j p := by
    change fderiv ℝ (fun z => w z * U j z) p (jetDirection (some l)) = _
    rw [fderiv_fun_mul hw (hU j)]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    change _ = w p * fderiv ℝ (U j) p (jetDirection (some l)) +
      fderiv ℝ w p (jetDirection (some l)) * U j p
    ring
  simp_rw [hprod]
  exact (coupling_algebra (fun j => a i j p) (fun j l => b i j l p)
    (w p) (χ p) (fun l => coefficientJet w [some l] p)
    (fun j => U j p) (fun j l => coefficientJet (U j) [some l] p) i).symm

omit [T2Space M] [SigmaCompactSpace M] in
private lemma chart_scalar_direction (q : SmoothRiemannianMetric I M) (α : M)
    (f : C^∞⟮I, M; ℝ⟯) (y : Eucl) (hy : y ∈ Chart.chartTargetEuclid (I := I) α)
    (l : Fin (Module.finrank ℝ E)) :
    fderiv ℝ (fun z : Eucl => f ((extChartAt I α).symm
      ((toEuclidean (E := E)).symm z))) y (EuclideanSpace.single l 1) =
    mvfderiv I f ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
      (chartBasisVecFiber (I := I) α l
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) := by
  have he : Chart.chartPushedRaw I α f =ᶠ[𝓝 y] fun z : Eucl =>
      f ((extChartAt I α).symm ((toEuclidean (E := E)).symm z)) := by
    filter_upwards [(Chart.chartTargetEuclid_isOpen (I := I) α).mem_nhds hy] with z hz
    exact Chart.chartPushedRaw_apply_of_mem α f hz
  rw [← he.fderiv_eq, raw_partial_eq q α f.contMDiff l hy, inner_gradFun]
  rfl

private lemma forcing_sum_comm {n k : ℕ} (a v : Fin k → ℝ)
    (b d : Fin k → Fin n → ℝ) :
    (∑ j, a j * v j) + (∑ j, ∑ l, b j l * d j l) =
      (∑ j, v j * a j) + ∑ j, ∑ l, d j l * b j l := by
  simp only [mul_comm]

/-- Assemble the actual normalized coframe equation into the same field's intrinsic PDE. -/
theorem native_chart_intrinsic_pde {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (q : SmoothRiemannianMetric I M) (c : ℝ) : nativeChartIntrinsicPDEContract S q c := by
  unfold nativeChartIntrinsicPDEContract
  intro g J hJ hJD α Ω hΩ hΩt κ V ξ W hW hκ hspan hV Γ A hΓ hA hF
    aa bb A₀ B₀ θ ρ χ Am a₀ b₀ Y hY U hU hpde p hp
  classical
  obtain ⟨Ys, hYs, _hzero, _hYtime, hYstime, hderiv⟩ :=
    Geometry.smooth_tangent_time_sections J hJ Y hY
  have hsec (r) (hr : r ∈ J) : (fun x => Ys r x) = Y r := funext (hYs r hr)
  have hpair (i r y) : U i (r, y) =
      (g r).inner (κ y) ((Γ i r).val (κ y)) (Y r (κ y)) := by
    rw [hΓ, Pro.MovingMass.vecCoefficient_pair]
    have hd : Pro.MovingMass.density (g r) q (κ y) = (θ (r, y))⁻¹ :=
      eq_inv_of_mul_eq_one_right (Pro.MovingMass.density_reciprocal q (g r) (κ y))
    rw [hd]
  let f : Fin (Module.finrank ℝ E) → C^∞⟮I, M; ℝ⟯ := fun i =>
    ⟨fun x => (g p.1).inner x ((Γ i p.1).val x) (Ys p.1 x),
      contMDiff_g_inner_of_smooth_sections (g p.1) (Γ i p.1).val (Ys p.1)⟩
  have hslice (i) : (fun y => U i (p.1, y)) = fun y => f i (κ y) := by
    funext y
    rw [hpair]
    exact congrArg ((g p.1).inner (κ y) ((Γ i p.1).val (κ y))) (hYs p.1 hp.1 (κ y)).symm
  have hj (i) := product_jet_slices _ _ (hJ.prod hΩ) (U i) (hU i) p hp
  have htime (i) : coefficientJet (U i) [none] p =
      deriv (fun r => (g r).inner (κ p.2) ((Γ i r).val (κ p.2)) (Ys r (κ p.2))) p.1 := by
    rw [(hj i).1]
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [hJ.mem_nhds hp.1] with r hr
    rw [hpair, hYs r hr]
  have hlap (i) : laplacian (LeviCivita (g p.1)) (g p.1) (f i) (κ p.2) =
      (∑ l, ∑ j, ((ρ p)⁻¹ * Am l j p) * coefficientJet (U i) [some j, some l] p) +
      ∑ l, ((ρ p)⁻¹ * ∑ j, fderiv ℝ (fun y => Am l j (p.1, y)) p.2
        (EuclideanSpace.single j 1)) * coefficientJet (U i) [some l] p := by
    simp_rw [(hj i).2.1, (hj i).2.2, hslice]
    exact scalar_chart_intrinsic_laplacian (g p.1) α (f i) p.2 (hΩt hp.2)
  have hg := reversed_metric_smooth S hS c
  have hρ : ContDiffOn ℝ ∞ ρ (J ×ˢ Ω) :=
    (native_chart_coefficients hg α).2.1.mono (prod_mono hJD hΩt)
  have hθ : ContDiffOn ℝ ∞ θ (J ×ˢ Ω) :=
    (density_chart_smooth q hg α hΩt).mono (prod_mono hJD Subset.rfl)
  have hχ : χ p = metricScalarAt (g p.1) (κ p.2) := by
    have ht := (product_jet_slices _ _ (hJ.prod hΩ) ρ hρ p hp).1
    have hd := reversed_chart_density_derivative S hS c p.1 (hJD p.1 hp.1) α (hΩt hp.2)
    change (ρ p)⁻¹ * coefficientJet ρ [none] p = _
    rw [ht, hd.deriv]
    change (ρ p)⁻¹ * (metricScalarAt (g p.1) (κ p.2) * ρ p) = _
    rw [mul_left_comm, inv_mul_cancel₀ (densityOnEuclid_pos (g p.1) α (hΩt hp.2)).ne',
      mul_one]
  let φ : Fin (Module.finrank ℝ E) → C^∞⟮I, M; ℝ⟯ := fun j =>
    ⟨fun x => mvfderiv I (ξ j) x (Ys p.1 x), fun x =>
      mvfderiv_apply_contMDiffAt_of_section ((ξ j).contMDiff x) ((Ys p.1).contMDiff x)⟩
  have hzero (j y) : θ (p.1, y) * U j (p.1, y) = φ j (κ y) := by
    change θ (p.1, y) * ((θ (p.1, y))⁻¹ *
      q.inner (κ y) (gradFun q (ξ j) (κ y)) (Y p.1 (κ y))) = _
    rw [mul_inv_cancel_left₀ (riemannianVolumeDensity_pos q (g p.1) (κ y)).ne',
      ← hYs p.1 hp.1 (κ y), inner_gradFun]
    rfl
  have hfirst (j l) : coefficientJet (fun z => θ z * U j z) [some l] p =
      mvfderiv I (φ j) (κ p.2) ((V l).val (κ p.2)) := by
    have ht := (product_jet_slices _ _ (hJ.prod hΩ) _ (hθ.mul (hU j)) p hp).2.1 l
    rw [ht]
    simp_rw [hzero]
    rw [hV p.2 hp.2 l]
    exact chart_scalar_direction q α (φ j) p.2 (hΩt hp.2) l
  have hsource (i) : ((∑ j, a₀ i j p * U j p) +
      ∑ j, ∑ l, b₀ i j l p * coefficientJet (U j) [some l] p) =
      ((∑ j, φ j (κ p.2) * (aa i p.1 j).val (κ p.2)) +
        ∑ j, ∑ l, mvfderiv I (φ j) (κ p.2) ((V l).val (κ p.2)) *
          (bb i p.1 j l).val (κ p.2)) -
        metricScalarAt (g p.1) (κ p.2) * U i p := by
    have hh := classical_coupling A₀ B₀ θ χ U p
      ((hθ.contDiffAt ((hJ.prod hΩ).mem_nhds hp)).differentiableAt (by simp))
      (fun j => ((hU j).contDiffAt ((hJ.prod hΩ).mem_nhds hp)).differentiableAt (by simp)) i
    rw [hh]
    simp_rw [hzero, hfirst, hχ]
    exact congrArg (fun z : ℝ => z - metricScalarAt (g p.1) (κ p.2) * U i p)
      (forcing_sum_comm (fun j => (aa i p.1 j).val (κ p.2))
        (fun j => φ j (κ p.2)) (fun j l => (bb i p.1 j l).val (κ p.2))
        (fun j l => mvfderiv I (φ j) (κ p.2) ((V l).val (κ p.2))))
  have hYd : DifferentiableAt ℝ (fun r => Ys r (κ p.2)) p.1 :=
    ((hYstime (κ p.2)).contDiffAt (hJ.mem_nhds hp.1)).differentiableAt (by simp)
  have hcrit := coframe_intrinsic_pde S hS q c p.1 (hJD p.1 hp.1)
    _ V ξ W hW hspan Γ hΓ (fun i => A i p.1) (fun i => hA i p.1)
    (fun i => hF i p.1) Ys (κ p.2) (hκ p.2 hp.2) hYd
  have hscalar : ∀ i, deriv (fun r => (g r).inner (κ p.2)
      ((Γ i r).val (κ p.2)) (Ys r (κ p.2))) p.1 =
      laplacian (LeviCivita (g p.1)) (g p.1) (f i) (κ p.2) +
      ((∑ j, φ j (κ p.2) * (aa i p.1 j).val (κ p.2)) +
        ∑ j, ∑ l, mvfderiv I (φ j) (κ p.2) ((V l).val (κ p.2)) *
          (bb i p.1 j l).val (κ p.2)) -
      metricScalarAt (g p.1) (κ p.2) * (g p.1).inner (κ p.2)
        ((Γ i p.1).val (κ p.2)) (Ys p.1 (κ p.2)) := by
    intro i
    have hh := hpde i p hp
    rw [htime i, ← hlap i, hsource i] at hh
    rw [hpair, ← hYs p.1 hp.1 (κ p.2)] at hh
    exact hh.trans (add_sub_assoc _ _ _).symm
  have hresult := hcrit.mp hscalar
  rw [hderiv p.1 hp.1 (κ p.2)] at hresult
  simpa only [hsec p.1 hp.1, hYs p.1 hp.1] using hresult

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end

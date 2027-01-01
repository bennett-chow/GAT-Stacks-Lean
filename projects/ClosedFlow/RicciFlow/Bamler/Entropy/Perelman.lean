/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.DensityFunctionals
import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Variation.Monotonicity

/-! # Target-variable Perelman entropy identities

Source: Bamler arXiv:2008.07093v3 Prop_NN_basic_properties; integrated
EntropyRevision iteration136 prop:perelman. General positive conjugate probability
densities are allowed. No zero-scale endpoint limit or entropy sign is asserted.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.PDE.RicciFlow
namespace DifferentialGeometry.PDE.RicciFlow.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
/-- The backward Nash derivative, for any positive mass-one conjugate density.
The real reference time T need not belong to the flow interval. -/
theorem densityNashEntropy_hasDerivAt
    {D Dr : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (T : ℝ) (u : ℝ → M → ℝ)
    (hu : IsHeatPotOn Dr (reverseFamily (flowG S) T)
      (fun r x => -S.scalar (T - r) x) u)
    (hpos : ∀ r ∈ Dr.regular ∩ Ioi (0 : ℝ), ∀ x, 0 < u r x)
    {s : ℝ} (hs : s ∈ Dr.regular) (hspos : 0 < s) (hTs : T - s ∈ D.regular)
    (hmass : (∫ x, u s x ∂riemannianVolumeMeasure (I := I) (M := M)
      ((reverseFamily (flowG S) T).metric s)) = 1) :
    HasDerivAt (fun r => densityNashEntropy ((reverseFamily (flowG S) T).metric r) r (u r))
      (densityPerelmanEnergy ((reverseFamily (flowG S) T).metric s) s (u s) -
        (Module.finrank ℝ E : ℝ) / (2 * s)) s := by
  let G := reverseFamily (flowG S) T
  let n := Module.finrank ℝ E
  let f := fun r => perelmanPotential n r (u r)
  let U : Set ℝ := (Dr.regular ∩ Ioi (0 : ℝ)) ∩ {r | T - r ∈ D.regular}
  have hU : IsOpen U := (Dr.regular_isOpen.inter isOpen_Ioi).inter
    (D.regular_isOpen.preimage (continuous_const.sub continuous_id))
  have hsU : s ∈ U := ⟨⟨hs, hspos⟩, hTs⟩
  have hf := potential_joint Dr G (fun r x => -S.scalar (T - r) x) u n hu hpos
  have h := reverse_conjugate_integral_hasDerivAt S hS T u hu hU
    (fun _ hr => hr.1.1) (fun _ hr => hr.2) hsU f
    (hf.mono (prod_mono (fun _ hr => hr.1) Subset.rfl))
  have hus := hu.sliceSmooth s (Dr.regular_subset hs)
  have hfs := perelmanPotential_contMDiff n hspos hus (hpos s ⟨hs, hspos⟩)
  let q := normGradSqFun (G.metric s) (f s)
  let R := metricScalarAt (G.metric s)
  let L := laplacianAt G s (f s)
  let μ := riemannianVolumeMeasure (I := I) (M := M) (G.metric s)
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (G.metric s)
  have hq := normGradSqFun_contMDiff (G.metric s) hfs
  have hR := metricScalar_smooth (G.metric s)
  have hL := contMDiff_laplacian_leviCivita (G.metric s) hfs
  have hiq : Integrable (fun x => u s x * q x) μ :=
    (hus.mul hq).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hiR : Integrable (fun x => u s x * R x) μ :=
    (hus.mul hR).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hiL : Integrable (fun x => u s x * L x) μ :=
    (hus.mul hL).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hiu : Integrable (u s) μ :=
    hus.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hIBP : (∫ x, u s x * L x ∂μ) = ∫ x, u s x * q x ∂μ :=
    integral_density_laplacian_potential (G.metric s) n hspos hus (hpos s ⟨hs, hspos⟩) hfs
  have ht (x : M) : deriv (fun r => f r x) s = L x - q x + R x - (n: ℝ) / (2 * s) := by
    have hp := potential_pde Dr G (fun r x => -S.scalar (T - r) x) u n hu hs hspos
      (hpos s ⟨hs, hspos⟩) x
    simpa only [f, L, q, R, normGradSqFun, gradient_eq_gradFun, sub_neg_eq_add, SolutionOn.scalar,
      SolutionFamily.scalar, SolutionOn.family, metricScalarAt, G, reverseFamily, flowG] using
      hp.deriv
  have hd : (∫ x, u s x * (deriv (fun r => f r x) s + L x) ∂μ) =
      densityPerelmanEnergy (G.metric s) s (u s) - (n: ℝ) / (2 * s) := by
    calc
      _ = ∫ x, (2 * (u s x * L x) - u s x * q x + u s x * R x) - (n: ℝ) / (2 * s) * u s x ∂μ := by
        apply integral_congr_ae
        filter_upwards with x
        rw [ht]
        ring
      _ = 2 * (∫ x, u s x * L x ∂μ) - (∫ x, u s x * q x ∂μ)+
          (∫ x, u s x * R x ∂μ) - (n: ℝ) / (2 * s) := by
        rw [integral_sub (f := fun x => 2 * (u s x * L x) - u s x * q x + u s x * R x)
          (((hiL.const_mul 2).sub hiq).add hiR) (hiu.const_mul _),
          integral_add (f := fun x => 2 * (u s x * L x) - u s x * q x) ((hiL.const_mul 2).sub hiq)
            hiR,
          integral_sub (f := fun x => 2 * (u s x * L x)) (hiL.const_mul 2) hiq, integral_const_mul,
            integral_const_mul, hmass, mul_one]
      _ = _ := by
        rw [hIBP]
        unfold densityPerelmanEnergy
        change _ = (∫ x, u s x * (q x + R x) ∂μ) - (n: ℝ) / (2 * s)
        simp_rw [mul_add]
        rw [integral_add hiq hiR]
        ring
  exact (h.sub_const ((n: ℝ) / 2)).congr_deriv (by simpa only [sub_zero] using hd)
/-- Exact backward W dissipation for a genuine positive conjugate solution;
no mass-one or endpoint entropy law is required for this identity. -/
theorem densityWEntropy_hasDerivAt
    {D Dr : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (T : ℝ) (u : ℝ → M → ℝ)
    (hu : IsHeatPotOn Dr (reverseFamily (flowG S) T)
      (fun r x => -S.scalar (T - r) x) u)
    (hpos : ∀ r ∈ Dr.regular ∩ Ioi (0 : ℝ), ∀ x, 0 < u r x)
    {s : ℝ} (hs : s ∈ Dr.regular) (hspos : 0 < s) (hTs : T - s ∈ D.regular) :
    let G := reverseFamily (flowG S) T
    let f := perelmanPotential (Module.finrank ℝ E) s (u s)
    let hf := perelmanPotential_contMDiff (Module.finrank ℝ E) hspos
      (hu.sliceSmooth s (Dr.regular_subset hs)) (hpos s ⟨hs, hspos⟩)
    HasDerivAt (fun r => densityWEntropy (G.metric r) r (u r))
      (-2 * s * (∫ x, u s x * normSq0S (G.metric s) x 2
        (metricRicciAt (G.metric s) x +
          hessianSec (metricCov (G.metric s)) (metricCov_smooth (G.metric s)) f hf x -
            (1 / (2 * s)) • metricTensor0S (G.metric s) x)
        ∂riemannianVolumeMeasure (I := I) (M := M) (G.metric s))) s := by
  dsimp only
  have hu' : IsHeatPotOn Dr (reverseFamily (flowG S) T)
      (fun r x => (conjCoeff S (T - r)) x) u := by
    simpa only [conjCoeff_apply] using hu
  have h := w_rev_square S hS T u hu' hpos hs hspos hTs
  dsimp only at h
  have hd := density_potential (Module.finrank ℝ E) (u s) hspos (hpos s ⟨hs, hspos⟩)
  simp only [hd] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [(Dr.regular_isOpen.inter isOpen_Ioi).mem_nhds
    (show s ∈ Dr.regular ∩ Ioi (0 : ℝ) from ⟨hs, hspos⟩)] with r hr
  exact densityWEntropy_eq_wFunctional _ hr.2
    (hu.sliceSmooth r (Dr.regular_subset hr.1)) (hpos r hr)
/-- The normalized scale-times-Nash derivative is exactly W. -/
theorem scale_densityNashEntropy_hasDerivAt
    {D Dr : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (T : ℝ) (u : ℝ → M → ℝ)
    (hu : IsHeatPotOn Dr (reverseFamily (flowG S) T)
      (fun r x => -S.scalar (T - r) x) u)
    (hpos : ∀ r ∈ Dr.regular ∩ Ioi (0 : ℝ), ∀ x, 0 < u r x)
    {s : ℝ} (hs : s ∈ Dr.regular) (hspos : 0 < s) (hTs : T - s ∈ D.regular)
    (hmass : (∫ x, u s x ∂riemannianVolumeMeasure (I := I) (M := M)
      ((reverseFamily (flowG S) T).metric s)) = 1) :
    HasDerivAt (fun r => r * densityNashEntropy ((reverseFamily (flowG S) T).metric r) r (u r))
      (densityWEntropy ((reverseFamily (flowG S) T).metric s) s (u s)) s := by
  have hN := densityNashEntropy_hasDerivAt S hS T u hu hpos hs hspos hTs hmass
  have hW := densityWEntropy_eq ((reverseFamily (flowG S) T).metric s) hspos
    (hu.sliceSmooth s (Dr.regular_subset hs)) (hpos s ⟨hs, hspos⟩) hmass
  apply ((hasDerivAt_id s).mul hN).congr_deriv
  rw [hW]
  dsimp only [id]
  field_simp [hspos.ne']
  ring

/-- The second derivative of scale-times-Nash is the actual W dissipation. -/
theorem scale_densityNashEntropy_second_hasDerivAt
    {D Dr : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (T : ℝ) (u : ℝ → M → ℝ)
    (hu : IsHeatPotOn Dr (reverseFamily (flowG S) T)
      (fun r x => -S.scalar (T - r) x) u)
    (hpos : ∀ r ∈ Dr.regular ∩ Ioi (0 : ℝ), ∀ x, 0 < u r x)
    (hmass : ∀ r ∈ Dr.regular ∩ Ioi (0 : ℝ),
      (∫ x, u r x ∂riemannianVolumeMeasure (I := I) (M := M)
        ((reverseFamily (flowG S) T).metric r)) = 1)
    {s : ℝ} (hs : s ∈ Dr.regular) (hspos : 0 < s) (hTs : T - s ∈ D.regular) :
    let G := reverseFamily (flowG S) T
    let f := perelmanPotential (Module.finrank ℝ E) s (u s)
    let hf := perelmanPotential_contMDiff (Module.finrank ℝ E) hspos
      (hu.sliceSmooth s (Dr.regular_subset hs)) (hpos s ⟨hs, hspos⟩)
    HasDerivAt (fun r => deriv (fun q => q * densityNashEntropy (G.metric q) q (u q)) r)
      (-2 * s * (∫ x, u s x * normSq0S (G.metric s) x 2
        (metricRicciAt (G.metric s) x +
          hessianSec (metricCov (G.metric s)) (metricCov_smooth (G.metric s)) f hf x -
            (1 / (2 * s)) • metricTensor0S (G.metric s) x)
        ∂riemannianVolumeMeasure (I := I) (M := M) (G.metric s))) s := by
  dsimp only
  apply (densityWEntropy_hasDerivAt S hS T u hu hpos hs hspos hTs).congr_of_eventuallyEq
  have hT := (D.regular_isOpen.preimage (continuous_const.sub continuous_id)).mem_nhds hTs
  filter_upwards [(Dr.regular_isOpen.inter isOpen_Ioi).mem_nhds
    (show s ∈ Dr.regular ∩ Ioi (0 : ℝ) from ⟨hs, hspos⟩), hT] with r hr hTr
  exact (scale_densityNashEntropy_hasDerivAt S hS T u hu hpos hr.1 hr.2 hTr (hmass r hr)).deriv

/-- W is nonincreasing in backward time; no claim that its value is nonpositive. -/
theorem densityWEntropy_deriv_nonpos
    {D Dr : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (T : ℝ) (u : ℝ → M → ℝ)
    (hu : IsHeatPotOn Dr (reverseFamily (flowG S) T)
      (fun r x => -S.scalar (T - r) x) u)
    (hpos : ∀ r ∈ Dr.regular ∩ Ioi (0 : ℝ), ∀ x, 0 < u r x)
    {s : ℝ} (hs : s ∈ Dr.regular) (hspos : 0 < s) (hTs : T - s ∈ D.regular) :
    deriv (fun r => densityWEntropy ((reverseFamily (flowG S) T).metric r) r (u r)) s ≤ 0 := by
  rw [(densityWEntropy_hasDerivAt S hS T u hu hpos hs hspos hTs).deriv]
  apply mul_nonpos_of_nonpos_of_nonneg (by nlinarith [hspos])
  exact integral_nonneg fun x => mul_nonneg (hpos s ⟨hs, hspos⟩ x).le
    (normSq0S_nonneg _ x 2 _)

/-- Exact backward F-energy dissipation for positive conjugate probabilities. -/
theorem densityPerelmanEnergy_hasDerivAt
    {D Dr : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (T : ℝ) (u : ℝ → M → ℝ)
    (hu : IsHeatPotOn Dr (reverseFamily (flowG S) T)
      (fun r x => -S.scalar (T - r) x) u)
    (hpos : ∀ r ∈ Dr.regular ∩ Ioi (0 : ℝ), ∀ x, 0 < u r x)
    (hmass : ∀ r ∈ Dr.regular ∩ Ioi (0 : ℝ),
      (∫ x, u r x ∂riemannianVolumeMeasure (I := I) (M := M)
        ((reverseFamily (flowG S) T).metric r)) = 1)
    {s : ℝ} (hs : s ∈ Dr.regular) (hspos : 0 < s) (hTs : T - s ∈ D.regular) :
    let G := reverseFamily (flowG S) T
    let f := perelmanPotential (Module.finrank ℝ E) s (u s)
    let hf := perelmanPotential_contMDiff (Module.finrank ℝ E) hspos
      (hu.sliceSmooth s (Dr.regular_subset hs)) (hpos s ⟨hs, hspos⟩)
    HasDerivAt (fun r => densityPerelmanEnergy (G.metric r) r (u r))
      (-2 * (∫ x, u s x * normSq0S (G.metric s) x 2
        (metricRicciAt (G.metric s) x +
          hessianSec (metricCov (G.metric s)) (metricCov_smooth (G.metric s)) f hf x)
        ∂riemannianVolumeMeasure (I := I) (M := M) (G.metric s))) s := by
  dsimp only
  let G := reverseFamily (flowG S) T
  let n := Module.finrank ℝ E
  have hN := densityNashEntropy_hasDerivAt S hS T u hu hpos hs hspos hTs
    (hmass s ⟨hs, hspos⟩)
  have hW := densityWEntropy_hasDerivAt S hS T u hu hpos hs hspos hTs
  dsimp only at hW
  have hEq := densityWEntropy_eq (G.metric s) hspos
    (hu.sliceSmooth s (Dr.regular_subset hs)) (hpos s ⟨hs, hspos⟩) (hmass s ⟨hs, hspos⟩)
  have hSq := integral_density_ricciHessian_shift (G.metric s) hspos
    (hu.sliceSmooth s (Dr.regular_subset hs)) (hpos s ⟨hs, hspos⟩) (1 / (2 * s))
  dsimp only at hSq
  let f := perelmanPotential (Module.finrank ℝ E) s (u s)
  have hf := perelmanPotential_contMDiff (Module.finrank ℝ E) hspos
    (hu.sliceSmooth s (Dr.regular_subset hs)) (hpos s ⟨hs, hspos⟩)
  let A := fun x => metricRicciAt (G.metric s) x +
    hessianSec (metricCov (G.metric s)) (metricCov_smooth (G.metric s)) f hf x
  change (∫ x, u s x * normSq0S (G.metric s) x 2 (A x - (1 / (2 * s)) • metricTensor0S (G.metric s)
    x)
    ∂riemannianVolumeMeasure (I := I) (M := M) (G.metric s)) =
      (∫ x, u s x * normSq0S (G.metric s) x 2 (A x)
        ∂riemannianVolumeMeasure (I := I) (M := M) (G.metric s)) -
        2 * (1 / (2 * s)) * densityPerelmanEnergy (G.metric s) s (u s) +
        (1 / (2 * s)) ^ 2 * (Module.finrank ℝ E : ℝ)*
          (∫ x, u s x ∂riemannianVolumeMeasure (I := I) (M := M) (G.metric s)) at hSq
  rw [hmass s ⟨hs, hspos⟩, mul_one] at hSq
  have hd := ((hW.sub hN).add_const ((n: ℝ) / 2)).div (hasDerivAt_id s) hspos.ne'
  refine (hd.congr_deriv ?_).congr_of_eventuallyEq ?_
  · dsimp only [id, Pi.sub_apply]
    rw [hEq, hSq]
    dsimp only [n]
    field_simp [hspos.ne']
    ring
  · filter_upwards [(Dr.regular_isOpen.inter isOpen_Ioi).mem_nhds
      (show s ∈ Dr.regular ∩ Ioi (0 : ℝ) from ⟨hs, hspos⟩)] with r hr
    have he := densityWEntropy_eq (G.metric r) hr.2
      (hu.sliceSmooth r (Dr.regular_subset hr.1)) (hpos r hr) (hmass r hr)
    dsimp only [Pi.add_apply, Pi.sub_apply, Pi.div_apply, id]
    rw [he]
    have hrpos : 0 < r := hr.2
    dsimp only [n, G]
    field_simp [hrpos.ne']
    ring

end DifferentialGeometry.PDE.RicciFlow.Entropy

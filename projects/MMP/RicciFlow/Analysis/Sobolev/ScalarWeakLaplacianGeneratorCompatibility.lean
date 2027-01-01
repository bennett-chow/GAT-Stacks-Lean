/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarOpenRelativeOperator
import RicciFlow.Analysis.Sobolev.ScalarRelativeResolventApproximation
import RicciFlow.Analysis.Sobolev.ScalarRelativeBoundedEvolution

/-!
# Native operator graph regularization and bounded evolution

The same positive weak Laplacian and resolvent determine canonical graph
approximations. Open trajectories are conjugates of the original relative evolution.
-/

noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff Topology ENNReal InnerProductSpace RealInnerProductSpace

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Sobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

variable (g : SmoothRiemannianMetric I M)
local notation "L₂" => Lp ℝ 2 (riemannianVolumeMeasure I M g)

/-- The actual scaled resolvent, bundled in the original operator domain. -/
def scalarResolventDomainApproximation (r : ℝ) (hr : 0 < r) (f : L₂) :
    (scalarWeakLaplacianOperator g).domain :=
  ⟨r • scalarResolvent g r hr f, (scalarWeakLaplacianOperator g).domain.smul_mem r
    (scalarResolvent_mem_scalarWeakLaplacianOperator_domain g r hr f)⟩

/-- The operator of the canonical approximation is the literal scaled residual. -/
theorem scalarWeakLaplacianOperator_domainApproximation (r : ℝ) (hr : 0 < r) (f : L₂) :
    scalarWeakLaplacianOperator g (scalarResolventDomainApproximation g r hr f) =
      r • (f - (scalarResolventDomainApproximation g r hr f : L₂)) := by
  change scalarWeakLaplacianOperator g
    (r • ⟨scalarResolvent g r hr f,
      scalarResolvent_mem_scalarWeakLaplacianOperator_domain g r hr f⟩) = _
  rw [LinearPMap.map_smul, scalarWeakLaplacianOperator_resolvent]
  rfl

/-- The named resolvent commutes with the native operator on its actual domain. -/
theorem scalarWeakLaplacianOperator_resolvent_commute (r : ℝ) (hr : 0 < r)
    (w : (scalarWeakLaplacianOperator g).domain) :
    scalarWeakLaplacianOperator g
      ⟨scalarResolvent g r hr (w : L₂),
        scalarResolvent_mem_scalarWeakLaplacianOperator_domain g r hr (w : L₂)⟩ =
      scalarResolvent g r hr (scalarWeakLaplacianOperator g w) := by
  rw [scalarWeakLaplacianOperator_resolvent]
  symm
  apply eq_sub_iff_add_eq.mpr
  simpa only [map_add, map_smul] using scalarResolvent_operator_inverse g r hr w

/-- Graph regularization realizes the scaled resolvent of the original operator value. -/
theorem scalarWeakLaplacianOperator_domainApproximation_commute (r : ℝ) (hr : 0 < r)
    (w : (scalarWeakLaplacianOperator g).domain) :
    scalarWeakLaplacianOperator g (scalarResolventDomainApproximation g r hr (w : L₂)) =
      r • scalarResolvent g r hr (scalarWeakLaplacianOperator g w) := by
  change scalarWeakLaplacianOperator g
    (r • ⟨scalarResolvent g r hr (w : L₂),
      scalarResolvent_mem_scalarWeakLaplacianOperator_domain g r hr (w : L₂)⟩) = _
  rw [LinearPMap.map_smul, scalarWeakLaplacianOperator_resolvent_commute]

/-- The regularized operator value belongs to one further native operator domain. -/
theorem scalarWeakLaplacianOperator_domainApproximation_mem_domain (r : ℝ) (hr : 0 < r)
    (w : (scalarWeakLaplacianOperator g).domain) :
    scalarWeakLaplacianOperator g (scalarResolventDomainApproximation g r hr (w : L₂)) ∈
      (scalarWeakLaplacianOperator g).domain := by
  rw [scalarWeakLaplacianOperator_domainApproximation_commute]
  exact (scalarWeakLaplacianOperator g).domain.smul_mem r
    (scalarResolvent_mem_scalarWeakLaplacianOperator_domain g r hr _)

/-- The native graph approximation has coefficient-one reciprocal-rate error. -/
theorem norm_scalarResolventDomainApproximation_sub_le (r : ℝ) (hr : 0 < r)
    (w : (scalarWeakLaplacianOperator g).domain) :
    ‖(scalarResolventDomainApproximation g r hr (w : L₂) : L₂) - (w : L₂)‖ ≤
      ‖scalarWeakLaplacianOperator g w‖ / r := by
  have he : scalarResolvent g r hr (scalarWeakLaplacianOperator g w) =
      (w : L₂) - r • scalarResolvent g r hr (w : L₂) := by
    apply eq_sub_iff_add_eq.mpr
    simpa only [map_add, map_smul] using scalarResolvent_operator_inverse g r hr w
  change ‖r • scalarResolvent g r hr (w : L₂) - (w : L₂)‖ ≤ _
  rw [norm_sub_rev, ← he]
  exact scalarResolvent_norm_apply_le g r hr _

/-- Graph regularization does not increase the norm of the operator value. -/
theorem norm_scalarWeakLaplacianOperator_domainApproximation_le (r : ℝ) (hr : 0 < r)
    (w : (scalarWeakLaplacianOperator g).domain) :
    ‖scalarWeakLaplacianOperator g (scalarResolventDomainApproximation g r hr (w : L₂))‖ ≤
      ‖scalarWeakLaplacianOperator g w‖ := by
  rw [scalarWeakLaplacianOperator_domainApproximation_commute, norm_smul,
    Real.norm_eq_abs, abs_of_pos hr]
  calc
    _ ≤ r * (‖scalarWeakLaplacianOperator g w‖ / r) :=
      mul_le_mul_of_nonneg_left (scalarResolvent_norm_apply_le g r hr _) hr.le
    _ = _ := mul_div_cancel₀ _ hr.ne'

/-- The actual operator graph pair converges along the whole positive-rate filter. -/
theorem tendsto_scalarResolventDomainApproximation_graph
    (w : (scalarWeakLaplacianOperator g).domain) :
    Tendsto (fun r : Ioi (0 : ℝ) =>
      ((scalarResolventDomainApproximation g r r.property (w : L₂) : L₂),
        scalarWeakLaplacianOperator g
          (scalarResolventDomainApproximation g r r.property (w : L₂))))
      atTop (𝓝 ((w : L₂), scalarWeakLaplacianOperator g w)) := by
  have h := (tendsto_smul_scalarResolvent g (w : L₂)).prodMk_nhds
    (tendsto_smul_scalarResolvent g (scalarWeakLaplacianOperator g w))
  convert h using 1
  funext r
  exact Prod.ext rfl (scalarWeakLaplacianOperator_domainApproximation_commute g r r.property w)

/-- Every whole unbounded positive-rate sequence has the same graph limit. -/
theorem tendsto_scalarResolventDomainApproximation_graph_sequence
    (w : (scalarWeakLaplacianOperator g).domain) (r : ℕ → Ioi (0 : ℝ))
    (hr : Tendsto r atTop atTop) :
    Tendsto (fun n =>
      ((scalarResolventDomainApproximation g (r n) (r n).property (w : L₂) : L₂),
        scalarWeakLaplacianOperator g
          (scalarResolventDomainApproximation g (r n) (r n).property (w : L₂))))
      atTop (𝓝 ((w : L₂), scalarWeakLaplacianOperator g w)) :=
  (tendsto_scalarResolventDomainApproximation_graph g w).comp hr

/-- Elements with one more native operator value approximate every native graph point. -/
theorem exists_scalarWeakLaplacianOperator_graph_approximation
    (w : (scalarWeakLaplacianOperator g).domain) (ε : ℝ) (hε : 0 < ε) :
    ∃ v : (scalarWeakLaplacianOperator g).domain,
      scalarWeakLaplacianOperator g v ∈ (scalarWeakLaplacianOperator g).domain ∧
      ‖(v : L₂) - (w : L₂)‖ < ε ∧
      ‖scalarWeakLaplacianOperator g v - scalarWeakLaplacianOperator g w‖ < ε := by
  have h := tendsto_scalarResolventDomainApproximation_graph g w
  obtain ⟨r, hr, hAr⟩ := ((Metric.tendsto_nhds.mp
    ((continuous_fst.tendsto _).comp h)) ε hε).and
      ((Metric.tendsto_nhds.mp ((continuous_snd.tendsto _).comp h)) ε hε) |>.exists
  refine ⟨scalarResolventDomainApproximation g r r.property (w : L₂),
    scalarWeakLaplacianOperator_domainApproximation_mem_domain g r r.property w, ?_, ?_⟩
  · simpa only [dist_eq_norm, Function.comp_apply, Prod.fst] using hr
  · simpa only [dist_eq_norm, Function.comp_apply, Prod.snd] using hAr

private abbrev openSigma (U : TopologicalSpace.Opens M) : SigmaCompactSpace U :=
  isSigmaCompact_iff_sigmaCompactSpace.mp (Geometry.isSigmaCompact_of_isOpen I U.isOpen)

variable (U : TopologicalSpace.Opens M)

/-- The named relative solution of scaled zero-extended forcing is the scaled native solution. -/
theorem scalarRelativeVariationalSolution_open_scaled :
    letI : SigmaCompactSpace U := openSigma (I := I) U
    ∀ (r : ℝ) (hr : 0 < r)
    (f : Lp ℝ 2 (riemannianVolumeMeasure I U (g.restrictOpen U))),
    scalarRelativeVariationalSolution g (U : Set M) r hr (r • scalarOpenL2Isometry g U f) =
      scalarOpenH1Equiv g U (r • scalarVariationalSolution (g.restrictOpen U) r hr f) := by
  let : SigmaCompactSpace U := openSigma (I := I) U
  intro r hr f
  rw [map_smul, scalarRelativeVariationalSolution_open, map_smul]

/-- Physical realization of the scaled native solution is the actual graph approximation. -/
theorem scalarOpenH1Equiv_domainApproximation :
    letI : SigmaCompactSpace U := openSigma (I := I) U
    ∀ (r : ℝ) (hr : 0 < r)
    (f : Lp ℝ 2 (riemannianVolumeMeasure I U (g.restrictOpen U))),
    scalarH1ToL2 g
      (scalarOpenH1Equiv g U (r • scalarVariationalSolution (g.restrictOpen U) r hr f)) =
      scalarOpenL2Isometry g U
        (scalarResolventDomainApproximation (g.restrictOpen U) r hr f) := by
  let : SigmaCompactSpace U := openSigma (I := I) U
  intro r hr f
  rw [scalarOpenH1Equiv_scalar, map_smul]
  rfl

/-- Both components of the native graph approximation converge after actual zero extension. -/
theorem tendsto_scalarOpenResolventDomainApproximation_graph :
    letI : SigmaCompactSpace U := openSigma (I := I) U
    ∀ (w : (scalarWeakLaplacianOperator (g.restrictOpen U)).domain),
    Tendsto (fun r : Ioi (0 : ℝ) =>
      (scalarOpenL2Isometry g U
        (scalarResolventDomainApproximation (g.restrictOpen U) r r.property w),
       scalarOpenL2Isometry g U (scalarWeakLaplacianOperator (g.restrictOpen U)
        (scalarResolventDomainApproximation (g.restrictOpen U) r r.property w))))
      atTop (𝓝 (scalarOpenL2Isometry g U w,
        scalarOpenL2Isometry g U (scalarWeakLaplacianOperator (g.restrictOpen U) w))) := by
  let : SigmaCompactSpace U := openSigma (I := I) U
  intro w
  have h := tendsto_scalarResolventDomainApproximation_graph (g.restrictOpen U) w
  have hZ := (scalarOpenL2Isometry g U).continuous
  exact ((hZ.tendsto _).comp ((continuous_fst.tendsto _).comp h)).prodMk_nhds
    ((hZ.tendsto _).comp ((continuous_snd.tendsto _).comp h))

/-- The canonical intrinsic conjugate of the original relative bounded evolution. -/
def scalarOpenBoundedEvolution (r : ℝ) (hr : 0 < r) (t : ℝ) :
    letI : SigmaCompactSpace U := openSigma (I := I) U
    TensorH1Compl (g.restrictOpen U) 0 0 →L[ℝ] TensorH1Compl (g.restrictOpen U) 0 0 :=
  letI : SigmaCompactSpace U := openSigma (I := I) U
  (scalarOpenH1Equiv g U).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((scalarRelativeBoundedEvolution g (U : Set M) r hr t).comp
      (scalarOpenH1Equiv g U).toContinuousLinearEquiv.toContinuousLinearMap)

/-- Conjugation returns the same original relative trajectory. -/
theorem scalarOpenH1Equiv_boundedEvolution :
    letI : SigmaCompactSpace U := openSigma (I := I) U
    ∀ (r : ℝ) (hr : 0 < r) (t : ℝ)
    (a : TensorH1Compl (g.restrictOpen U) 0 0),
    scalarOpenH1Equiv g U (scalarOpenBoundedEvolution g U r hr t a) =
      scalarRelativeBoundedEvolution g (U : Set M) r hr t (scalarOpenH1Equiv g U a) := by
  let : SigmaCompactSpace U := openSigma (I := I) U
  intro r hr t a
  exact (scalarOpenH1Equiv g U).apply_symm_apply _

/-- The same relative trajectory is the zero extension of its intrinsic scalar realization. -/
theorem scalarOpenBoundedEvolution_scalar :
    letI : SigmaCompactSpace U := openSigma (I := I) U
    ∀ (r : ℝ) (hr : 0 < r) (t : ℝ)
    (a : TensorH1Compl (g.restrictOpen U) 0 0),
    scalarH1ToL2 g
      (scalarRelativeBoundedEvolution g (U : Set M) r hr t (scalarOpenH1Equiv g U a)) =
      scalarOpenL2Isometry g U
        (scalarH1ToL2 (g.restrictOpen U) (scalarOpenBoundedEvolution g U r hr t a)) := by
  let : SigmaCompactSpace U := openSigma (I := I) U
  intro r hr t a
  exact scalarOpenH1Equiv_symm_scalar g U _

/-- The canonical intrinsic trajectory starts at the original native datum. -/
@[simp] theorem scalarOpenBoundedEvolution_zero :
    letI : SigmaCompactSpace U := openSigma (I := I) U
    ∀ (r : ℝ) (hr : 0 < r),
    scalarOpenBoundedEvolution g U r hr 0 = ContinuousLinearMap.id ℝ _ := by
  let : SigmaCompactSpace U := openSigma (I := I) U
  intro r hr
  ext a
  change (scalarOpenH1Equiv g U).symm
    (scalarRelativeBoundedEvolution g (U : Set M) r hr 0 (scalarOpenH1Equiv g U a)) = a
  rw [scalarRelativeBoundedEvolution_zero, ContinuousLinearMap.id_apply]
  exact (scalarOpenH1Equiv g U).symm_apply_apply a

/-- The original relative generator conjugates to the native variational residual. -/
theorem scalarOpenH1Equiv_symm_boundedGenerator :
    letI : SigmaCompactSpace U := openSigma (I := I) U
    ∀ (r : ℝ) (hr : 0 < r)
    (a : TensorH1Compl (g.restrictOpen U) 0 0),
    (scalarOpenH1Equiv g U).symm
      (scalarRelativeBoundedGenerator g (U : Set M) r hr (scalarOpenH1Equiv g U a)) =
      r • (a - r • scalarVariationalSolution (g.restrictOpen U) r hr
        (scalarH1ToL2 (g.restrictOpen U) a)) := by
  let : SigmaCompactSpace U := openSigma (I := I) U
  intro r hr a
  simp only [scalarRelativeBoundedGenerator, smul_apply, sub_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    map_smul, map_sub, (scalarOpenH1Equiv g U).symm_apply_apply]
  rw [scalarOpenH1Equiv_scalar, scalarRelativeVariationalSolution_open,
    (scalarOpenH1Equiv g U).symm_apply_apply]

/-- The scalar derivative uses the actual operator on the regularized current state. -/
theorem hasDerivAt_scalarOpenBoundedEvolution_scalar :
    letI : SigmaCompactSpace U := openSigma (I := I) U
    ∀ (r : ℝ) (hr : 0 < r)
    (a : TensorH1Compl (g.restrictOpen U) 0 0) (t : ℝ),
    HasDerivAt (fun s => scalarH1ToL2 (g.restrictOpen U)
      (scalarOpenBoundedEvolution g U r hr s a))
      (-(scalarWeakLaplacianOperator (g.restrictOpen U)
        (scalarResolventDomainApproximation (g.restrictOpen U) r hr
          (scalarH1ToL2 (g.restrictOpen U) (scalarOpenBoundedEvolution g U r hr t a))))) t := by
  let : SigmaCompactSpace U := openSigma (I := I) U
  intro r hr a t
  let T := scalarOpenH1Equiv g U
  let C := (scalarH1ToL2 (g.restrictOpen U)).comp
    T.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have h := C.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_scalarRelativeBoundedEvolution g (U : Set M) r hr (T a) t)
  change HasDerivAt (fun s => scalarH1ToL2 (g.restrictOpen U)
    (scalarOpenBoundedEvolution g U r hr s a))
    (C (-(scalarRelativeBoundedGenerator g (U : Set M) r hr
      (scalarRelativeBoundedEvolution g (U : Set M) r hr t (T a))))) t at h
  rw [map_neg] at h
  have he : C (scalarRelativeBoundedGenerator g (U : Set M) r hr
      (scalarRelativeBoundedEvolution g (U : Set M) r hr t (T a))) =
      scalarWeakLaplacianOperator (g.restrictOpen U)
        (scalarResolventDomainApproximation (g.restrictOpen U) r hr
          (scalarH1ToL2 (g.restrictOpen U) (scalarOpenBoundedEvolution g U r hr t a))) := by
    change scalarH1ToL2 (g.restrictOpen U) (T.symm
      (scalarRelativeBoundedGenerator g (U : Set M) r hr
        (scalarRelativeBoundedEvolution g (U : Set M) r hr t (T a)))) = _
    rw [← scalarOpenH1Equiv_boundedEvolution, scalarOpenH1Equiv_symm_boundedGenerator,
      map_smul, map_sub, map_smul, scalarWeakLaplacianOperator_domainApproximation]
    rfl
  rw [he] at h
  exact h

/-- Initial scalar derivatives converge to minus the operator for actual native domain data. -/
theorem tendsto_deriv_scalarOpenBoundedEvolution_zero :
    letI : SigmaCompactSpace U := openSigma (I := I) U
    ∀ (a : TensorH1Compl (g.restrictOpen U) 0 0)
    (ha : scalarH1ToL2 (g.restrictOpen U) a ∈
      (scalarWeakLaplacianOperator (g.restrictOpen U)).domain),
    Tendsto (fun r : Ioi (0 : ℝ) =>
      deriv (fun t => scalarH1ToL2 (g.restrictOpen U)
        (scalarOpenBoundedEvolution g U r r.property t a)) 0)
      atTop (𝓝 (-(scalarWeakLaplacianOperator (g.restrictOpen U)
        ⟨scalarH1ToL2 (g.restrictOpen U) a, ha⟩))) := by
  let : SigmaCompactSpace U := openSigma (I := I) U
  intro a ha
  have h := ((continuous_snd.tendsto _).comp
    (tendsto_scalarResolventDomainApproximation_graph (g.restrictOpen U)
      ⟨scalarH1ToL2 (g.restrictOpen U) a, ha⟩)).neg
  convert h using 1
  funext r
  rw [(hasDerivAt_scalarOpenBoundedEvolution_scalar g U r r.property a 0).deriv]
  have h0 : scalarOpenBoundedEvolution g U r r.property 0 a = a :=
    congrArg (fun V : TensorH1Compl (g.restrictOpen U) 0 0 →L[ℝ]
      TensorH1Compl (g.restrictOpen U) 0 0 => V a)
      (scalarOpenBoundedEvolution_zero g U r r.property)
  exact congrArg (fun b => -(scalarWeakLaplacianOperator (g.restrictOpen U)
    (scalarResolventDomainApproximation (g.restrictOpen U) r r.property
      (scalarH1ToL2 (g.restrictOpen U) b)))) h0

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral

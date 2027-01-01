/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.CovectorRegularizedNorm
import DifferentialGeometry.Analysis.Integration.Measure.Family.CompactSupportVariation
import DifferentialGeometry.Analysis.Integration.Measure.Family.CompactSupportContinuity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Equations.VolumeDensity
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Green.Identities
import DifferentialGeometry.Analysis.Sobolev.Intrinsic.Lp.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import DifferentialGeometry.Analysis.Calculus.Inverse.MatrixSmoothness
import DifferentialGeometry.Geometry.Metric.Family.InverseMetric.Regularity
import DifferentialGeometry.Geometry.Metric.Family.Regularity.JointDifferentialOperator

/-! # Physical weak norm of a covector heat solution

The metric and original covector determine the local weak gradient and moving-volume
subsolution. The curvature sign follows the Ricci volume law; the regularization
uses the actual squared covector norm, including its zero locus.
-/
noncomputable section
open Bundle Filter Manifold MeasureTheory Set
open scoped BigOperators ContDiff ENNReal Interval Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Riemannian.Forms

namespace DifferentialGeometry.Analysis.Sobolev.CovectorWeakNorm
universe uE uH uM
attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type uM} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [I.Boundaryless] [BoundarylessManifold I M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Joint smoothness of actual metric coefficients and the original covector section. -/
def JointSmoothOn (J : Set ℝ) (g : ℝ → SmoothRiemannianMetric I M)
    (α : ℝ → DifferentialForm I M 1) : Prop :=
  (∀ (z : M) (i j : Fin (Module.finrank ℝ E)),
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => chartGramMatrix (I := I) (g p.1) z p.2 i j)
      (J ×ˢ (trivializationAt E (TangentSpace I) z).baseSet)) ∧
  ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
    (fun p : ℝ × M => (⟨p.2, asCovector (α p.1) p.2⟩ :
      TotalSpace (E →L[ℝ] ℝ) (fun x => TangentSpace I x →L[ℝ] ℝ)))
    (J ×ˢ (univ : Set M))

/-- Pointwise physical length of the original covector. -/
def physicalNorm (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M 1)
    (x : M) : ℝ := Real.sqrt (normSq g α x)

/-- Totalized at zero; the theorem proves this is the actual local weak gradient. -/
def normGradient (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M 1)
    (x : M) : TangentSpace I x :=
  (2 * physicalNorm g α x)⁻¹ • gradFun g (fun y => normSq g α y) x

/-- Actual smooth spatial slice of a smooth spacetime test. -/
def testSlice (ψ : C^∞⟮𝓘(ℝ, ℝ).prod I, ℝ × M; ℝ⟯) (t : ℝ) :
    C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x => ψ (t, x), ψ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)⟩

/-- Compactly supported test whose support lies inside the open time interval. -/
def InteriorTest (a b : ℝ) (ψ : C^∞⟮𝓘(ℝ, ℝ).prod I, ℝ × M; ℝ⟯) : Prop :=
  HasCompactSupport (ψ : ℝ × M → ℝ) ∧
    tsupport (ψ : ℝ × M → ℝ) ⊆ Ioo a b ×ˢ (univ : Set M)

/-- Each spatial integral and both signed/absolute time integrals are genuine. -/
def PhysicalIntegrable (g : ℝ → SmoothRiemannianMetric I M) (a b : ℝ)
    (F : ℝ → M → ℝ) : Prop :=
  (∀ t ∈ Icc a b, Integrable (F t) (riemannianVolumeMeasure I M (g t))) ∧
  IntervalIntegrable (fun t => ∫ x, F t x ∂riemannianVolumeMeasure I M (g t))
    volume a b ∧
  IntervalIntegrable (fun t => ∫ x, |F t x| ∂riemannianVolumeMeasure I M (g t))
    volume a b

/-- Separate physical integrability of time, Laplace and scalar-curvature test terms. -/
def TestIntegrability (g : ℝ → SmoothRiemannianMetric I M) (a b : ℝ)
    (f : ℝ → M → ℝ) (ψ : C^∞⟮𝓘(ℝ, ℝ).prod I, ℝ × M; ℝ⟯) : Prop :=
  PhysicalIntegrable g a b (fun t x => f t x * deriv (fun s => ψ (s, x)) t) ∧
  PhysicalIntegrable g a b (fun t x => f t x * ΔG (g t) (testSlice ψ t) x) ∧
  PhysicalIntegrable g a b (fun t x => f t x * metricScalarAt (g t) x * ψ (t, x))

/-- Distributional testing functional with the Ricci moving-volume curvature sign. -/
def weakFunctional (g : ℝ → SmoothRiemannianMetric I M) (a b : ℝ)
    (f : ℝ → M → ℝ) (ψ : C^∞⟮𝓘(ℝ, ℝ).prod I, ℝ × M; ℝ⟯) : ℝ :=
  ∫ t in a..b, ∫ x, f t x * (deriv (fun s => ψ (s, x)) t +
    ΔG (g t) (testSlice ψ t) x - metricScalarAt (g t) x * ψ (t, x))
      ∂riemannianVolumeMeasure I M (g t)

/-- Actual moving-volume cylinder, expressed by the canonical density relative to g_a. -/
def physicalCylinder (g : ℝ → SmoothRiemannianMetric I M) (a b : ℝ)
    (K : Set M) : Measure (ℝ × M) :=
  (((volume.restrict (Icc a b)).prod (riemannianVolumeMeasure I M (g a))).withDensity
    (fun p => ENNReal.ofReal (riemannianVolumeDensity (g a) (g p.1) p.2))).restrict
      ((univ : Set ℝ) ×ˢ K)

/-- The distributional norm subsolution has the real Ricci moving-volume sign. -/
def WeakContract (g : ℝ → SmoothRiemannianMetric I M)
    (α : ℝ → DifferentialForm I M 1) (a b : ℝ) : Prop :=
  let u := fun t x => physicalNorm (g t) (α t) x
  ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc a b ×ˢ univ) ∧
  ∀ ψ : C^∞⟮𝓘(ℝ, ℝ).prod I, ℝ × M; ℝ⟯, InteriorTest a b ψ →
    TestIntegrability g a b u ψ ∧
    ((∀ p, 0 ≤ ψ p) → 0 ≤ weakFunctional g a b u ψ)

/-- The moving-volume integration identity itself is produced, before epsilon passage. -/
def PrelimitContract (g : ℝ → SmoothRiemannianMetric I M)
    (α : ℝ → DifferentialForm I M 1) (a b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ v : ℝ → C^∞⟮I, M; ℝ⟯,
    (∀ t x, v t x = regularizedNorm (g t) (α t) ε x) ∧
    (∀ t ∈ Icc a b, ∀ x,
      HasDerivAt (fun s => regularizedNorm (g s) (α s) ε x)
        (deriv (fun s => regularizedNorm (g s) (α s) ε x) t) t ∧
      deriv (fun s => regularizedNorm (g s) (α s) ε x) t ≤ ΔG (g t) (v t) x) ∧
    ∀ ψ : C^∞⟮𝓘(ℝ, ℝ).prod I, ℝ × M; ℝ⟯, InteriorTest a b ψ →
      TestIntegrability g a b (fun t x => v t x) ψ ∧
      PhysicalIntegrable g a b (fun t x => ψ (t, x) *
        (ΔG (g t) (v t) x - deriv (fun s => regularizedNorm (g s) (α s) ε x) t)) ∧
      weakFunctional g a b (fun t x => v t x) ψ =
        (∫ t in a..b, ∫ x, ψ (t, x) *
          (ΔG (g t) (v t) x - deriv (fun s => regularizedNorm (g s) (α s) ε x) t)
            ∂riemannianVolumeMeasure I M (g t)) ∧
      ((∀ p, 0 ≤ ψ p) → 0 ≤ weakFunctional g a b (fun t x => v t x) ψ)

/-- Finite-p local physical convergence and the full signed weak functional limit. -/
def LimitContract (g : ℝ → SmoothRiemannianMetric I M)
    (α : ℝ → DifferentialForm I M 1) (a b : ℝ) : Prop :=
  let u := fun t x => physicalNorm (g t) (α t) x
  (∀ (K : Set M), IsCompact K →
    physicalCylinder g a b K univ < (∞ : ℝ≥0∞) ∧
    (∀ F : ℝ × M → ℝ≥0∞, Measurable F →
      (∫⁻ p, F p ∂physicalCylinder g a b K) =
        ∫⁻ t in Icc a b, ∫⁻ x in K, F (t, x) ∂riemannianVolumeMeasure I M (g t)) ∧
    ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ (∞ : ℝ≥0∞) →
      MemLp (fun z : ℝ × M => u z.1 z.2) p (physicalCylinder g a b K) ∧
      (∀ ε : ℝ, 0 < ε →
        MemLp (fun z : ℝ × M => u z.1 z.2 - regularizedNorm (g z.1) (α z.1) ε z.2)
          p (physicalCylinder g a b K) ∧
        eLpNorm (fun z : ℝ × M => u z.1 z.2 - regularizedNorm (g z.1) (α z.1) ε z.2)
          p (physicalCylinder g a b K) ≤
            ENNReal.ofReal ε * (physicalCylinder g a b K univ) ^ (1 / p.toReal)) ∧
      Tendsto (fun ε : ℝ =>
        eLpNorm (fun z : ℝ × M => u z.1 z.2 - regularizedNorm (g z.1) (α z.1) ε z.2)
          p (physicalCylinder g a b K)) (𝓝[>] (0 : ℝ)) (𝓝 0)) ∧
  ∀ ψ : C^∞⟮𝓘(ℝ, ℝ).prod I, ℝ × M; ℝ⟯, InteriorTest a b ψ →
    Tendsto (fun ε : ℝ => weakFunctional g a b
      (fun t x => regularizedNorm (g t) (α t) ε x) ψ)
      (𝓝[>] (0 : ℝ)) (𝓝 (weakFunctional g a b u ψ))

/-- Existing native weak-gradient predicate, with actual local metric Lp and zero locus. -/
def SpatialContract (g : ℝ → SmoothRiemannianMetric I M)
    (α : ℝ → DifferentialForm I M 1) (a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b,
    let u := physicalNorm (g t) (α t)
    let G := normGradient (g t) (α t)
    DifferentialGeometry.Analysis.Sobolev.IntrinsicLp.HasWeakRiemannianGradLp
      (g t) u (fun x => (G x : E)) ∧
    (∀ x, asCovector (α t) x = 0 → G x = 0) ∧
    (∀ x, (g t).inner x (G x) (G x) ≤ connectionEnergy (g t) (α t) x) ∧
    ∀ (K : Set M), IsCompact K → ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ (∞ : ℝ≥0∞) →
      MemLp u p ((riemannianVolumeMeasure I M (g t)).restrict K) ∧
      MemLp (fun x => Real.sqrt ((g t).inner x (G x) (G x))) p
        ((riemannianVolumeMeasure I M (g t)).restrict K) ∧
      (∀ ε : ℝ, 0 < ε →
        MemLp (fun x => Real.sqrt ((g t).inner x
          (gradFun (g t) (regularizedNorm (g t) (α t) ε) x - G x)
          (gradFun (g t) (regularizedNorm (g t) (α t) ε) x - G x))) p
            ((riemannianVolumeMeasure I M (g t)).restrict K)) ∧
      Tendsto (fun ε : ℝ =>
        eLpNorm (fun x => Real.sqrt ((g t).inner x
          (gradFun (g t) (regularizedNorm (g t) (α t) ε) x - G x)
          (gradFun (g t) (regularizedNorm (g t) (α t) ε) x - G x))) p
            ((riemannianVolumeMeasure I M (g t)).restrict K))
        (𝓝[>] (0 : ℝ)) (𝓝 0)

/-- All four outputs concern exactly the supplied original metric and one-form family. -/
def Conclusions (g : ℝ → SmoothRiemannianMetric I M)
    (α : ℝ → DifferentialForm I M 1) (a b : ℝ) : Prop :=
  WeakContract g α a b ∧ PrelimitContract g α a b ∧
    LimitContract g α a b ∧ SpatialContract g α a b


omit [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
open scoped Matrix.Norms.Elementwise in
private lemma inverseGram_joint (J : Set ℝ) (g : ℝ → SmoothRiemannianMetric I M)
    (α : ℝ → DifferentialForm I M 1) (h : JointSmoothOn J g α)
    (z : M) (i j : Fin (Module.finrank ℝ E)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => chartInvGramMatrix (g p.1) z p.2 i j)
      (J ×ˢ (trivializationAt E (TangentSpace I) z).baseSet) := by
  let A := fun (p : ℝ × M) (k l : Fin (Module.finrank ℝ E)) =>
    chartGramMatrix (g p.1) z p.2 k l
  have hA : ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      𝓘(ℝ, Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ) ∞ A
      (J ×ˢ (trivializationAt E (TangentSpace I) z).baseSet) :=
    contMDiffOn_pi_space.mpr fun k => contMDiffOn_pi_space.mpr fun l => h.1 z k l
  intro p hp
  have hd : Matrix.det (A p) ≠ 0 := (chartGramMatrix_det_pos (g p.1) z hp.2).ne'
  have hi := DifferentialGeometry.Analysis.contDiffAt_inv_of_entries
    (fun B : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ => B)
    (fun k l => contDiff_pi.mp (contDiff_pi.mp contDiff_id k) l) hd i j
  exact hi.contMDiffAt.comp_contMDiffWithinAt p (hA p hp)

omit [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
private lemma covectorComponent_joint (J : Set ℝ) (g : ℝ → SmoothRiemannianMetric I M)
    (α : ℝ → DifferentialForm I M 1) (h : JointSmoothOn J g α)
    (z : M) (i : Fin (Module.finrank ℝ E)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => asCovector (α p.1) p.2 (chartBasisVecFiber z i p.2))
      (J ×ˢ (trivializationAt E (TangentSpace I) z).baseSet) := by
  have ha := h.2.mono (fun p hp => ⟨hp.1, mem_univ p.2⟩ :
    J ×ˢ (trivializationAt E (TangentSpace I) z).baseSet ⊆ J ×ˢ univ)
  have hsnd : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (Prod.snd : ℝ × M → M)
      (J ×ˢ (trivializationAt E (TangentSpace I) z).baseSet) := contMDiffOn_snd
  have hv := (chartBasisVec_contMDiffOn (I := I) z i).comp hsnd (fun p hp => hp.2)
  have happ := ha.clm_bundle_apply (F₁ := E) (F₂ := ℝ)
    (E₁ := TangentSpace I (M := M)) (E₂ := Bundle.Trivial M ℝ)
    (b := fun p : ℝ × M => p.2) hv
  intro p hp
  have hh := happ p hp
  rw [Bundle.contMDiffWithinAt_totalSpace] at hh
  exact hh.2

omit [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
/-- The actual inverse metric and covector section produce a jointly smooth squared norm. -/
theorem normSq_jointContMDiffOn (J : Set ℝ) (hJ : IsOpen J)
    (g : ℝ → SmoothRiemannianMetric I M) (α : ℝ → DifferentialForm I M 1)
    (h : JointSmoothOn J g α) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => normSq (g p.1) (α p.1) p.2) (J ×ˢ univ) := by
  classical
  intro p hp
  let z := p.2
  let D := J ×ˢ (trivializationAt E (TangentSpace I) z).baseSet
  let f := fun q : ℝ × M => ∑ i : Fin (Module.finrank ℝ E),
    (∑ j : Fin (Module.finrank ℝ E), chartInvGramMatrix (g q.1) z q.2 i j *
      asCovector (α q.1) q.2 (chartBasisVecFiber z j q.2)) *
      asCovector (α q.1) q.2 (chartBasisVecFiber z i q.2)
  have hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ f D :=
    contMDiffOn_finsetSum fun i _ =>
      (contMDiffOn_finsetSum fun j _ =>
        (inverseGram_joint J g α h z i j).mul (covectorComponent_joint J g α h z j)).mul
          (covectorComponent_joint J g α h z i)
  have heq : ∀ q ∈ D, f q = normSq (g q.1) (α q.1) q.2 := by
    intro q hq
    change f q = asCovector (α q.1) q.2
      (metricSharp (g q.1) q.2 (asCovector (α q.1) q.2).toLinearMap)
    rw [metricSharp_eq_chartBasis_sum (g q.1) z _ hq.2, map_sum]
    simp only [map_smul, smul_eq_mul, ContinuousLinearMap.coe_coe]
    rfl
  have hpD : p ∈ D := ⟨hp.1, mem_baseSet_trivializationAt E (TangentSpace I) z⟩
  have hD : IsOpen D := hJ.prod (trivializationAt E (TangentSpace I) z).open_baseSet
  have hg := (hf p hpD).contMDiffAt (hD.mem_nhds hpD)
  have he : f =ᶠ[𝓝 p] (fun q => normSq (g q.1) (α q.1) q.2) :=
    Filter.eventually_of_mem (hD.mem_nhds hpD) heq
  exact (hg.congr_of_eventuallyEq he.symm).contMDiffWithinAt


omit [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
/-- The unsmoothed physical length is jointly continuous, including its zero locus. -/
theorem physicalNorm_jointContinuousOn (J : Set ℝ) (hJ : IsOpen J)
    (g : ℝ → SmoothRiemannianMetric I M) (α : ℝ → DifferentialForm I M 1)
    (h : JointSmoothOn J g α) :
    ContinuousOn (fun p : ℝ × M => physicalNorm (g p.1) (α p.1) p.2)
      (J ×ˢ univ) :=
  (normSq_jointContMDiffOn J hJ g α h).continuousOn.sqrt

omit [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
/-- Positive regularization is jointly smooth on precisely the original time domain. -/
theorem regularizedNorm_jointContMDiffOn (J : Set ℝ) (hJ : IsOpen J)
    (g : ℝ → SmoothRiemannianMetric I M) (α : ℝ → DifferentialForm I M 1)
    (h : JointSmoothOn J g α) {ε : ℝ} (he : 0 < ε) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => regularizedNorm (g p.1) (α p.1) ε p.2) (J ×ˢ univ) := by
  intro p hp
  have hn := (normSq_jointContMDiffOn J hJ g α h p hp).add
    (contMDiffWithinAt_const (c := ε ^ 2))
  have hpos : 0 < normSq (g p.1) (α p.1) p.2 + ε ^ 2 :=
    add_pos_of_nonneg_of_pos (normSq_nonneg _ _ _) (sq_pos_of_pos he)
  exact ((Real.contDiffAt_sqrt hpos.ne').contMDiffAt.comp_contMDiffWithinAt p hn).sub
    contMDiffWithinAt_const

omit [SigmaCompactSpace M] [I.Boundaryless] in
/-- The original squared covector norm is a globally smooth scalar on each slice. -/
theorem normSq_contMDiff (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M 1) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (normSq g α) := by
  obtain ⟨q, hq, _⟩ := squared_norm_gradient g α
  exact q.contMDiff.congr (fun x => (hq x).symm)

omit [SigmaCompactSpace M] in
/-- A global smooth slice of the literal positive-epsilon regularization. -/
def regularizedSlice (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M 1)
    (ε : ℝ) (he : 0 < ε) : C^∞⟮I, M; ℝ⟯ :=
  ⟨regularizedNorm g α ε, by
    obtain ⟨_, v, _, hv, _⟩ := covector_regularization g α he
    exact v.contMDiff.congr (fun x => (hv x).symm)⟩

omit [SigmaCompactSpace M] in
/-- The produced slice satisfies the actual covector heat subsolution inequality. -/
theorem regularizedSlice_subsolution (g : ℝ → SmoothRiemannianMetric I M)
    (α : ℝ → DifferentialForm I M 1) (t : ℝ)
    (hg : ActualRicciVariation g t) (ha : SolvesCovectorHeatAt g α t)
    {ε : ℝ} (he : 0 < ε) (x : M) :
    HasDerivAt (fun s => regularizedNorm (g s) (α s) ε x)
      (deriv (fun s => regularizedNorm (g s) (α s) ε x) t) t ∧
    deriv (fun s => regularizedNorm (g s) (α s) ε x) t ≤
      ΔG (g t) (regularizedSlice (g t) (α t) ε he) x := by
  obtain ⟨q, v, _, hv, hh⟩ := covector_evolution g α t hg ha he
  have hv' : v = regularizedSlice (g t) (α t) ε he := by ext y; exact hv y
  have hd := (hh x).1
  exact ⟨hd.deriv ▸ hd, by simpa only [hd.deriv, hv'] using (hh x).2.1⟩

omit [SigmaCompactSpace M] [I.Boundaryless] in
private lemma squaredNorm_gradient_bound (g : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M 1) (x : M) :
    g.inner x (gradFun g (normSq g α) x) (gradFun g (normSq g α) x) ≤
      4 * normSq g α x * connectionEnergy g α x := by
  obtain ⟨q, hq, _, hb⟩ := covector_gradient g α
  have heq : (q : M → ℝ) = normSq g α := funext hq
  simpa only [heq] using (hb x).2.2

omit [SigmaCompactSpace M] [I.Boundaryless] in
/-- At a zero of the covector the smooth squared norm has zero gradient. -/
theorem grad_normSq_eq_zero (g : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M 1) (x : M) (hz : normSq g α x = 0) :
    gradFun g (normSq g α) x = 0 := by
  by_contra hn
  have hp := g.pos x _ hn
  have hb := squaredNorm_gradient_bound g α x
  have hb0 : g.inner x (gradFun g (normSq g α) x) (gradFun g (normSq g α) x) ≤ 0 := by
    simpa only [hz, mul_zero, zero_mul] using hb
  exact (not_lt_of_ge hb0) hp

omit [SigmaCompactSpace M] [I.Boundaryless] in
/-- The totalized gradient obeys the coefficient-one pointwise Kato bound. -/
theorem normGradient_bound (g : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M 1) (x : M) :
    g.inner x (normGradient g α x) (normGradient g α x) ≤ connectionEnergy g α x := by
  by_cases hz : normSq g α x = 0
  · simp [normGradient, physicalNorm, hz, connectionEnergy_nonneg]
  have hq : 0 < normSq g α x := lt_of_le_of_ne (normSq_nonneg g α x) (Ne.symm hz)
  have hu : 0 < physicalNorm g α x := Real.sqrt_pos.mpr hq
  have hs : physicalNorm g α x ^ 2 = normSq g α x := Real.sq_sqrt hq.le
  unfold normGradient
  rw [g.metric_inner_smul_self]
  calc
    _ ≤ (2 * physicalNorm g α x)⁻¹ ^ 2 *
        (4 * normSq g α x * connectionEnergy g α x) :=
      mul_le_mul_of_nonneg_left (squaredNorm_gradient_bound g α x) (sq_nonneg _)
    _ = connectionEnergy g α x := by rw [← hs]; field_simp; ring

omit [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
/-- The chosen weak-gradient candidate is exactly zero on the original zero locus. -/
theorem normGradient_eq_zero (g : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M 1) (x : M) (hz : asCovector α x = 0) :
    normGradient g α x = 0 := by
  have hq : normSq g α x = 0 := (normSq_eq_zero_iff g α x).2 hz
  simp [normGradient, physicalNorm, hq]

omit [SigmaCompactSpace M] [I.Boundaryless] in
/-- The smooth gradients have the literal radial coefficient required for epsilon passage. -/
theorem grad_regularizedNorm (g : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M 1) {ε : ℝ} (he : 0 < ε) (x : M) :
    gradFun g (regularizedNorm g α ε) x =
      (2 * Real.sqrt (normSq g α x + ε ^ 2))⁻¹ • gradFun g (normSq g α) x := by
  have hp : normSq g α x + ε ^ 2 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (normSq_nonneg g α x) (sq_pos_of_pos he)).ne'
  have hd : HasDerivAt (fun z : ℝ => Real.sqrt (z + ε ^ 2) - ε)
      ((2 * Real.sqrt (normSq g α x + ε ^ 2))⁻¹) (normSq g α x) := by
    simpa only [id_eq, one_div] using
      (((hasDerivAt_id (normSq g α x)).add_const (ε ^ 2)).sqrt hp).sub_const ε
  exact (gradFun_comp g hd.differentiableAt
    ((normSq_contMDiff g α).mdifferentiable (by simp) x)).trans (by rw [hd.deriv])


omit [SigmaCompactSpace M] [I.Boundaryless] in
/-- Every point, including a zero of the form, has the asserted regularized gradient limit. -/
theorem tendsto_grad_regularizedNorm (g : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M 1) (x : M) :
    Tendsto (fun ε : ℝ => gradFun g (regularizedNorm g α ε) x) (𝓝[>] (0 : ℝ))
      (𝓝 (normGradient g α x)) := by
  by_cases hz : normSq g α x = 0
  · have hg := grad_normSq_eq_zero g α x hz
    have he : (fun ε : ℝ => gradFun g (regularizedNorm g α ε) x) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun _ => (0 : TangentSpace I x)) := by
      filter_upwards [self_mem_nhdsWithin] with ε he
      rw [grad_regularizedNorm g α he x, hg, smul_zero]
    have hG : normGradient g α x = 0 := by simp [normGradient, physicalNorm, hz]
    rw [hG]
    exact tendsto_const_nhds.congr' he.symm
  have hp : 0 < normSq g α x := lt_of_le_of_ne (normSq_nonneg g α x) (Ne.symm hz)
  have hc : ContinuousAt (fun ε : ℝ =>
      (2 * Real.sqrt (normSq g α x + ε ^ 2))⁻¹ • gradFun g (normSq g α) x) 0 := by
    apply ContinuousAt.smul _ continuousAt_const
    apply ContinuousAt.inv₀
    · exact continuousAt_const.mul ((continuousAt_const.add (continuousAt_id.pow 2)).sqrt)
    · simpa using mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) (Real.sqrt_pos.mpr hp).ne'
  have ht : Tendsto (fun ε : ℝ =>
      (2 * Real.sqrt (normSq g α x + ε ^ 2))⁻¹ • gradFun g (normSq g α) x)
      (𝓝[>] (0 : ℝ)) (𝓝 (normGradient g α x)) := by
    simpa only [normGradient, physicalNorm, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with ε he
  exact (grad_regularizedNorm g α he x).symm


omit [I.Boundaryless] [BoundarylessManifold I M] in
private lemma physicalIntegrable_of_compact_support
    (g : ℝ → SmoothRiemannianMetric I M) (α : ℝ → DifferentialForm I M 1)
    {a b : ℝ} (hab : a ≤ b) {J : Set ℝ} (hsub : Icc a b ⊆ J)
    (h : JointSmoothOn J g α) (f : ℝ → M → ℝ)
    (hf : ContinuousOn (fun p : ℝ × M => f p.1 p.2) (J ×ˢ univ))
    {K : Set M} (hK : IsCompact K) (hz : ∀ t ∈ J, ∀ x ∉ K, f t x = 0) :
    PhysicalIntegrable g a b f := by
  have hg := fun z i j => (h.1 z i j).continuousOn
  have hs : ∀ t ∈ Icc a b, Integrable (f t) (riemannianVolumeMeasure I M (g t)) := by
    intro t ht
    let : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure I M (g t)) :=
      riemannianVolumeMeasure_isFiniteMeasureOnCompacts (g t)
    have hc : Continuous (f t) := continuousOn_univ.mp <|
      hf.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun x _ => ⟨hsub ht, mem_univ x⟩)
    have hcs : HasCompactSupport (f t) := by
      apply HasCompactSupport.of_support_subset_isCompact hK
      intro x hx
      by_contra hn
      exact hx (hz t (hsub ht) x hn)
    exact hc.integrable_of_hasCompactSupport hcs
  have hc := continuousOn_integral_riemannianVolumeMeasure_of_compact_support g hg f hf hK hz
  have ha := continuousOn_integral_riemannianVolumeMeasure_of_compact_support g hg
    (fun t x => |f t x|) hf.abs hK (fun t ht x hx => by rw [hz t ht x hx, abs_zero])
  refine ⟨hs, ?_, ?_⟩
  · apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le hab] using hc.mono hsub
  · apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le hab] using ha.mono hsub

omit [SigmaCompactSpace M] [BoundarylessManifold I M] in
private lemma laplacian_jointContinuousOn
    (g : ℝ → SmoothRiemannianMetric I M) (α : ℝ → DifferentialForm I M 1)
    {J : Set ℝ} (hJ : IsOpen J) (h : JointSmoothOn J g α)
    (f : ℝ → C^∞⟮I, M; ℝ⟯)
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => f p.1 p.2) (J ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × M => ΔG (g p.1) (f p.1) p.2) (J ×ˢ univ) := by
  classical
  have hg := metricCLMSection_jointContMDiffOn_of_chartGram_on g J h.1
  refine continuousOn_of_locally_continuousOn ?_
  intro p hp
  let z := p.2
  let U : Set (ℝ × M) := univ ×ˢ chartLeviCivitaGoodSet (I := I) z
  refine ⟨U, isOpen_univ.prod (chartLeviCivitaGoodSet_isOpen (I := I) z),
    ⟨mem_univ _, self_mem_chartLeviCivitaGoodSet (I := I) z⟩, ?_⟩
  let S : Set (ℝ × M) := J ×ˢ chartLeviCivitaGoodSet (I := I) z
  let V : Set (ℝ × E) := J ×ˢ interior (extChartAt I z).target
  let F : ℝ → E → ℝ := fun t y => f t ((extChartAt I z).symm y)
  have hF : ContDiffOn ℝ ∞ (fun q : ℝ × E => F q.1 q.2) V := by
    have hsnd : ContMDiffOn 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E) ∞ (fun q : ℝ × E => q.2) V :=
      (contMDiff_iff_contDiff.mpr contDiff_snd).contMDiffOn
    have hsymm : ContMDiffOn 𝓘(ℝ, E) I ∞ (extChartAt I z).symm
        (extChartAt I z).target := contMDiffOn_extChartAt_symm (I := I) z
    have hmaps : MapsTo (fun q : ℝ × E => q.2) V (extChartAt I z).target :=
      fun q hq => interior_subset hq.2
    have hs := hsymm.comp hsnd hmaps
    have hfst : ContMDiffOn 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × E => q.1) V :=
      (contMDiff_iff_contDiff.mpr contDiff_fst).contMDiffOn
    exact (hf.comp (hfst.prodMk hs) (fun q hq => ⟨hq.1, mem_univ _⟩)).contDiffOn
  have hG : chartGramFamilyJointSmoothOn g z J := by
    intro i j t y ht hy
    exact (chartGramOnE_contDiffOn_of_contMDiffOn g hg z i j).contDiffAt
      ((hJ.prod isOpen_interior).mem_nhds ⟨ht, hy⟩)
  let A : ℝ × E → ℝ := fun q => ∑ i, ∑ j,
    chartInvGramOnE (g q.1) z i j q.2 *
      (partialDeriv i (partialDeriv j (F q.1)) q.2 -
        ∑ k, chartChristoffel (g q.1) z i j k q.2 * partialDeriv k (F q.1) q.2)
  have hA : ContinuousOn A V := by
    intro q hq
    have hFq := hF.contDiffAt ((hJ.prod isOpen_interior).mem_nhds hq)
    have hAq : ContDiffAt ℝ ∞ A q := by
      apply ContDiffAt.sum
      intro i _
      apply ContDiffAt.sum
      intro j _
      apply (chartInvGramOnE_joint_contDiffAt g z hG i j hq.1 hq.2).mul
      apply (partialDeriv_joint_contDiffAt (fun t y => partialDeriv j (F t) y) i
        (partialDeriv_joint_contDiffAt F j hFq)).sub
      apply ContDiffAt.sum
      intro k _
      exact (chartChristoffel_joint_contDiffAt g z hG i j k hq.1 hq.2).mul
        (partialDeriv_joint_contDiffAt F k hFq)
    exact hAq.continuousAt.continuousWithinAt
  have hψ : ContinuousOn (fun q : ℝ × M => (q.1, extChartAt I z q.2)) S :=
    continuous_fst.continuousOn.prodMk
      ((continuousOn_extChartAt (I := I) z).comp continuous_snd.continuousOn
        (fun q hq => chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hq.2))
  have hm : MapsTo (fun q : ℝ × M => (q.1, extChartAt I z q.2)) S V :=
    fun q hq => ⟨hq.1, chartLeviCivitaGoodSet_extChartAt_mem_interior (I := I) hq.2⟩
  refine ((hA.comp hψ hm).congr ?_).mono ?_
  · intro q hq
    simp only [Function.comp_apply]
    have hl : ΔG (g q.1) (f q.1) q.2 =
        laplacian (LeviCivita (g q.1)) (g q.1) (f q.1) q.2 :=
      (laplacian_levi_eq (g q.1) (f q.1).contMDiff q.2).symm
    rw [hl,
      laplacian_eq_chart_hessian_trace (g q.1) z (f q.1).contMDiff
        (chartLeviCivitaGoodSet_mem_chartAt_source (I := I) hq.2)]
    simp only [A, F, chartHessianTensor_def, chartIteratedPartialDeriv_def,
      chartInvGramOnE_def]
    rw [(extChartAt I z).left_inv
      (chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hq.2)]
    rfl
  · intro q hq
    exact ⟨hq.1.1, hq.2.2⟩

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]
  [I.Boundaryless] [BoundarylessManifold I M] in
private lemma timeDerivative_jointContMDiffOn {J : Set ℝ} (hJ : IsOpen J)
    {f : ℝ → M → ℝ}
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => f p.1 p.2) (J ×ˢ univ)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => deriv (fun s => f s p.2) p.1) (J ×ˢ univ) := by
  intro p hp
  exact (DifferentialGeometry.timeDeriv_smoothAt
    (hf.contMDiffAt ((hJ.prod isOpen_univ).mem_nhds hp)) (by simp)).contMDiffWithinAt

omit [SigmaCompactSpace M] in
private lemma scalar_jointContinuousOn
    (g : ℝ → SmoothRiemannianMetric I M) (α : ℝ → DifferentialForm I M 1)
    {J : Set ℝ} (hJ : IsOpen J) (h : JointSmoothOn J g α)
    (hRic : ∀ t ∈ J, ActualRicciVariation g t) :
    ContinuousOn (fun p : ℝ × M => metricScalarAt (g p.1) p.2) (J ×ˢ univ) := by
  have hc := (continuousOn_traceTimeDerivMetric_of_chartGram_contMDiffOn hJ h.1).div_const (-2)
  refine hc.congr ?_
  intro p hp
  have ht := PDE.RicciFlow.traceTimeDerivMetric_eq_neg_two_scalar_of_ricciFlow
    g (hRic p.1 hp.1) p.2
  change metricScalarAt (g p.1) p.2 = traceTimeDerivMetric (I := I) g p.1 p.2 / (-2)
  linarith [ht]

omit [SigmaCompactSpace M] [BoundarylessManifold I M] in
private lemma test_spatial_support (g : ℝ → SmoothRiemannianMetric I M)
    (ψ : C^∞⟮𝓘(ℝ, ℝ).prod I, ℝ × M; ℝ⟯)
    (hψ : HasCompactSupport (ψ : ℝ × M → ℝ)) :
    ∃ K : Set M, IsCompact K ∧ ∀ t x, x ∉ K →
      ψ (t, x) = 0 ∧ deriv (fun s => ψ (s, x)) t = 0 ∧
      ΔG (g t) (testSlice ψ t) x = 0 := by
  let K := Prod.snd '' tsupport (ψ : ℝ × M → ℝ)
  have hK : IsCompact K := hψ.image continuous_snd
  have hz : ∀ t x, x ∉ K → ψ (t, x) = 0 := by
    intro t x hx
    by_contra hn
    exact hx ⟨(t, x), subset_tsupport _ hn, rfl⟩
  refine ⟨K, hK, ?_⟩
  intro t x hx
  refine ⟨hz t x hx, ?_, ?_⟩
  · have he : (fun s => ψ (s, x)) = fun _ => (0 : ℝ) := funext fun s => hz s x hx
    rw [he, deriv_const]
  · have hs : tsupport (testSlice ψ t : M → ℝ) ⊆ K := by
      apply closure_minimal _ hK.isClosed
      intro y hy
      by_contra hn
      exact hy (hz t y hn)
    have hgrad : tsupport (gradG (g t) (testSlice ψ t)) ⊆ K :=
      (closure_minimal (support_gradFun_subset (g t) (testSlice ψ t))
        (isClosed_tsupport _)).trans hs
    by_contra hn
    exact hx (hgrad (Integral.DivergenceTheorem.support_divergence_g_subset
      (g t) (gradG (g t) (testSlice ψ t)) hn))

private lemma testIntegrability_of_continuous
    (g : ℝ → SmoothRiemannianMetric I M) (α : ℝ → DifferentialForm I M 1)
    {a b : ℝ} (hab : a ≤ b) {J : Set ℝ} (hJ : IsOpen J) (hsub : Icc a b ⊆ J)
    (h : JointSmoothOn J g α) (hRic : ∀ t ∈ J, ActualRicciVariation g t)
    {f : ℝ → M → ℝ}
    (hf : ContinuousOn (fun p : ℝ × M => f p.1 p.2) (J ×ˢ univ))
    (ψ : C^∞⟮𝓘(ℝ, ℝ).prod I, ℝ × M; ℝ⟯)
    (hψ : HasCompactSupport (ψ : ℝ × M → ℝ)) : TestIntegrability g a b f ψ := by
  obtain ⟨K, hK, hz⟩ := test_spatial_support g ψ hψ
  have hd := (timeDerivative_jointContMDiffOn (I := I) (M := M) hJ
    (f := fun t x => ψ (t, x)) ψ.contMDiff.contMDiffOn).continuousOn
  have hl := laplacian_jointContinuousOn g α hJ h (testSlice ψ) ψ.contMDiff.contMDiffOn
  have hr := scalar_jointContinuousOn g α hJ h hRic
  refine ⟨?_, ?_, ?_⟩
  · exact physicalIntegrable_of_compact_support g α hab hsub h _ (hf.mul hd) hK
      (fun t _ x hx => by rw [(hz t x hx).2.1, mul_zero])
  · exact physicalIntegrable_of_compact_support g α hab hsub h _ (hf.mul hl) hK
      (fun t _ x hx => by rw [(hz t x hx).2.2, mul_zero])
  · exact physicalIntegrable_of_compact_support g α hab hsub h _
      ((hf.mul hr).mul ψ.contMDiff.continuous.continuousOn) hK
      (fun t _ x hx => by rw [(hz t x hx).1, mul_zero])

private lemma smooth_weak_identity
    (g : ℝ → SmoothRiemannianMetric I M) (α : ℝ → DifferentialForm I M 1)
    {a b : ℝ} (hab : a ≤ b) {J : Set ℝ} (hJ : IsOpen J) (hsub : Icc a b ⊆ J)
    (h : JointSmoothOn J g α) (hRic : ∀ t ∈ J, ActualRicciVariation g t)
    (f : ℝ → C^∞⟮I, M; ℝ⟯)
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => f p.1 p.2) (J ×ˢ univ))
    (ψ : C^∞⟮𝓘(ℝ, ℝ).prod I, ℝ × M; ℝ⟯) (hψ : InteriorTest a b ψ) :
    TestIntegrability g a b (fun t x => f t x) ψ ∧
    PhysicalIntegrable g a b (fun t x => ψ (t, x) *
      (ΔG (g t) (f t) x - deriv (fun s => f s x) t)) ∧
    weakFunctional g a b (fun t x => f t x) ψ =
      ∫ t in a..b, ∫ x, ψ (t, x) *
        (ΔG (g t) (f t) x - deriv (fun s => f s x) t)
          ∂riemannianVolumeMeasure I M (g t) := by
  obtain ⟨K, hK, hz⟩ := test_spatial_support g ψ hψ.1
  have htest := testIntegrability_of_continuous g α hab hJ hsub h hRic
    (f := fun t x => f t x) hf.continuousOn ψ hψ.1
  have hdt := (timeDerivative_jointContMDiffOn (I := I) (M := M) hJ
    (f := fun t x => f t x) hf).continuousOn
  have hlap := laplacian_jointContinuousOn g α hJ h f hf
  have hB := physicalIntegrable_of_compact_support g α hab hsub h
    (fun t x => ψ (t, x) * ΔG (g t) (f t) x)
    (ψ.contMDiff.continuous.continuousOn.mul hlap) hK
    (fun t _ x hx => by rw [(hz t x hx).1, zero_mul])
  have hD := physicalIntegrable_of_compact_support g α hab hsub h
    (fun t x => ψ (t, x) * deriv (fun s => f s x) t)
    (ψ.contMDiff.continuous.continuousOn.mul hdt) hK
    (fun t _ x hx => by rw [(hz t x hx).1, zero_mul])
  have hBD := physicalIntegrable_of_compact_support g α hab hsub h
    (fun t x => ψ (t, x) * (ΔG (g t) (f t) x - deriv (fun s => f s x) t))
    (ψ.contMDiff.continuous.continuousOn.mul (hlap.sub hdt)) hK
    (fun t _ x hx => by rw [(hz t x hx).1, zero_mul])
  refine ⟨htest, hBD, ?_⟩
  let A := fun t => ∫ x, f t x * deriv (fun s => ψ (s, x)) t
    ∂riemannianVolumeMeasure I M (g t)
  let B := fun t => ∫ x, ψ (t, x) * ΔG (g t) (f t) x
    ∂riemannianVolumeMeasure I M (g t)
  let C := fun t => ∫ x, f t x * metricScalarAt (g t) x * ψ (t, x)
    ∂riemannianVolumeMeasure I M (g t)
  let D := fun t => ∫ x, ψ (t, x) * deriv (fun s => f s x) t
    ∂riemannianVolumeMeasure I M (g t)
  have hA : IntervalIntegrable A volume a b := htest.1.2.1
  have hBi : IntervalIntegrable B volume a b := hB.2.1
  have hC : IntervalIntegrable C volume a b := htest.2.2.2.1
  have hDi : IntervalIntegrable D volume a b := hD.2.1
  have hline (t : ℝ) (ht : t ∈ J) (x : M) :
      HasDerivAt (fun s => f s x) (deriv (fun s => f s x) t) t := by
    have hAt := hf.contMDiffAt (x := (t, x))
      ((hJ.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)
    exact ((contMDiffAt_iff_contDiffAt.mp
      (hAt.comp t (contMDiffAt_id.prodMk contMDiffAt_const))).differentiableAt
      (by simp)).hasDerivAt
  have hmass (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt (fun s => ∫ x, f s x * ψ (s, x)
        ∂riemannianVolumeMeasure I M (g s)) (D t + A t - C t) t := by
    have hv := hasDerivAt_integral_riemannianMeasureFamily_of_compact_support g hJ h.1
      (fun s x => f s x * ψ (s, x)) (hf.mul ψ.contMDiff.contMDiffOn |>.of_le (by simp))
      hK (fun s _ x hx => by rw [(hz s x hx).1, mul_zero]) (hsub ht)
    have he : (∫ x, deriv (fun s => f s x * ψ (s, x)) t +
        (1 / 2) * traceTimeDerivMetric (I := I) g t x * (f t x * ψ (t, x))
        ∂riemannianVolumeMeasure I M (g t)) = D t + A t - C t := by
      calc
        _ = ∫ x, (ψ (t, x) * deriv (fun s => f s x) t +
            f t x * deriv (fun s => ψ (s, x)) t) -
            f t x * metricScalarAt (g t) x * ψ (t, x)
            ∂riemannianVolumeMeasure I M (g t) := by
          apply integral_congr_ae (ae_of_all _ _)
          intro x
          have hp : HasDerivAt (fun s => ψ (s, x))
              (deriv (fun s => ψ (s, x)) t) t :=
            ((contMDiff_iff_contDiff.mp (ψ.contMDiff.comp
              (contMDiff_id.prodMk contMDiff_const))).differentiable (by simp) t).hasDerivAt
          have hprod := ((hline t (hsub ht) x).mul hp).deriv
          change deriv (fun s => f s x * ψ (s, x)) t = _ at hprod
          rw [hprod]
          have hr := PDE.RicciFlow.traceTimeDerivMetric_eq_neg_two_scalar_of_ricciFlow
            g (hRic t (hsub ht)) x
          rw [hr]
          ring
        _ = D t + A t - C t := by
          have hs := integral_sub ((hD.1 t ht).add (htest.1.1 t ht)) (htest.2.2.1 t ht)
          have ha := integral_add (hD.1 t ht) (htest.1.1 t ht)
          simp only [Pi.add_apply] at hs ha
          exact hs.trans (congrArg (fun r => r - C t) ha)
    exact (show HasDerivAt _ _ t from hv).congr_deriv he
  have hzero (t : ℝ) (ht : t = a ∨ t = b) (x : M) : ψ (t, x) = 0 := by
    by_contra hn
    have hs := (hψ.2 (subset_tsupport _ hn)).1
    rcases ht with rfl | rfl
    · exact (lt_irrefl _ hs.1)
    · exact (lt_irrefl _ hs.2)
  have hFTC : (∫ t in a..b, D t + A t - C t) = 0 := by
    have hv := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hmass t (by simpa only [uIcc_of_le hab] using ht))
      ((hDi.add hA).sub hC)
    simpa only [hzero b (Or.inr rfl), hzero a (Or.inl rfl), mul_zero, integral_zero,
      sub_self] using hv
  have hgreen (t : ℝ) (ht : t ∈ Icc a b) :
      (∫ x, f t x * ΔG (g t) (testSlice ψ t) x
        ∂riemannianVolumeMeasure I M (g t)) = B t := by
    have hcs : HasCompactSupport (testSlice ψ t : M → ℝ) := by
      apply HasCompactSupport.of_support_subset_isCompact hK
      intro x hx
      by_contra hn
      exact hx (hz t x hn).1
    have hv := Integral.DivergenceTheorem.green_second_identity_of_hasCompactSupport
      (g t) (f t).contMDiff (testSlice ψ t).contMDiff (Or.inr hcs)
    change (∫ x, f t x * ΔG (g t) (testSlice ψ t) x -
      ψ (t, x) * ΔG (g t) (f t) x ∂riemannianVolumeMeasure I M (g t)) = 0 at hv
    rw [integral_sub (htest.2.1.1 t ht) (hB.1 t ht)] at hv
    exact sub_eq_zero.mp hv
  have hw : weakFunctional g a b (fun t x => f t x) ψ =
      ∫ t in a..b, A t + B t - C t := by
    apply intervalIntegral.integral_congr_Ioo_of_le hab
    intro t ht
    have htc : t ∈ Icc a b := ⟨ht.1.le, ht.2.le⟩
    calc
      _ = ∫ x, (f t x * deriv (fun s => ψ (s, x)) t +
          f t x * ΔG (g t) (testSlice ψ t) x) -
          f t x * metricScalarAt (g t) x * ψ (t, x)
          ∂riemannianVolumeMeasure I M (g t) := by
        apply integral_congr_ae (ae_of_all _ _)
        intro x
        ring
      _ = A t + B t - C t := by
        have hs := integral_sub ((htest.1.1 t htc).add (htest.2.1.1 t htc))
          (htest.2.2.1 t htc)
        have ha := integral_add (htest.1.1 t htc) (htest.2.1.1 t htc)
        simp only [Pi.add_apply] at hs ha
        rw [hgreen t htc] at ha
        exact hs.trans (congrArg (fun r => r - C t) ha)
  have hr : (∫ t in a..b, ∫ x, ψ (t, x) *
      (ΔG (g t) (f t) x - deriv (fun s => f s x) t)
        ∂riemannianVolumeMeasure I M (g t)) = ∫ t in a..b, B t - D t := by
    apply intervalIntegral.integral_congr_Ioo_of_le hab
    intro t ht
    simp only [mul_sub]
    exact integral_sub (hB.1 t ⟨ht.1.le, ht.2.le⟩) (hD.1 t ⟨ht.1.le, ht.2.le⟩)
  rw [hw, hr, intervalIntegral.integral_sub (hA.add hBi) hC,
    intervalIntegral.integral_add hA hBi, intervalIntegral.integral_sub hBi hDi]
  rw [intervalIntegral.integral_sub (hDi.add hA) hC,
    intervalIntegral.integral_add hDi hA] at hFTC
  linarith

/-- The actual smooth regularizations satisfy the physical moving-volume Green identity. -/
theorem prelimitContract
    (g : ℝ → SmoothRiemannianMetric I M) (α : ℝ → DifferentialForm I M 1)
    {a b : ℝ} (hab : a < b) {J : Set ℝ} (hJ : IsOpen J) (hsub : Icc a b ⊆ J)
    (h : JointSmoothOn J g α) (hRic : ∀ t ∈ J, ActualRicciVariation g t)
    (hheat : ∀ t ∈ J, SolvesCovectorHeatAt g α t) : PrelimitContract g α a b := by
  intro ε he
  let v := fun t => regularizedSlice (g t) (α t) ε he
  have hv : ∀ t ∈ Icc a b, ∀ x,
      HasDerivAt (fun s => regularizedNorm (g s) (α s) ε x)
        (deriv (fun s => regularizedNorm (g s) (α s) ε x) t) t ∧
      deriv (fun s => regularizedNorm (g s) (α s) ε x) t ≤ ΔG (g t) (v t) x := by
    intro t ht x
    exact regularizedSlice_subsolution g α t (hRic t (hsub ht)) (hheat t (hsub ht)) he x
  refine ⟨v, fun _ _ => rfl, hv, ?_⟩
  intro ψ hψ
  have hid := smooth_weak_identity g α hab.le hJ hsub h hRic v
    (regularizedNorm_jointContMDiffOn J hJ g α h he) ψ hψ
  refine ⟨hid.1, hid.2.1, hid.2.2, ?_⟩
  intro hn
  rw [hid.2.2]
  apply intervalIntegral.integral_nonneg hab.le
  intro t ht
  apply integral_nonneg
  intro x
  exact mul_nonneg (hn (t, x)) (sub_nonneg.mpr (hv t ht x).2)

private def testWeight (g : ℝ → SmoothRiemannianMetric I M)
    (ψ : C^∞⟮𝓘(ℝ, ℝ).prod I, ℝ × M; ℝ⟯) (t : ℝ) (x : M) : ℝ :=
  deriv (fun s => ψ (s, x)) t + ΔG (g t) (testSlice ψ t) x -
    metricScalarAt (g t) x * ψ (t, x)

omit [SigmaCompactSpace M] in
private lemma testWeight_continuousOn
    (g : ℝ → SmoothRiemannianMetric I M) (α : ℝ → DifferentialForm I M 1)
    {J : Set ℝ} (hJ : IsOpen J) (h : JointSmoothOn J g α)
    (hRic : ∀ t ∈ J, ActualRicciVariation g t)
    (ψ : C^∞⟮𝓘(ℝ, ℝ).prod I, ℝ × M; ℝ⟯) :
    ContinuousOn (fun p : ℝ × M => testWeight g ψ p.1 p.2) (J ×ˢ univ) := by
  exact ((timeDerivative_jointContMDiffOn (I := I) (M := M) hJ
    (f := fun t x => ψ (t, x)) ψ.contMDiff.contMDiffOn).continuousOn.add
    (laplacian_jointContinuousOn g α hJ h (testSlice ψ) ψ.contMDiff.contMDiffOn)).sub
    ((scalar_jointContinuousOn g α hJ h hRic).mul ψ.contMDiff.continuous.continuousOn)

private lemma weakFunctional_error_bound
    (g : ℝ → SmoothRiemannianMetric I M) (α : ℝ → DifferentialForm I M 1)
    {a b : ℝ} (hab : a ≤ b) {J : Set ℝ} (hJ : IsOpen J) (hsub : Icc a b ⊆ J)
    (h : JointSmoothOn J g α) (hRic : ∀ t ∈ J, ActualRicciVariation g t)
    (ψ : C^∞⟮𝓘(ℝ, ℝ).prod I, ℝ × M; ℝ⟯)
    (hψ : HasCompactSupport (ψ : ℝ × M → ℝ)) {ε : ℝ} (he : 0 < ε) :
    |weakFunctional g a b (fun t x => regularizedNorm (g t) (α t) ε x) ψ -
      weakFunctional g a b (fun t x => physicalNorm (g t) (α t) x) ψ| ≤
      ε * ∫ t in a..b, ∫ x, |testWeight g ψ t x|
        ∂riemannianVolumeMeasure I M (g t) := by
  let u := fun t x => physicalNorm (g t) (α t) x
  let v := fun t x => regularizedNorm (g t) (α t) ε x
  let W := testWeight g ψ
  obtain ⟨K, hK, hz⟩ := test_spatial_support g ψ hψ
  have hw := testWeight_continuousOn g α hJ h hRic ψ
  have hwz : ∀ t ∈ J, ∀ x ∉ K, W t x = 0 := by
    intro t _ x hx
    simp only [W, testWeight, (hz t x hx).1, (hz t x hx).2.1,
      (hz t x hx).2.2, mul_zero, add_zero, sub_zero]
  have hu := physicalNorm_jointContinuousOn J hJ g α h
  have hv := (regularizedNorm_jointContMDiffOn J hJ g α h he).continuousOn
  have iw := physicalIntegrable_of_compact_support g α hab hsub h W hw hK hwz
  have iu := physicalIntegrable_of_compact_support g α hab hsub h (fun t x => u t x * W t x)
    (hu.mul hw) hK (fun t ht x hx => by rw [hwz t ht x hx, mul_zero])
  have iv := physicalIntegrable_of_compact_support g α hab hsub h (fun t x => v t x * W t x)
    (hv.mul hw) hK (fun t ht x hx => by rw [hwz t ht x hx, mul_zero])
  have ie := physicalIntegrable_of_compact_support g α hab hsub h
    (fun t x => (v t x - u t x) * W t x) ((hv.sub hu).mul hw) hK
    (fun t ht x hx => by rw [hwz t ht x hx, mul_zero])
  have hb : ∀ t x, |v t x - u t x| ≤ ε := by
    intro t x
    change |regularizedNorm (g t) (α t) ε x - Real.sqrt (normSq (g t) (α t) x)| ≤ ε
    rw [abs_sub_comm, abs_of_nonneg (regularizedNorm_bounds (g t) (α t) he x).2.2.1]
    exact (regularizedNorm_bounds (g t) (α t) he x).2.2.2
  have hid : weakFunctional g a b v ψ - weakFunctional g a b u ψ =
      ∫ t in a..b, ∫ x, (v t x - u t x) * W t x
        ∂riemannianVolumeMeasure I M (g t) := by
    change (∫ t in a..b, ∫ x, v t x * W t x ∂riemannianVolumeMeasure I M (g t)) -
      (∫ t in a..b, ∫ x, u t x * W t x ∂riemannianVolumeMeasure I M (g t)) = _
    rw [← intervalIntegral.integral_sub iv.2.1 iu.2.1]
    apply intervalIntegral.integral_congr_Ioo_of_le hab
    intro t ht
    have htc : t ∈ Icc a b := ⟨ht.1.le, ht.2.le⟩
    dsimp only
    rw [← integral_sub (iv.1 t htc) (iu.1 t htc)]
    apply integral_congr_ae (ae_of_all _ _)
    intro x
    ring
  rw [hid]
  calc
    _ ≤ ∫ t in a..b, |∫ x, (v t x - u t x) * W t x
        ∂riemannianVolumeMeasure I M (g t)| := intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ ∫ t in a..b, ε * ∫ x, |W t x| ∂riemannianVolumeMeasure I M (g t) := by
      apply intervalIntegral.integral_mono_on hab ie.2.1.abs (iw.2.2.const_mul ε)
      intro t ht
      calc
        _ ≤ ∫ x, |(v t x - u t x) * W t x|
            ∂riemannianVolumeMeasure I M (g t) := abs_integral_le_integral_abs
        _ ≤ ∫ x, ε * |W t x| ∂riemannianVolumeMeasure I M (g t) := by
          apply integral_mono (ie.1 t ht).abs ((iw.1 t ht).abs.const_mul ε)
          intro x
          change |(v t x - u t x) * W t x| ≤ ε * |W t x|
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hb t x) (abs_nonneg _)
        _ = _ := integral_const_mul _ _
    _ = _ := intervalIntegral.integral_const_mul _ _

/-- Full signed compact-test convergence, without a positivity restriction on the test. -/
theorem tendsto_weakFunctional_regularizedNorm
    (g : ℝ → SmoothRiemannianMetric I M) (α : ℝ → DifferentialForm I M 1)
    {a b : ℝ} (hab : a ≤ b) {J : Set ℝ} (hJ : IsOpen J) (hsub : Icc a b ⊆ J)
    (h : JointSmoothOn J g α) (hRic : ∀ t ∈ J, ActualRicciVariation g t)
    (ψ : C^∞⟮𝓘(ℝ, ℝ).prod I, ℝ × M; ℝ⟯)
    (hψ : HasCompactSupport (ψ : ℝ × M → ℝ)) :
    Tendsto (fun ε : ℝ => weakFunctional g a b
      (fun t x => regularizedNorm (g t) (α t) ε x) ψ)
      (𝓝[>] (0 : ℝ)) (𝓝 (weakFunctional g a b
        (fun t x => physicalNorm (g t) (α t) x) ψ)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _
    (show Tendsto (fun ε : ℝ => ε * ∫ t in a..b, ∫ x, |testWeight g ψ t x|
      ∂riemannianVolumeMeasure I M (g t)) (𝓝[>] (0 : ℝ)) (𝓝 0) from by
        have hε : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
          tendsto_id.mono_left nhdsWithin_le_nhds
        simpa only [zero_mul] using hε.mul_const
          (∫ t in a..b, ∫ x, |testWeight g ψ t x| ∂riemannianVolumeMeasure I M (g t)))
  filter_upwards [self_mem_nhdsWithin] with ε he
  simpa only [Real.norm_eq_abs] using
    weakFunctional_error_bound g α hab hJ hsub h hRic ψ hψ he

/-- The norm of the original covector is a weak subsolution with the physical Ricci sign. -/
theorem weakContract
    (g : ℝ → SmoothRiemannianMetric I M) (α : ℝ → DifferentialForm I M 1)
    {a b : ℝ} (hab : a < b) {J : Set ℝ} (hJ : IsOpen J) (hsub : Icc a b ⊆ J)
    (h : JointSmoothOn J g α) (hRic : ∀ t ∈ J, ActualRicciVariation g t)
    (hheat : ∀ t ∈ J, SolvesCovectorHeatAt g α t) : WeakContract g α a b := by
  have hu := physicalNorm_jointContinuousOn J hJ g α h
  refine ⟨hu.mono (prod_mono hsub Subset.rfl), ?_⟩
  intro ψ hψ
  refine ⟨testIntegrability_of_continuous g α hab.le hJ hsub h hRic
    (f := fun t x => physicalNorm (g t) (α t) x) hu ψ hψ.1, ?_⟩
  intro hn
  apply ge_of_tendsto (tendsto_weakFunctional_regularizedNorm g α hab.le hJ hsub h hRic ψ hψ.1)
  filter_upwards [self_mem_nhdsWithin] with ε he
  obtain ⟨v, hv, _, htest⟩ := prelimitContract g α hab hJ hsub h hRic hheat ε he
  simpa only [hv] using (htest ψ hψ).2.2.2 hn

omit [I.Boundaryless] [BoundarylessManifold I M] in
private lemma physicalCylinder_eq (g : ℝ → SmoothRiemannianMetric I M)
    (a b : ℝ) {K : Set M} (hK : MeasurableSet K) :
    physicalCylinder g a b K =
      ((volume.prod (riemannianVolumeMeasure I M (g a))).restrict (Icc a b ×ˢ K)).withDensity
        (fun p => ENNReal.ofReal (riemannianVolumeDensity (g a) (g p.1) p.2)) := by
  let : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure I M (g a)) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts (g a)
  rw [physicalCylinder,
    restrict_withDensity ((MeasurableSet.univ : MeasurableSet (univ : Set ℝ)).prod hK)]
  congr 1
  rw [← Measure.prod_restrict, Measure.restrict_univ, Measure.prod_restrict]

omit [I.Boundaryless] [BoundarylessManifold I M] in
private lemma physicalCylinder_ae_mem (g : ℝ → SmoothRiemannianMetric I M)
    (a b : ℝ) {K : Set M} (hK : MeasurableSet K) :
    ∀ᵐ p ∂physicalCylinder g a b K, p ∈ Icc a b ×ˢ K := by
  rw [physicalCylinder_eq g a b hK]
  exact (withDensity_absolutelyContinuous _ _).ae_le
    (ae_restrict_mem (measurableSet_Icc.prod hK))

omit [I.Boundaryless] [BoundarylessManifold I M] in
private lemma physicalCylinder_aestronglyMeasurable
    (g : ℝ → SmoothRiemannianMetric I M) (a b : ℝ) {K : Set M} (hK : IsCompact K)
    {f : ℝ × M → ℝ} (hf : ContinuousOn f (Icc a b ×ˢ K)) :
    AEStronglyMeasurable f (physicalCylinder g a b K) := by
  rw [physicalCylinder_eq g a b hK.measurableSet]
  exact (hf.aestronglyMeasurable (measurableSet_Icc.prod hK.measurableSet)).mono_ac
    (withDensity_absolutelyContinuous _ _)

omit [I.Boundaryless] [BoundarylessManifold I M] in
private lemma physicalCylinder_finite
    (g : ℝ → SmoothRiemannianMetric I M) (α : ℝ → DifferentialForm I M 1)
    (a b : ℝ) {J : Set ℝ} (hJ : IsOpen J) (hsub : Icc a b ⊆ J)
    (h : JointSmoothOn J g α) {K : Set M} (hK : IsCompact K) :
    physicalCylinder g a b K univ < (∞ : ℝ≥0∞) := by
  let μ := (volume : Measure ℝ).prod (riemannianVolumeMeasure I M (g a))
  let T := Icc a b ×ˢ K
  let : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure I M (g a)) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts (g a)
  let : IsFiniteMeasure ((riemannianVolumeMeasure I M (g a)).restrict K) :=
    isFiniteMeasure_restrict.mpr hK.measure_ne_top
  have hprod : μ.restrict T =
      (volume.restrict (Icc a b)).prod ((riemannianVolumeMeasure I M (g a)).restrict K) :=
    (Measure.prod_restrict _ _).symm
  let : IsFiniteMeasure (μ.restrict T) := by rw [hprod]; infer_instance
  have hd := (riemannianVolumeDensity_family_contMDiffOn (g a) g hJ h.1).continuousOn.mono
    (prod_mono hsub (subset_univ K))
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hd
  rw [physicalCylinder_eq g a b hK.measurableSet, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  calc
    _ ≤ ∫⁻ _, ENNReal.ofReal C ∂μ.restrict T := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (measurableSet_Icc.prod hK.measurableSet)] with p hp
      exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC p hp))
    _ < (∞ : ℝ≥0∞) := by
      simp only [lintegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

omit [I.Boundaryless] [BoundarylessManifold I M] in
private lemma physicalCylinder_lintegral
    (g : ℝ → SmoothRiemannianMetric I M) (α : ℝ → DifferentialForm I M 1)
    (a b : ℝ) {J : Set ℝ} (hJ : IsOpen J) (hsub : Icc a b ⊆ J)
    (h : JointSmoothOn J g α) {K : Set M} (hK : IsCompact K)
    (F : ℝ × M → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ p, F p ∂physicalCylinder g a b K) =
      ∫⁻ t in Icc a b, ∫⁻ x in K, F (t, x) ∂riemannianVolumeMeasure I M (g t) := by
  let μ := riemannianVolumeMeasure I M (g a)
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (g a)
  let : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_ne_top
  have hprod : (volume.prod μ).restrict (Icc a b ×ˢ K) =
      (volume.restrict (Icc a b)).prod (μ.restrict K) := (Measure.prod_restrict _ _).symm
  have hd : AEMeasurable (fun p : ℝ × M =>
      ENNReal.ofReal (riemannianVolumeDensity (g a) (g p.1) p.2))
      ((volume.restrict (Icc a b)).prod (μ.restrict K)) := by
    rw [← hprod]
    exact ENNReal.measurable_ofReal.comp_aemeasurable
      (((riemannianVolumeDensity_family_contMDiffOn (g a) g hJ h.1).continuousOn.mono
        (prod_mono hsub (subset_univ K))).aemeasurable
        (measurableSet_Icc.prod hK.measurableSet))
  rw [physicalCylinder_eq g a b hK.measurableSet, hprod,
    lintegral_withDensity_eq_lintegral_mul₀ hd hF.aemeasurable,
    lintegral_prod _ (hd.mul hF.aemeasurable)]
  apply lintegral_congr
  intro t
  rw [riemannianVolumeMeasure_eq_withDensity (g a) (g t),
    restrict_withDensity hK.measurableSet]
  symm
  simpa only [μ, Pi.mul_apply, Function.comp_apply, id_eq] using
    lintegral_withDensity_eq_lintegral_mul (μ.restrict K)
      (f := fun x => ENNReal.ofReal (riemannianVolumeDensity (g a) (g t) x))
      (g := fun x => F (t, x))
      (ENNReal.measurable_ofReal.comp
        (riemannianVolumeDensity_contMDiff (g a) (g t)).continuous.measurable)
      (hF.comp (measurable_const.prodMk measurable_id))

/-- The moving cylinder realizes the physical measure and all local finite-p limits. -/
theorem limitContract
    (g : ℝ → SmoothRiemannianMetric I M) (α : ℝ → DifferentialForm I M 1)
    {a b : ℝ} (hab : a < b) {J : Set ℝ} (hJ : IsOpen J) (hsub : Icc a b ⊆ J)
    (h : JointSmoothOn J g α) (hRic : ∀ t ∈ J, ActualRicciVariation g t) :
    LimitContract g α a b := by
  refine ⟨?_, fun ψ hψ =>
    tendsto_weakFunctional_regularizedNorm g α hab.le hJ hsub h hRic ψ hψ.1⟩
  intro K hK
  have hfin := physicalCylinder_finite g α a b hJ hsub h hK
  refine ⟨hfin, physicalCylinder_lintegral g α a b hJ hsub h hK, ?_⟩
  intro p _hp _hpt
  let μ := physicalCylinder g a b K
  let : IsFiniteMeasure μ := ⟨hfin⟩
  have hu := (physicalNorm_jointContinuousOn J hJ g α h).mono
    (prod_mono hsub (subset_univ K))
  have hum := physicalCylinder_aestronglyMeasurable g a b hK hu
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hu
  have hub : ∀ᵐ z ∂μ, ‖physicalNorm (g z.1) (α z.1) z.2‖ ≤ C := by
    filter_upwards [physicalCylinder_ae_mem g a b hK.measurableSet] with z hz
    exact hC z hz
  have he : ∀ ε : ℝ, 0 < ε →
      MemLp (fun z : ℝ × M => physicalNorm (g z.1) (α z.1) z.2 -
        regularizedNorm (g z.1) (α z.1) ε z.2) p μ ∧
      eLpNorm (fun z : ℝ × M => physicalNorm (g z.1) (α z.1) z.2 -
        regularizedNorm (g z.1) (α z.1) ε z.2) p μ ≤
          ENNReal.ofReal ε * μ univ ^ (1 / p.toReal) := by
    intro ε hε
    have hv := (regularizedNorm_jointContMDiffOn J hJ g α h hε).continuousOn.mono
      (prod_mono hsub (subset_univ K))
    have hm := physicalCylinder_aestronglyMeasurable g a b hK (hu.sub hv)
    have hb : ∀ᵐ z ∂μ, ‖physicalNorm (g z.1) (α z.1) z.2 -
        regularizedNorm (g z.1) (α z.1) ε z.2‖ ≤ ε := by
      apply ae_of_all
      intro z
      have hh := (regularizedNorm_bounds (g z.1) (α z.1) hε z.2).2.2
      simpa only [Real.norm_eq_abs, abs_of_nonneg hh.1, physicalNorm] using hh.2
    refine ⟨MemLp.of_bound hm ε hb, ?_⟩
    simpa only [μ, one_div, mul_comm] using eLpNorm_le_of_ae_bound (p := p)
      (f := fun z : ℝ × M => physicalNorm (g z.1) (α z.1) z.2 -
        regularizedNorm (g z.1) (α z.1) ε z.2) hm hb
  refine ⟨MemLp.of_bound hum C hub, he, ?_⟩
  have hc : μ univ ^ (1 / p.toReal) ≠ (∞ : ℝ≥0∞) :=
    ENNReal.rpow_ne_top_of_nonneg (div_nonneg zero_le_one ENNReal.toReal_nonneg) hfin.ne
  have ho : Tendsto ENNReal.ofReal (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds
  have hl : Tendsto (fun ε : ℝ => ENNReal.ofReal ε * μ univ ^ (1 / p.toReal))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const ho (Or.inr hc)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (Filter.Eventually.of_forall fun _ => bot_le)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (he ε hε).2

omit [SigmaCompactSpace M] in
/-- The original covariant energy is continuous on the actual heat-flow cylinder. -/
private lemma connectionEnergy_jointContinuousOn
    (g : ℝ → SmoothRiemannianMetric I M) (α : ℝ → DifferentialForm I M 1)
    {J : Set ℝ} (hJ : IsOpen J) (h : JointSmoothOn J g α)
    (hRic : ∀ t ∈ J, ActualRicciVariation g t)
    (hheat : ∀ t ∈ J, SolvesCovectorHeatAt g α t) :
    ContinuousOn (fun p : ℝ × M => connectionEnergy (g p.1) (α p.1) p.2) (J ×ˢ univ) := by
  let q : ℝ → C^∞⟮I, M; ℝ⟯ := fun t => ⟨normSq (g t) (α t), normSq_contMDiff _ _⟩
  have hq := normSq_jointContMDiffOn J hJ g α h
  have hl := laplacian_jointContinuousOn g α hJ h q hq
  have ht := (timeDerivative_jointContMDiffOn (I := I)
    (f := fun t x => normSq (g t) (α t) x) hJ hq).continuousOn
  apply ((hl.sub ht).div_const 2).congr
  intro p hp
  obtain ⟨v, hv, hd⟩ := normEvolution g α p.1 (hRic _ hp.1) (hheat _ hp.1)
  have he : v = q p.1 := by ext x; exact hv x
  have hd' := (hd p.2).deriv
  rw [he] at hd'
  dsimp only [Pi.sub_apply] at *
  linarith

omit [SigmaCompactSpace M] in
private def squaredNormGradient (g : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M 1) : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  ⟨gradFun g (normSq g α), gradFun_contMDiff_total_section g (normSq_contMDiff g α)⟩

omit [SigmaCompactSpace M] in
private lemma normGradient_measurable_pair (g : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M 1) (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    Measurable (fun x => g.inner x (normGradient g α x) (Y x)) := by
  have hc := ((measurable_const (a := (2 : ℝ))).mul
    (normSq_contMDiff g α).continuous.measurable.sqrt).inv
  have hg := (contMDiff_g_inner_of_smooth_sections g
    (squaredNormGradient g α) Y).continuous.measurable
  convert hc.mul hg using 1
  ext x
  simp [normGradient, physicalNorm, map_smul, squaredNormGradient]

omit [SigmaCompactSpace M] in
private lemma normGradient_measurable_length (g : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M 1) :
    Measurable (fun x => Real.sqrt (g.inner x (normGradient g α x) (normGradient g α x))) := by
  have hc := ((measurable_const (a := (2 : ℝ))).mul
    (normSq_contMDiff g α).continuous.measurable.sqrt).inv.abs
  have hg := (contMDiff_g_inner_of_smooth_sections g (squaredNormGradient g α)
    (squaredNormGradient g α)).continuous.measurable.sqrt
  convert hc.mul hg using 1
  funext x
  change Real.sqrt (g.inner x ((2 * Real.sqrt (normSq g α x))⁻¹ • gradFun g (normSq g α) x)
    ((2 * Real.sqrt (normSq g α x))⁻¹ • gradFun g (normSq g α) x)) = _
  exact Geometry.Riemannian.sqrt_inner_smul g x _ _

omit [SigmaCompactSpace M] in
private lemma gradientError_measurable (g : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M 1) {ε : ℝ} (he : 0 < ε) :
    Measurable (fun x => Real.sqrt (g.inner x
      (gradFun g (regularizedNorm g α ε) x - normGradient g α x)
      (gradFun g (regularizedNorm g α ε) x - normGradient g α x))) := by
  have hq := (normSq_contMDiff g α).continuous.measurable
  have hc := (((measurable_const (a := (2 : ℝ))).mul (hq.add_const (ε ^ 2)).sqrt).inv.sub
    ((measurable_const (a := (2 : ℝ))).mul hq.sqrt).inv).abs
  have hg := (contMDiff_g_inner_of_smooth_sections g (squaredNormGradient g α)
    (squaredNormGradient g α)).continuous.measurable.sqrt
  convert hc.mul hg using 1
  funext x
  change Real.sqrt (g.inner x
    (gradFun g (regularizedNorm g α ε) x - (2 * Real.sqrt (normSq g α x))⁻¹ •
      gradFun g (normSq g α) x)
    (gradFun g (regularizedNorm g α ε) x - (2 * Real.sqrt (normSq g α x))⁻¹ •
      gradFun g (normSq g α) x)) = _
  rw [grad_regularizedNorm g α he, ← sub_smul, Geometry.Riemannian.sqrt_inner_smul]
  rfl

omit [SigmaCompactSpace M] [I.Boundaryless] in
private lemma gradientError_bound (g : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M 1) {ε : ℝ} (he : 0 < ε) (x : M) :
    Real.sqrt (g.inner x
      (gradFun g (regularizedNorm g α ε) x - normGradient g α x)
      (gradFun g (regularizedNorm g α ε) x - normGradient g α x)) ≤
      Real.sqrt (connectionEnergy g α x) := by
  by_cases hz : normSq g α x = 0
  · rw [grad_regularizedNorm g α he, grad_normSq_eq_zero g α x hz]
    simp [normGradient, physicalNorm, hz, Real.sqrt_nonneg]
  have hq : 0 < normSq g α x := lt_of_le_of_ne (normSq_nonneg _ _ _) (Ne.symm hz)
  have hc : (2 * Real.sqrt (normSq g α x + ε ^ 2))⁻¹ ≤
      (2 * Real.sqrt (normSq g α x))⁻¹ := by
    rw [← one_div, ← one_div]
    apply one_div_le_one_div_of_le
    · positivity
    · exact mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))) (by norm_num)
  have hn : 0 ≤ (2 * Real.sqrt (normSq g α x + ε ^ 2))⁻¹ := by positivity
  have h0 : 0 ≤ (2 * Real.sqrt (normSq g α x))⁻¹ := by positivity
  calc
    _ ≤ Real.sqrt (g.inner x (normGradient g α x) (normGradient g α x)) := by
      rw [grad_regularizedNorm g α he]
      simp only [normGradient, physicalNorm, ← sub_smul, Geometry.Riemannian.sqrt_inner_smul]
      rw [abs_of_nonpos (sub_nonpos.mpr hc), abs_of_nonneg h0]
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      linarith
    _ ≤ _ := Real.sqrt_le_sqrt (normGradient_bound g α x)

omit [SigmaCompactSpace M] [I.Boundaryless] in
private lemma gradientError_tendsto (g : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M 1) (x : M) :
    Tendsto (fun ε : ℝ => Real.sqrt (g.inner x
      (gradFun g (regularizedNorm g α ε) x - normGradient g α x)
      (gradFun g (regularizedNorm g α ε) x - normGradient g α x)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hd := (tendsto_grad_regularizedNorm g α x).sub_const (normGradient g α x)
  have hi := (g.inner x).continuous₂.tendsto
    (normGradient g α x - normGradient g α x, normGradient g α x - normGradient g α x)
  have hi := hi.comp (hd.prodMk_nhds hd)
  convert hi.sqrt using 1 <;> simp only [Function.comp_apply,
    Function.uncurry_apply_pair, sub_self, map_zero, Real.sqrt_zero]
  rfl


private lemma eLpNorm_tendsto_zero_of_bounded
    {A : Type*} [MeasurableSpace A] {μ : Measure A} [IsFiniteMeasure μ]
    {F : ℝ → A → ℝ} {p : ℝ≥0∞} (hp : p ≠ 0) (hpt : p ≠ (∞ : ℝ≥0∞))
    (C : ℝ) (hF : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (F ε) μ)
    (hb : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ x ∂μ, ‖F ε x‖ ≤ C)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun ε => F ε x) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun ε => eLpNorm (F ε) p μ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hp' : 0 < p.toReal := ENNReal.toReal_pos hp hpt
  have hi : Tendsto (fun ε => ∫⁻ x, ‖F ε x‖ₑ ^ p.toReal ∂μ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hd := tendsto_lintegral_filter_of_dominated_convergence'
      (μ := μ) (l := 𝓝[>] (0 : ℝ))
      (F := fun ε x => ‖F ε x‖ₑ ^ p.toReal) (f := fun _ => (0 : ℝ≥0∞))
      (fun _ => ENNReal.ofReal C ^ p.toReal) ?_ ?_ ?_ ?_
    · simpa only [lintegral_zero] using hd
    · filter_upwards [hF] with ε he
      exact he.enorm.pow_const _
    · filter_upwards [hb] with ε he
      filter_upwards [he] with x hx
      apply ENNReal.rpow_le_rpow _ hp'.le
      simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal hx
    · rw [lintegral_const]
      exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp'.le ENNReal.ofReal_ne_top)
        (measure_ne_top _ _)
    · filter_upwards [hl] with x hx
      simpa only [enorm_zero, ENNReal.zero_rpow_of_pos hp'] using hx.enorm.ennrpow_const p.toReal
  have hh := hi.ennrpow_const (1 / p.toReal)
  have ht : Tendsto (fun ε => (∫⁻ x, ‖F ε x‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp')] using hh
  apply ht.congr'
  filter_upwards [hF] with ε he
  exact (eLpNorm_eq_lintegral_rpow_enorm_toReal hp hpt he).symm

omit [SigmaCompactSpace M] in
private lemma connectionEnergy_continuous
    (g : ℝ → SmoothRiemannianMetric I M) (α : ℝ → DifferentialForm I M 1)
    {J : Set ℝ} (hJ : IsOpen J) (h : JointSmoothOn J g α)
    (hRic : ∀ t ∈ J, ActualRicciVariation g t)
    (hheat : ∀ t ∈ J, SolvesCovectorHeatAt g α t) {t : ℝ} (ht : t ∈ J) :
    Continuous (connectionEnergy (g t) (α t)) := by
  have hh := (connectionEnergy_jointContinuousOn g α hJ h hRic hheat).comp
    (continuous_const.prodMk continuous_id).continuousOn
    (show MapsTo (fun x : M => (t, x)) univ (J ×ˢ univ) from fun _ _ => ⟨ht, mem_univ _⟩)
  exact continuousOn_univ.mp hh

private lemma spatial_memLp_limits
    (g : ℝ → SmoothRiemannianMetric I M) (α : ℝ → DifferentialForm I M 1)
    {J : Set ℝ} (hJ : IsOpen J) (h : JointSmoothOn J g α)
    (hRic : ∀ t ∈ J, ActualRicciVariation g t)
    (hheat : ∀ t ∈ J, SolvesCovectorHeatAt g α t) {t : ℝ} (ht : t ∈ J)
    {K : Set M} (hK : IsCompact K) {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ (∞ : ℝ≥0∞)) :
    MemLp (physicalNorm (g t) (α t)) p ((riemannianVolumeMeasure I M (g t)).restrict K) ∧
    MemLp (fun x => Real.sqrt ((g t).inner x (normGradient (g t) (α t) x)
      (normGradient (g t) (α t) x))) p ((riemannianVolumeMeasure I M (g t)).restrict K) ∧
    (∀ ε : ℝ, 0 < ε → MemLp (fun x => Real.sqrt ((g t).inner x
      (gradFun (g t) (regularizedNorm (g t) (α t) ε) x - normGradient (g t) (α t) x)
      (gradFun (g t) (regularizedNorm (g t) (α t) ε) x - normGradient (g t) (α t) x)))
      p ((riemannianVolumeMeasure I M (g t)).restrict K)) ∧
    Tendsto (fun ε : ℝ => eLpNorm (fun x => Real.sqrt ((g t).inner x
      (gradFun (g t) (regularizedNorm (g t) (α t) ε) x - normGradient (g t) (α t) x)
      (gradFun (g t) (regularizedNorm (g t) (α t) ε) x - normGradient (g t) (α t) x)))
      p ((riemannianVolumeMeasure I M (g t)).restrict K)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let μ := (riemannianVolumeMeasure I M (g t)).restrict K
  let : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure I M (g t)) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts (g t)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hK.measure_ne_top
  have hu : Continuous (physicalNorm (g t) (α t)) := (normSq_contMDiff _ _).continuous.sqrt
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hu.continuousOn
  have hE := (connectionEnergy_continuous g α hJ h hRic hheat ht).sqrt
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn hE.continuousOn
  have hEb : ∀ᵐ x ∂μ, Real.sqrt (connectionEnergy (g t) (α t) x) ≤ D := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact (le_abs_self _).trans (hD x hx)
  have hGb : ∀ᵐ x ∂μ, ‖Real.sqrt ((g t).inner x (normGradient (g t) (α t) x)
      (normGradient (g t) (α t) x))‖ ≤ D := by
    filter_upwards [hEb] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (Real.sqrt_le_sqrt (normGradient_bound _ _ x)).trans hx
  have hDb : ∀ ε : ℝ, 0 < ε → ∀ᵐ x ∂μ, ‖Real.sqrt ((g t).inner x
      (gradFun (g t) (regularizedNorm (g t) (α t) ε) x - normGradient (g t) (α t) x)
      (gradFun (g t) (regularizedNorm (g t) (α t) ε) x - normGradient (g t) (α t) x))‖ ≤ D := by
    intro ε hε
    filter_upwards [hEb] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (gradientError_bound _ _ hε x).trans hx
  refine ⟨MemLp.of_bound hu.aestronglyMeasurable C ?_,
    MemLp.of_bound (normGradient_measurable_length _ _).aestronglyMeasurable D hGb,
    fun ε hε => MemLp.of_bound (gradientError_measurable _ _ hε).aestronglyMeasurable D (hDb ε hε),
    ?_⟩
  · filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact hC x hx
  · apply eLpNorm_tendsto_zero_of_bounded (lt_of_lt_of_le zero_lt_one hp).ne' hpt D
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (gradientError_measurable _ _ hε).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact hDb ε hε
    · exact ae_of_all _ (fun x => gradientError_tendsto _ _ x)


open Integral.DivergenceTheorem in
private lemma normGradient_hasWeak
    (g : ℝ → SmoothRiemannianMetric I M) (α : ℝ → DifferentialForm I M 1)
    {J : Set ℝ} (hJ : IsOpen J) (h : JointSmoothOn J g α)
    (hRic : ∀ t ∈ J, ActualRicciVariation g t)
    (hheat : ∀ t ∈ J, SolvesCovectorHeatAt g α t) {t : ℝ} (ht : t ∈ J) :
    IntrinsicLp.HasWeakRiemannianGradLp (g t) (physicalNorm (g t) (α t))
      (fun x => (normGradient (g t) (α t) x : E)) := by
  refine ⟨fun Y => (normGradient_measurable_pair _ _ Y).aestronglyMeasurable, ?_⟩
  intro X hX
  let μ := riemannianVolumeMeasure I M (g t)
  let K := tsupport (fun x : M => (X x : E))
  have hK : IsCompact K := hX
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (g t)
  let : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_ne_top
  have hXzero : ∀ x ∉ K, X x = 0 := by
    intro x hx
    by_contra hn
    exact hx (subset_tsupport _ hn)
  have hpair : ∀ V : ∀ x, TangentSpace I x,
      (∫ x in K, (g t).inner x (V x) (X x) ∂μ) = ∫ x, (g t).inner x (V x) (X x) ∂μ := by
    intro V
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [hXzero x hx, map_zero]
  have hdivzero : ∀ x ∉ K, divergenceG (g t) X x = 0 := by
    intro x hx
    by_contra hn
    exact hx (Integral.DivergenceTheorem.support_divergence_g_subset (g t) X hn)
  have hright : ∀ f : M → ℝ,
      (∫ x in K, f x * divergenceG (g t) X x ∂μ) =
        ∫ x, f x * divergenceG (g t) X x ∂μ := by
    intro f
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [hdivzero x hx, mul_zero]
  have hE := (connectionEnergy_continuous g α hJ h hRic hheat ht).sqrt
  have hXlen := (contMDiff_g_inner_of_smooth_sections (g t) X X).continuous.sqrt
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn
    ((continuous_const.mul hE).mul hXlen).continuousOn
  have hleft : Tendsto (fun ε : ℝ => ∫ x in K,
      (g t).inner x (gradFun (g t) (regularizedNorm (g t) (α t) ε) x) (X x) ∂μ)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x in K, (g t).inner x (normGradient (g t) (α t) x) (X x) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => D)
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (contMDiff_g_inner_of_smooth_sections (g t)
        (gradG (g t) (regularizedSlice (g t) (α t) ε hε)) X).continuous.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      have hv : Real.sqrt ((g t).inner x
          (gradFun (g t) (regularizedNorm (g t) (α t) ε) x)
          (gradFun (g t) (regularizedNorm (g t) (α t) ε) x)) ≤
          2 * Real.sqrt (connectionEnergy (g t) (α t) x) := by
        have hh := Geometry.Riemannian.sqrt_inner_add_le (g t) x
          (gradFun (g t) (regularizedNorm (g t) (α t) ε) x - normGradient (g t) (α t) x)
          (normGradient (g t) (α t) x)
        rw [sub_add_cancel] at hh
        have he := gradientError_bound (g t) (α t) hε x
        have hg := Real.sqrt_le_sqrt (normGradient_bound (g t) (α t) x)
        linarith
      calc
        _ ≤ Real.sqrt ((g t).inner x
            (gradFun (g t) (regularizedNorm (g t) (α t) ε) x)
            (gradFun (g t) (regularizedNorm (g t) (α t) ε) x)) *
              Real.sqrt ((g t).inner x (X x) (X x)) :=
          Geometry.Riemannian.abs_inner_le_sqrt_mul_sqrt (g t) x _ _
        _ ≤ (2 * Real.sqrt (connectionEnergy (g t) (α t) x)) *
            Real.sqrt ((g t).inner x (X x) (X x)) :=
          mul_le_mul_of_nonneg_right hv (Real.sqrt_nonneg _)
        _ ≤ D := (le_abs_self _).trans (hD x hx)
    · exact integrable_const D
    · apply ae_of_all
      intro x
      exact (((g t).inner x).flip (X x)).continuous.continuousAt.tendsto.comp
        (tendsto_grad_regularizedNorm (g t) (α t) x)
  have hu : Continuous (physicalNorm (g t) (α t)) := (normSq_contMDiff _ _).continuous.sqrt
  have hd : Continuous (divergenceG (g t) X) := (divergence_g_contMDiff (g t) X).continuous
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hu.mul hd.abs).continuousOn
  have hr : Tendsto (fun ε : ℝ => ∫ x in K,
      regularizedNorm (g t) (α t) ε x * divergenceG (g t) X x ∂μ)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ x in K,
        physicalNorm (g t) (α t) x * divergenceG (g t) X x ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact ((regularizedSlice (g t) (α t) ε hε).contMDiff.continuous.mul hd).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      have hh := regularizedNorm_bounds (g t) (α t) hε x
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hh.1]
      exact (mul_le_mul_of_nonneg_right hh.2.1 (abs_nonneg _)).trans
        ((le_abs_self _).trans (hC x hx))
    · exact integrable_const C
    · apply ae_of_all
      intro x
      exact (tendsto_regularizedNorm (g t) (α t) x).mul_const _
  simp_rw [hpair] at hleft
  simp_rw [hright] at hr
  apply tendsto_nhds_unique hleft
  apply hr.neg.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  symm
  have hibp := integral_tangentSectionAction_eq_neg_integral_smul_divergence
    (g t) (regularizedSlice (g t) (α t) ε hε).contMDiff X hX
  convert hibp using 1
  · apply integral_congr_ae
    apply ae_of_all
    intro x
    rw [tangentSectionAction_eq_inner_grad_g (g t) (regularizedSlice (g t) (α t) ε hε) X x]
    exact (g t).symm x _ _
  · rfl

/-- The totalized norm gradient is weak and satisfies Kato and local finite-p convergence. -/
theorem spatialContract
    (g : ℝ → SmoothRiemannianMetric I M) (α : ℝ → DifferentialForm I M 1)
    {a b : ℝ} {J : Set ℝ} (hJ : IsOpen J) (hsub : Icc a b ⊆ J)
    (h : JointSmoothOn J g α) (hRic : ∀ t ∈ J, ActualRicciVariation g t)
    (hheat : ∀ t ∈ J, SolvesCovectorHeatAt g α t) : SpatialContract g α a b := by
  intro t ht
  refine ⟨normGradient_hasWeak g α hJ h hRic hheat (hsub ht),
    normGradient_eq_zero (g t) (α t), normGradient_bound (g t) (α t), ?_⟩
  intro K hK p hp hpt
  exact spatial_memLp_limits g α hJ h hRic hheat (hsub ht) hK hp hpt

/-- All physical norm, testing, regularization and gradient conclusions for the same flow. -/
theorem conclusions
    (g : ℝ → SmoothRiemannianMetric I M) (α : ℝ → DifferentialForm I M 1)
    {a b : ℝ} (hab : a < b) {J : Set ℝ} (hJ : IsOpen J) (hsub : Icc a b ⊆ J)
    (h : JointSmoothOn J g α) (hRic : ∀ t ∈ J, ActualRicciVariation g t)
    (hheat : ∀ t ∈ J, SolvesCovectorHeatAt g α t) : Conclusions g α a b :=
  ⟨weakContract g α hab hJ hsub h hRic hheat,
    prelimitContract g α hab hJ hsub h hRic hheat,
    limitContract g α hab hJ hsub h hRic,
    spatialContract g α hJ hsub h hRic hheat⟩


end DifferentialGeometry.Analysis.Sobolev.CovectorWeakNorm

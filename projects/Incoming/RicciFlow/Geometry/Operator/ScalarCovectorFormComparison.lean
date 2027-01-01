/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.PhysicalMinimalHodgeForm
import RicciFlow.Geometry.Operator.CovectorRegularizedNorm
import RicciFlow.Analysis.Sobolev.ScalarMinimalForm
import RicciFlow.Analysis.Sobolev.ScalarGlobalGradientEnergy
import RicciFlow.Analysis.Sobolev.ScalarH1NormalContraction
import RicciFlow.Analysis.Sobolev.CovectorWeakNormSubsolution
import DifferentialGeometry.Analysis.Spectral.Tensor.Variational.CotangentCovariantDerivative
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.L2

/-! # Physical scalar and covector minimal-form comparison

The original compact Hodge core, physical Riemannian volume and scalar H¹
completion are kept fixed. The Ricci lower bound appears as an explicit shift.
-/
noncomputable section
open Bundle Filter Manifold MeasureTheory Set
open scoped BigOperators ContDiff ENNReal Manifold Topology InnerProductSpace RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Geometry.Riemannian.Forms
open DifferentialGeometry.Geometry.Riemannian.Forms.Minimal
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorMetric
open DifferentialGeometry.Analysis.Sobolev
namespace DifferentialGeometry.Geometry.Riemannian.Forms.ScalarComparison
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

/-- Select the actual existing public Hodge witness, not its private implementation name. -/
def baseCore (g : SmoothRiemannianMetric I M) : CoreMaps g :=
  Classical.choose (physicalMinimalHodgeForm g).2
/-- The existing minimal Hodge graph domain at the canonical physical core map. -/
abbrev HodgeDomain (g : SmoothRiemannianMetric I M) := graphDomain (baseCore g)
/-- The existing scalar H¹ completion of the compact smooth core. -/
abbrev ScalarDomain (g : SmoothRiemannianMetric I M) := TensorH1Compl g 0 0
/-- The physical real scalar L² space for the native Riemannian volume. -/
abbrev ScalarL2 (g : SmoothRiemannianMetric I M) := Lp ℝ 2 (riemannianVolumeMeasure I M g)

/-- The actual pointwise norm of a smooth one-form. -/
def coreNorm (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M 1) : M → ℝ :=
  fun x => Real.sqrt (normSq g α x)

/-- The canonical inclusion of a compact smooth scalar in its H¹ completion. -/
def scalarLift (g : SmoothRiemannianMetric I M)
    (f : compactScalars (I := I) (M := M)) : ScalarDomain g :=
  smoothToTensorH1Compl g 0 0 ⟨SmoothCcTensor.ofScalar g f.val f.val.contMDiff f.property⟩

/-- The physical Levi-Civita covariant-gradient pairing in an orthonormal frame. -/
def connectionPair (g : SmoothRiemannianMetric I M)
    (α β : DifferentialForm I M 1) (x : M) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ E), covectorPair g x
    ((cotangentCov (LeviCivita g)).toFun (asCovector α) x (smoothOrthoFrame g x i x))
    ((cotangentCov (LeviCivita g)).toFun (asCovector β) x (smoothOrthoFrame g x i x))

/-- The actual Ricci pairing of the metric-sharp smooth one-forms. -/
def ricciPair (g : SmoothRiemannianMetric I M)
    (α β : DifferentialForm I M 1) (x : M) : ℝ :=
  ricciTensor g x (metricSharp g x (asCovector α x).toLinearMap)
    (metricSharp g x (asCovector β x).toLinearMap)

/-- A pointwise lower bound for the actual Ricci tensor with explicit shift κ. -/
def RicciLower (g : SmoothRiemannianMetric I M) (κ : ℝ) : Prop :=
  ∀ (x : M) (v : TangentSpace I x), -κ * g.inner x v v ≤ ricciTensor g x v v

/-- All physical terms are integrable before the exact fixed-metric identity. -/
def CoreWeitzenbock (g : SmoothRiemannianMetric I M) : Prop :=
  let μ := riemannianVolumeMeasure I M g
  (CoreMapIdentities (baseCore g) ∧ NativeClosability (baseCore g) ∧
    ClosedFormContract (baseCore g) ∧ NativeGreen (baseCore g)) ∧
  (∀ B : CoreMaps g, CoreMapIdentities B → B = baseCore g) ∧
  ∀ α β : compactForms (I := I) (M := M) 1,
    Integrable (derivativePair g α.val β.val) μ ∧
    Integrable (connectionPair g α.val β.val) μ ∧
    Integrable (ricciPair g α.val β.val) μ ∧
    coreEnergy g α.val β.val =
      (∫ x, connectionPair g α.val β.val x ∂μ) + ∫ x, ricciPair g α.val β.val x ∂μ

/-- The actual fibre norm, characterized on the dense physical compact core.
Its output is a scalar L² class, never a global pointwise value of a completion. -/
def PhysicalNorm (g : SmoothRiemannianMetric I M)
    (N : CovectorL2 g → ScalarL2 g) : Prop :=
  let μ := riemannianVolumeMeasure I M g
  LipschitzWith 1 N ∧ N 0 = 0 ∧
  (∀ u, ‖N u‖ = ‖u‖ ∧ ∀ᵐ x ∂μ, 0 ≤ N u x) ∧
  (∀ (c : ℝ) u, N (c • u) = |c| • N u) ∧
  (∀ u v, ∀ᵐ x ∂μ, |N u x - N v x| ≤ N (u - v) x) ∧
  (∀ α : compactForms (I := I) (M := M) 1,
    ∃ hα : MemLp (coreNorm g α.val) 2 μ,
      N (oneL2 (baseCore g) α) = hα.toLp (coreNorm g α.val)) ∧
  ∀ u v, Integrable (fun x => N u x * N v x) μ ∧
    ⟪u, v⟫_ℝ ≤ ∫ x, N u x * N v x ∂μ

/-- Norm lifting in the SAME minimal scalar domain, with real approximants and
pointwise Kato on the smooth covector core. Continuity is not H¹ Lipschitzness. -/
def FormNorm (g : SmoothRiemannianMetric I M) (κ : ℝ)
    (N : CovectorL2 g → ScalarL2 g) (ν : HodgeDomain g → ScalarDomain g) : Prop :=
  let μ := riemannianVolumeMeasure I M g
  let B := baseCore g
  Continuous ν ∧ ν 0 = 0 ∧
  (∀ u, scalarH1ToL2 g (ν u) = N (realize B u) ∧
    scalarMinimalEnergy g (ν u) (ν u) ≤ energy B u u + κ * ‖realize B u‖ ^ 2 ∧
    ‖ν u‖ ^ 2 ≤ (1 + κ) * ‖u‖ ^ 2 ∧
    Integrable (fun x => g.inner x (scalarGlobalGradient g (ν u) x)
      (scalarGlobalGradient g (ν u) x)) μ ∧
    (∫ x, g.inner x (scalarGlobalGradient g (ν u) x)
      (scalarGlobalGradient g (ν u) x) ∂μ) = scalarMinimalEnergy g (ν u) (ν u) ∧
    ∃ (α : ℕ → compactForms (I := I) (M := M) 1)
      (f : ℕ → compactScalars (I := I) (M := M)),
      Tendsto (fun n => coreInclusion B (α n)) atTop (𝓝 u) ∧
      Tendsto (fun n => scalarLift g (f n)) atTop (𝓝 (ν u))) ∧
  (∀ α : compactForms (I := I) (M := M) 1,
    (∀ᵐ x ∂μ, g.inner x
      (scalarGlobalGradient g (ν (coreInclusion B α)) x)
      (scalarGlobalGradient g (ν (coreInclusion B α)) x) ≤ connectionEnergy g α.val x) ∧
    ∃ f : ℕ → compactScalars (I := I) (M := M),
      (∀ n x, (f n).val x = regularizedNorm g α.val ((n + 1 : ℕ) : ℝ)⁻¹ x) ∧
      Tendsto (fun n => scalarLift g (f n)) atTop (𝓝 (ν (coreInclusion B α)))) ∧
  ∀ ν' : HodgeDomain g → ScalarDomain g,
    (∀ u, scalarH1ToL2 g (ν' u) = N (realize B u)) → ν' = ν

/-- Alignment is the exact radial characterization inside the original Hilbert
completion; the norm map has already been fixed by actual physical core values. -/
def Aligned (g : SmoothRiemannianMetric I M)
    (N : CovectorL2 g → ScalarL2 g) (u w : CovectorL2 g) (f : ScalarL2 g) : Prop :=
  N w = f ∧ ⟪u, w⟫_ℝ = ⟪N u, f⟫_ℝ

/-- Generalized ideal tests and the coefficient-one shifted form inequality.
No radial section, domain membership or comparison is supplied as a premise. -/
def IdealTests (g : SmoothRiemannianMetric I M) (κ : ℝ)
    (N : CovectorL2 g → ScalarL2 g) (ν : HodgeDomain g → ScalarDomain g) : Prop :=
  let μ := riemannianVolumeMeasure I M g
  let B := baseCore g
  ∀ (u : HodgeDomain g) (b : ScalarDomain g),
    (∀ᵐ x ∂μ, 0 ≤ scalarH1ToL2 g b x ∧ scalarH1ToL2 g b x ≤ N (realize B u) x) →
    ∃! w : HodgeDomain g,
      Aligned g N (realize B u) (realize B w) (scalarH1ToL2 g b) ∧
      scalarMinimalEnergy g (ν u) b ≤ energy B u w +
        κ * ⟪N (realize B u), scalarH1ToL2 g b⟫_ℝ

/-- The four actual producers, including uniqueness of the physical norm map.
κ is an explicit geometric input only after the metric's norm map is produced. -/
def WholeContract (g : SmoothRiemannianMetric I M) : Prop :=
  CoreWeitzenbock g ∧
  ∃ N : CovectorL2 g → ScalarL2 g,
    PhysicalNorm g N ∧ (∀ N', PhysicalNorm g N' → N' = N) ∧
    ∀ κ : ℝ, 0 ≤ κ → RicciLower g κ →
      ∃ ν : HodgeDomain g → ScalarDomain g,
        FormNorm g κ N ν ∧ IdealTests g κ N ν

/-- Complete original geometry with independent model, chart and manifold universes. -/
def GeometricFamily : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (H : Type uH) [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type uM) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M), WholeContract g

/-- The chosen core carries every actual closed-form dictionary from its producer. -/
theorem baseCore_spec (g : SmoothRiemannianMetric I M) :
    CoreMapIdentities (baseCore g) ∧ NativeClosability (baseCore g) ∧
      ClosedFormContract (baseCore g) ∧ NativeGreen (baseCore g) :=
  Classical.choose_spec (physicalMinimalHodgeForm g).2

omit [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
omit [FiniteDimensional ℝ E] in
private lemma asCovector_eq_zero_of_form_zero (α : DifferentialForm I M 1)
    (x : M) (h : α x = 0) : asCovector α x = 0 := by
  ext v
  change α x (fun _ => v) = 0
  rw [h]
  rfl

omit [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
/-- Smooth covector pairing is a genuine scalar on the original manifold. -/
theorem contMDiff_covectorPair (g : SmoothRiemannianMetric I M)
    (α β : DifferentialForm I M 1) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x => covectorPair g x (asCovector α x) (asCovector β x)) :=
  cotangentCov_pairing_contMDiff (asCovector_contMDiff α) (raiseForm g β).contMDiff

omit [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
/-- A compact one-form gives compact support for every physical scalar pairing. -/
theorem hasCompactSupport_covectorPair (g : SmoothRiemannianMetric I M)
    (α : compactForms (I := I) (M := M) 1) (β : DifferentialForm I M 1) :
    HasCompactSupport (fun x => covectorPair g x (asCovector α.val x) (asCovector β x)) := by
  apply HasCompactSupport.of_support_subset_isCompact α.property
  intro x hx
  apply subset_closure
  intro hz
  apply hx
  simp only [covectorPair, asCovector_eq_zero_of_form_zero α.val x hz,
    zero_apply]

omit [I.Boundaryless] [BoundarylessManifold I M] in
/-- All compact physical one-form pairings are integrable before Green's identity. -/
theorem integrable_covectorPair (g : SmoothRiemannianMetric I M)
    (α : compactForms (I := I) (M := M) 1) (β : DifferentialForm I M 1) :
    Integrable (fun x => covectorPair g x (asCovector α.val x) (asCovector β x))
      (riemannianVolumeMeasure I M g) :=
  Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
    (contMDiff_covectorPair g α.val β).continuous (hasCompactSupport_covectorPair g α β)

omit [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
/-- The nonsmooth fibre norm is continuous and retains the actual compact support. -/
theorem coreNorm_continuous_compact (g : SmoothRiemannianMetric I M)
    (α : compactForms (I := I) (M := M) 1) :
    Continuous (coreNorm g α.val) ∧ HasCompactSupport (coreNorm g α.val) := by
  refine ⟨(contMDiff_covectorPair g α.val α.val).continuous.sqrt, ?_⟩
  apply HasCompactSupport.of_support_subset_isCompact α.property
  intro x hx
  apply subset_closure
  intro hz
  apply hx
  simp only [coreNorm, normSq, covectorPair, asCovector_eq_zero_of_form_zero α.val x hz,
    zero_apply, Real.sqrt_zero]

omit [I.Boundaryless] [BoundarylessManifold I M] in
/-- The actual compact one-form norm belongs to physical L² without a finite-volume premise. -/
theorem coreNorm_memLp (g : SmoothRiemannianMetric I M)
    (α : compactForms (I := I) (M := M) 1) :
    MemLp (coreNorm g α.val) 2 (riemannianVolumeMeasure I M g) := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g
  exact (coreNorm_continuous_compact g α).1.memLp_of_hasCompactSupport
    (coreNorm_continuous_compact g α).2

omit [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
/-- The scalar square is exactly the physical covector square at every point. -/
theorem coreNorm_sq (g : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M 1) (x : M) : coreNorm g α x ^ 2 = normSq g α x :=
  Real.sq_sqrt (normSq_nonneg g α x)

/-- Compact Hodge energy is the actual derivative pairing and original negative heat pairing. -/
theorem coreEnergy_green (g : SmoothRiemannianMetric I M)
    (α β : compactForms (I := I) (M := M) 1) :
    Integrable (derivativePair g α.val β.val) (riemannianVolumeMeasure I M g) ∧
      Integrable (fun x => covectorPair g x (-(hodgeHeat g α.val x)) (asCovector β.val x))
        (riemannianVolumeMeasure I M g) ∧
      coreEnergy g α.val β.val =
        ∫ x, covectorPair g x (-(hodgeHeat g α.val x)) (asCovector β.val x)
          ∂(riemannianVolumeMeasure I M g) :=
  (physicalMinimalHodgeForm g).1.2 α β


omit [SigmaCompactSpace M] [I.Boundaryless] in
/-- The Ricci correction in the physical Weitzenböck identity is smooth. -/
theorem contMDiff_ricciPair (g : SmoothRiemannianMetric I M)
    (α β : DifferentialForm I M 1) : ContMDiff I 𝓘(ℝ) ∞ (ricciPair g α β) :=
  ricciTensor_pairing_contMDiff g (raiseForm g α).contMDiff (raiseForm g β).contMDiff

omit [I.Boundaryless] in
/-- Compact support in one slot makes the physical Ricci correction integrable. -/
theorem integrable_ricciPair (g : SmoothRiemannianMetric I M)
    (α : compactForms (I := I) (M := M) 1) (β : DifferentialForm I M 1) :
    Integrable (ricciPair g α.val β) (riemannianVolumeMeasure I M g) := by
  apply Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
    (contMDiff_ricciPair g α.val β).continuous
  apply HasCompactSupport.of_support_subset_isCompact α.property
  intro x hx
  apply subset_closure
  intro hz
  apply hx
  simp only [ricciPair, asCovector_eq_zero_of_form_zero α.val x hz,
    ContinuousLinearMap.toLinearMap_zero, metricSharp_def, map_zero, zero_apply]

omit [SigmaCompactSpace M] [I.Boundaryless] in
private lemma covectorPair_ricciAction_pair (g : SmoothRiemannianMetric I M)
    (α β : DifferentialForm I M 1) (x : M) :
    covectorPair g x (ricciAction g α x) (asCovector β x) = ricciPair g α β x := by
  calc
    covectorPair g x (ricciAction g α x) (asCovector β x) =
        g.inner x (raiseForm g α x) (ricciSharp g x (raiseForm g β x)) := by
      change asCovector α x (ricciSharp g x (raiseForm g β x)) = _
      rw [← metricFlat_raiseForm g α]
      rfl
    _ = ricciTensor g x (raiseForm g α x) (raiseForm g β x) :=
      (inner_ricciSharp_right g x (raiseForm g β x) (raiseForm g α x)).trans
        (ricciTensor_symm g x (raiseForm g β x) (raiseForm g α x))
    _ = ricciPair g α β x := rfl

omit [SigmaCompactSpace M] in
/-- The square of the compact physical norm has a compact smooth realization. -/
theorem compact_spatialNormIdentity (g : SmoothRiemannianMetric I M)
    (α : compactForms (I := I) (M := M) 1) :
    ∃ q : compactScalars (I := I) (M := M), (∀ x, q.val x = normSq g α.val x) ∧
      ∀ x, ΔG g q.val x =
        2 * covectorPair g x (asCovector α.val x)
          (connLaplacianOneForm g (asCovector α.val) x) + 2 * connectionEnergy g α.val x := by
  obtain ⟨q, hq, hd⟩ := spatialNormIdentity g α.val
  have hqc : HasCompactSupport (q : M → ℝ) := by
    apply HasCompactSupport.of_support_subset_isCompact α.property
    intro x hx
    apply subset_closure
    intro hz
    apply hx
    rw [hq]
    simp only [normSq, covectorPair, asCovector_eq_zero_of_form_zero α.val x hz, zero_apply]
  exact ⟨⟨q, hqc⟩, hq, hd⟩

omit [BoundarylessManifold I M] in
/-- The actual div-grad integral of a compact smooth scalar is zero. -/
theorem integral_compact_laplacian_eq_zero (g : SmoothRiemannianMetric I M)
    (q : compactScalars (I := I) (M := M)) :
    (∫ x, ΔG g q.val x ∂(riemannianVolumeMeasure I M g)) = 0 :=
  integral_divergence_eq_zero_of_hasCompactSupport g (gradG g q.val)
    (hasCompactSupport_grad_g g q.val q.property)


omit [BoundarylessManifold I M] in
/-- The compact scalar Laplacian is integrable under the actual volume. -/
theorem integrable_compact_laplacian (g : SmoothRiemannianMetric I M)
    (q : compactScalars (I := I) (M := M)) :
    Integrable (fun x => ΔG g q.val x) (riemannianVolumeMeasure I M g) :=
  Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
    (divergence_g_contMDiff g (gradG g q.val)).continuous
    (hasCompactSupport_divergence_g g (hasCompactSupport_grad_g g q.val q.property))

omit [SigmaCompactSpace M] in
private lemma connectionEnergy_eq_heat_ricci_laplacian
    (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M 1)
    (q : C^∞⟮I, M; ℝ⟯)
    (hd : ∀ x, ΔG g q x = 2 * covectorPair g x (asCovector α x)
      (connLaplacianOneForm g (asCovector α) x) + 2 * connectionEnergy g α x) (x : M) :
    connectionEnergy g α x =
      covectorPair g x (-(hodgeHeat g α x)) (asCovector α x) -
        ricciPair g α α x + ΔG g q x / 2 := by
  have hh : covectorPair g x (-(hodgeHeat g α x)) (asCovector α x) =
      ricciPair g α α x -
        covectorPair g x (asCovector α x) (connLaplacianOneForm g (asCovector α) x) := by
    calc
      _ = covectorPair g x (ricciAction g α x) (asCovector α x) -
          covectorPair g x (connLaplacianOneForm g (asCovector α) x) (asCovector α x) := by
        rw [hodgeHeat_eq_roughHeat]
        simp only [roughHeat, covectorPair, neg_sub, sub_apply]
      _ = _ := by
        rw [covectorPair_ricciAction_pair, covectorPair_symm g x
          (connLaplacianOneForm g (asCovector α) x) (asCovector α x)]
  linarith [hd x]

/-- The actual compact covariant energy is integrable, including rank zero. -/
theorem integrable_connectionEnergy (g : SmoothRiemannianMetric I M)
    (α : compactForms (I := I) (M := M) 1) :
    Integrable (connectionEnergy g α.val) (riemannianVolumeMeasure I M g) := by
  obtain ⟨q, _, hd⟩ := compact_spatialNormIdentity g α
  have he : connectionEnergy g α.val = fun x =>
      covectorPair g x (-(hodgeHeat g α.val x)) (asCovector α.val x) -
        ricciPair g α.val α.val x + ΔG g q.val x / 2 :=
    funext (connectionEnergy_eq_heat_ricci_laplacian g α.val q.val hd)
  rw [he]
  exact ((coreEnergy_green g α α).2.1.sub (integrable_ricciPair g α α.val)).add
    ((integrable_compact_laplacian g q).div_const 2)

/-- The diagonal fixed-metric Weitzenböck formula uses the coefficient-one Ricci term. -/
theorem coreEnergy_eq_connection_add_ricci (g : SmoothRiemannianMetric I M)
    (α : compactForms (I := I) (M := M) 1) :
    coreEnergy g α.val α.val =
      (∫ x, connectionEnergy g α.val x ∂(riemannianVolumeMeasure I M g)) +
        ∫ x, ricciPair g α.val α.val x ∂(riemannianVolumeMeasure I M g) := by
  obtain ⟨q, _, hd⟩ := compact_spatialNormIdentity g α
  have hi := coreEnergy_green g α α
  have hei := integral_congr_ae (μ := riemannianVolumeMeasure I M g)
    (Filter.Eventually.of_forall (connectionEnergy_eq_heat_ricci_laplacian g α.val q.val hd))
  have ha := integral_add (hi.2.1.sub (integrable_ricciPair g α α.val))
    ((integrable_compact_laplacian g q).div_const 2)
  simp only [Pi.sub_apply] at ha
  rw [ha, integral_sub hi.2.1 (integrable_ricciPair g α α.val), integral_div,
    integral_compact_laplacian_eq_zero, zero_div, add_zero] at hei
  linarith [hi.2.2]


omit [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
/-- The reverse triangle inequality for the actual physical dual norm. -/
theorem covectorNorm_reverse_triangle (g : SmoothRiemannianMetric I M) (x : M)
    (a b : Covector (I := I) x) :
    |Real.sqrt (covectorPair g x a a) - Real.sqrt (covectorPair g x b b)| ≤
      Real.sqrt (covectorPair g x (a - b) (a - b)) := by
  have ha := covectorPair_self_nonneg g x a
  have hb := covectorPair_self_nonneg g x b
  have hd := covectorPair_self_nonneg g x (a - b)
  have hcs := covectorPair_sq_le g x a b
  have hc : covectorPair g x a b ≤
      Real.sqrt (covectorPair g x a a) * Real.sqrt (covectorPair g x b b) := by
    have hm := mul_nonneg (Real.sqrt_nonneg (covectorPair g x a a))
      (Real.sqrt_nonneg (covectorPair g x b b))
    have hsq : (Real.sqrt (covectorPair g x a a) *
        Real.sqrt (covectorPair g x b b)) ^ 2 = covectorPair g x a a * covectorPair g x b b := by
      rw [mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb]
    nlinarith
  have he : covectorPair g x (a - b) (a - b) =
      covectorPair g x a a - 2 * covectorPair g x a b + covectorPair g x b b := by
    simp_rw [covectorPair_eq_sum]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [sub_apply]
    ring
  have hs : (Real.sqrt (covectorPair g x a a) - Real.sqrt (covectorPair g x b b)) ^ 2 ≤
      covectorPair g x (a - b) (a - b) := by
    rw [he]
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]
  nlinarith [Real.sq_sqrt hd, Real.sqrt_nonneg (covectorPair g x (a - b) (a - b)),
    sq_abs (Real.sqrt (covectorPair g x a a) - Real.sqrt (covectorPair g x b b)),
    abs_nonneg (Real.sqrt (covectorPair g x a a) - Real.sqrt (covectorPair g x b b))]

omit [I.Boundaryless] [BoundarylessManifold I M] in
/-- Scalar L² uses the actual integral of the physical square. -/
theorem scalarL2_norm_sq (g : SmoothRiemannianMetric I M) (f : ScalarL2 g) :
    ‖f‖ ^ 2 = ∫ x, (f x) ^ 2 ∂(riemannianVolumeMeasure I M g) := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- The compact physical norm as an actual scalar L² class. -/
def coreNormL2 (g : SmoothRiemannianMetric I M)
    (α : compactForms (I := I) (M := M) 1) : ScalarL2 g :=
  (coreNorm_memLp g α).toLp (coreNorm g α.val)

omit [I.Boundaryless] [BoundarylessManifold I M] in
/-- The compact norm class represents the literal square root. -/
theorem coreNormL2_ae (g : SmoothRiemannianMetric I M)
    (α : compactForms (I := I) (M := M) 1) :
    coreNormL2 g α =ᵐ[riemannianVolumeMeasure I M g] coreNorm g α.val :=
  (coreNorm_memLp g α).coeFn_toLp

/-- The compact physical norm preserves the original covector L² norm exactly. -/
theorem coreNormL2_norm (g : SmoothRiemannianMetric I M)
    (α : compactForms (I := I) (M := M) 1) :
    ‖coreNormL2 g α‖ = ‖oneL2 (baseCore g) α‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [scalarL2_norm_sq, ← real_inner_self_eq_norm_sq]
  rw [(baseCore_spec g).1.2.2.2.2.2.2.2.1]
  apply integral_congr_ae
  filter_upwards [coreNormL2_ae g α] with x hx
  rw [hx, coreNorm_sq]
  rfl

omit [FiniteDimensional ℝ E] [SigmaCompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] in
private lemma asCovector_sub_core (α β : compactForms (I := I) (M := M) 1) (x : M) :
    asCovector (α - β).val x = asCovector α.val x - asCovector β.val x := by
  ext v
  simp only [asCovector_apply, Submodule.coe_sub, DifferentialForm.sub_apply,
    sub_apply]
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, neg_one_mul]
  rfl

/-- The compact physical norm is coefficient-one Lipschitz in the original L² metric. -/
theorem coreNormL2_dist_le (g : SmoothRiemannianMetric I M)
    (α β : compactForms (I := I) (M := M) 1) :
    dist (coreNormL2 g α) (coreNormL2 g β) ≤
      dist (oneL2 (baseCore g) α) (oneL2 (baseCore g) β) := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← coreNormL2_norm, scalarL2_norm_sq, scalarL2_norm_sq]
  have hli := L2.integrable_inner (𝕜 := ℝ) (coreNormL2 g α - coreNormL2 g β)
    (coreNormL2 g α - coreNormL2 g β)
  have hri := L2.integrable_inner (𝕜 := ℝ) (coreNormL2 g (α - β)) (coreNormL2 g (α - β))
  simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs] at hli hri
  apply integral_mono_ae hli hri
  filter_upwards [Lp.coeFn_sub (coreNormL2 g α) (coreNormL2 g β), coreNormL2_ae g α,
    coreNormL2_ae g β, coreNormL2_ae g (α - β)] with x hs ha hb hd
  simp only [Pi.sub_apply] at hs
  rw [hs, ha, hb, hd]
  have h := covectorNorm_reverse_triangle g x (asCovector α.val x) (asCovector β.val x)
  change |coreNorm g α.val x - coreNorm g β.val x| ≤
    Real.sqrt (covectorPair g x (asCovector α.val x - asCovector β.val x)
      (asCovector α.val x - asCovector β.val x)) at h
  rw [← asCovector_sub_core] at h
  simpa only [coreNorm, normSq, sq_abs] using
    (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mpr h

/-- The actual bijective compact one-form realization fixes its inverse without a new carrier. -/
def oneCoreEquiv (g : SmoothRiemannianMetric I M) :
    compactForms (I := I) (M := M) 1 ≃ₗ[ℝ] SmoothCcTensor g 0 1 :=
  LinearEquiv.ofBijective (baseCore g).one (baseCore_spec g).1.2.2.2.2.2.1

/-- The inverse compact realization agrees with the original L² embedding. -/
theorem oneL2_oneCoreEquiv_symm (g : SmoothRiemannianMetric I M) (S : SmoothCcTensor g 0 1) :
    oneL2 (baseCore g) ((oneCoreEquiv g).symm S) = SmoothCcTensor.toL2 S := by
  change SmoothCcTensor.toL2 ((baseCore g).one ((oneCoreEquiv g).symm S)) = _
  rw [show (baseCore g).one ((oneCoreEquiv g).symm S) = S from
    (oneCoreEquiv g).apply_symm_apply S]

/-- The original compact tensor carrier's physical norm map. -/
def tensorCoreNorm (g : SmoothRiemannianMetric I M) (S : SmoothCcTensor g 0 1) : ScalarL2 g :=
  coreNormL2 g ((oneCoreEquiv g).symm S)

/-- Completion is enabled by the coefficient-one physical compact-core estimate. -/
theorem tensorCoreNorm_lipschitz (g : SmoothRiemannianMetric I M) :
    LipschitzWith 1 (tensorCoreNorm g) := by
  apply LipschitzWith.of_dist_le_mul
  intro S T
  have h := coreNormL2_dist_le g ((oneCoreEquiv g).symm S) ((oneCoreEquiv g).symm T)
  rw [oneL2_oneCoreEquiv_symm, oneL2_oneCoreEquiv_symm] at h
  simpa only [tensorCoreNorm, dist_eq_norm, ← map_sub, SmoothCcTensor.norm_toL2,
    NNReal.coe_one, one_mul] using h

/-- The canonical physical fibre norm on the existing covector L² completion. -/
def physicalNorm (g : SmoothRiemannianMetric I M) : CovectorL2 g → ScalarL2 g :=
  UniformSpace.Completion.extension (tensorCoreNorm g)

/-- The physical norm extends continuously with coefficient one. -/
theorem physicalNorm_lipschitz (g : SmoothRiemannianMetric I M) :
    LipschitzWith 1 (physicalNorm g) :=
  (tensorCoreNorm_lipschitz g).completion_extension

/-- The completion norm retains every literal compact-core value. -/
theorem physicalNorm_oneL2 (g : SmoothRiemannianMetric I M)
    (α : compactForms (I := I) (M := M) 1) :
    physicalNorm g (oneL2 (baseCore g) α) = coreNormL2 g α := by
  change UniformSpace.Completion.extension (tensorCoreNorm g)
    ((baseCore g).one α : UniformSpace.Completion (SmoothCcTensor g 0 1)) = _
  rw [UniformSpace.Completion.extension_coe (tensorCoreNorm_lipschitz g).uniformContinuous]
  change coreNormL2 g ((oneCoreEquiv g).symm ((oneCoreEquiv g) α)) = _
  rw [LinearEquiv.symm_apply_apply]

/-- The actual compact one-form embedding has dense range in the original completion. -/
theorem oneL2_dense (g : SmoothRiemannianMetric I M) : DenseRange (oneL2 (baseCore g)) := by
  have hr : Set.range (oneL2 (baseCore g)) =
      Set.range (SmoothCcTensor.toL2 (g := g) (r := 0) (s := 1)) := by
    ext u
    constructor
    · rintro ⟨α, rfl⟩
      exact ⟨(baseCore g).one α, rfl⟩
    · rintro ⟨S, rfl⟩
      exact ⟨(oneCoreEquiv g).symm S, oneL2_oneCoreEquiv_symm g S⟩
  change Dense (Set.range (oneL2 (baseCore g)))
  rw [hr]
  exact SmoothCcTensor.denseRange_toL2

/-- The completed physical norm preserves the native Hilbert norm. -/
theorem physicalNorm_norm (g : SmoothRiemannianMetric I M) (u : CovectorL2 g) :
    ‖physicalNorm g u‖ = ‖u‖ := by
  refine (oneL2_dense g).induction_on u
    (isClosed_eq (physicalNorm_lipschitz g).continuous.norm continuous_norm) ?_
  intro α
  rw [physicalNorm_oneL2, coreNormL2_norm]

/-- The physical norm sends zero to zero. -/
theorem physicalNorm_zero (g : SmoothRiemannianMetric I M) : physicalNorm g 0 = 0 := by
  apply norm_eq_zero.mp
  rw [physicalNorm_norm, norm_zero]

/-- Nonnegativity survives completion in the actual scalar L² space. -/
theorem physicalNorm_nonneg (g : SmoothRiemannianMetric I M) (u : CovectorL2 g) :
    ∀ᵐ x ∂(riemannianVolumeMeasure I M g), 0 ≤ physicalNorm g u x := by
  have hfix : Lp.posPart (physicalNorm g u) = physicalNorm g u := by
    refine (oneL2_dense g).induction_on u
      (isClosed_eq (Lp.continuous_posPart.comp (physicalNorm_lipschitz g).continuous)
        (physicalNorm_lipschitz g).continuous) ?_
    intro α
    rw [physicalNorm_oneL2]
    apply Lp.ext
    filter_upwards [Lp.coeFn_posPart (coreNormL2 g α), coreNormL2_ae g α] with x hp hx
    rw [hp, hx]
    exact max_eq_left (Real.sqrt_nonneg _)
  filter_upwards [Lp.coeFn_posPart (physicalNorm g u)] with x hx
  rw [hfix] at hx
  exact hx ▸ le_max_right _ _

/-- The extension is uniquely determined by continuity and the actual compact-core values. -/
theorem physicalNorm_unique (g : SmoothRiemannianMetric I M)
    (N : CovectorL2 g → ScalarL2 g) (hN : Continuous N)
    (hc : ∀ α : compactForms (I := I) (M := M) 1,
      N (oneL2 (baseCore g) α) = coreNormL2 g α) : N = physicalNorm g := by
  apply (oneL2_dense g).equalizer hN (physicalNorm_lipschitz g).continuous
  funext α
  exact (hc α).trans (physicalNorm_oneL2 g α).symm

/-- The integrated physical Cauchy inequality follows from the original Hilbert geometry. -/
theorem physicalNorm_integrated_cauchy (g : SmoothRiemannianMetric I M) (u v : CovectorL2 g) :
    Integrable (fun x => physicalNorm g u x * physicalNorm g v x)
      (riemannianVolumeMeasure I M g) ∧
      ⟪u, v⟫_ℝ ≤ ∫ x, physicalNorm g u x * physicalNorm g v x
        ∂(riemannianVolumeMeasure I M g) := by
  have hi := L2.integrable_inner (𝕜 := ℝ) (physicalNorm g u) (physicalNorm g v)
  simp only [Real.inner_apply] at hi
  refine ⟨hi, ?_⟩
  have hd := (physicalNorm_lipschitz g).dist_le_mul u v
  simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hd
  have hsq := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hd
  rw [norm_sub_sq_real, norm_sub_sq_real, physicalNorm_norm, physicalNorm_norm] at hsq
  have hip : ⟪physicalNorm g u, physicalNorm g v⟫_ℝ =
      ∫ x, physicalNorm g u x * physicalNorm g v x ∂(riemannianVolumeMeasure I M g) := by
    rw [L2.inner_def]
    simp only [Real.inner_apply]
  rw [hip] at hsq
  linarith

omit [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
/-- Fibre norm homogeneity uses the absolute value of the real scalar. -/
theorem coreNorm_smul (g : SmoothRiemannianMetric I M) (c : ℝ)
    (α : DifferentialForm I M 1) (x : M) : coreNorm g (c • α) x = |c| * coreNorm g α x := by
  have hs : normSq g (c • α) x = c ^ 2 * normSq g α x := by
    simp only [normSq, covectorPair_eq_sum, asCovector_apply, DifferentialForm.smul_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [coreNorm, hs, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
  rfl

omit [I.Boundaryless] [BoundarylessManifold I M] in
/-- Homogeneity holds for the exact compact scalar L² class. -/
theorem coreNormL2_smul (g : SmoothRiemannianMetric I M) (c : ℝ)
    (α : compactForms (I := I) (M := M) 1) : coreNormL2 g (c • α) = |c| • coreNormL2 g α := by
  apply Lp.ext
  filter_upwards [coreNormL2_ae g (c • α), coreNormL2_ae g α,
    Lp.coeFn_smul |c| (coreNormL2 g α)] with x hc ha hs
  rw [hc, hs, Pi.smul_apply, smul_eq_mul, ha]
  exact coreNorm_smul g c α.val x

/-- Absolute homogeneity extends to the original covector completion. -/
theorem physicalNorm_smul (g : SmoothRiemannianMetric I M) (c : ℝ) (u : CovectorL2 g) :
    physicalNorm g (c • u) = |c| • physicalNorm g u := by
  refine (oneL2_dense g).induction_on u
    (isClosed_eq ((physicalNorm_lipschitz g).continuous.comp (continuous_id.const_smul c))
      ((physicalNorm_lipschitz g).continuous.const_smul |c|)) ?_
  intro α
  rw [← map_smul, physicalNorm_oneL2, physicalNorm_oneL2, coreNormL2_smul]

omit [I.Boundaryless] [BoundarylessManifold I M] in
private lemma scalarL2_posPart_zero_iff (g : SmoothRiemannianMetric I M) (f : ScalarL2 g) :
    Lp.posPart f = 0 ↔ ∀ᵐ x ∂(riemannianVolumeMeasure I M g), f x ≤ 0 := by
  constructor
  · intro h
    filter_upwards [Lp.coeFn_posPart f,
      Lp.coeFn_zero ℝ 2 (riemannianVolumeMeasure I M g)] with x hp hz
    rw [h, hz] at hp
    exact le_trans (le_max_left _ _) hp.symm.le
  · intro h
    apply Lp.ext
    filter_upwards [h, Lp.coeFn_posPart f,
      Lp.coeFn_zero ℝ 2 (riemannianVolumeMeasure I M g)] with x hx hp hz
    rw [hp, hz, max_eq_right hx]
    rfl

omit [I.Boundaryless] [BoundarylessManifold I M] in
private lemma scalarL2_nonpos_closed (g : SmoothRiemannianMetric I M) :
    IsClosed {f : ScalarL2 g | ∀ᵐ x ∂(riemannianVolumeMeasure I M g), f x ≤ 0} := by
  have hs : {f : ScalarL2 g | ∀ᵐ x ∂(riemannianVolumeMeasure I M g), f x ≤ 0} =
      {f : ScalarL2 g | Lp.posPart f = 0} := by
    ext f
    exact (scalarL2_posPart_zero_iff g f).symm
  rw [hs]
  exact isClosed_eq Lp.continuous_posPart continuous_const

private lemma physicalNorm_sub_le (g : SmoothRiemannianMetric I M) (u v : CovectorL2 g) :
    ∀ᵐ x ∂(riemannianVolumeMeasure I M g),
      physicalNorm g u x - physicalNorm g v x ≤ physicalNorm g (u - v) x := by
  have hc := (physicalNorm_lipschitz g).continuous
  have hclosed : IsClosed {p : CovectorL2 g × CovectorL2 g |
      ∀ᵐ x ∂(riemannianVolumeMeasure I M g),
        (physicalNorm g p.1 - physicalNorm g p.2 - physicalNorm g (p.1 - p.2)) x ≤ 0} :=
    (scalarL2_nonpos_closed g).preimage
      (((hc.comp continuous_fst).sub (hc.comp continuous_snd)).sub
        (hc.comp (continuous_fst.sub continuous_snd)))
  have h : ∀ᵐ x ∂(riemannianVolumeMeasure I M g),
      (physicalNorm g u - physicalNorm g v - physicalNorm g (u - v)) x ≤ 0 := by
    refine (oneL2_dense g).induction_on₂ hclosed ?_ u v
    intro α β
    rw [← map_sub, physicalNorm_oneL2, physicalNorm_oneL2, physicalNorm_oneL2]
    filter_upwards [Lp.coeFn_sub (coreNormL2 g α - coreNormL2 g β) (coreNormL2 g (α - β)),
      Lp.coeFn_sub (coreNormL2 g α) (coreNormL2 g β), coreNormL2_ae g α,
      coreNormL2_ae g β, coreNormL2_ae g (α - β)] with x hsub hdiff ha hb hd
    simp only [Pi.sub_apply] at hsub hdiff
    rw [hsub, hdiff, ha, hb, hd]
    have hpoint := covectorNorm_reverse_triangle g x (asCovector α.val x) (asCovector β.val x)
    rw [← asCovector_sub_core] at hpoint
    change |coreNorm g α.val x - coreNorm g β.val x| ≤ coreNorm g (α - β).val x at hpoint
    linarith [le_abs_self (coreNorm g α.val x - coreNorm g β.val x)]
  filter_upwards [h, Lp.coeFn_sub (physicalNorm g u - physicalNorm g v)
    (physicalNorm g (u - v)), Lp.coeFn_sub (physicalNorm g u) (physicalNorm g v)]
      with x hx hsub hdiff
  simp only [Pi.sub_apply] at hsub hdiff
  rw [hsub, hdiff] at hx
  linarith

/-- The pointwise reverse triangle survives in the actual a.e. scalar representatives. -/
theorem physicalNorm_reverse_triangle (g : SmoothRiemannianMetric I M) (u v : CovectorL2 g) :
    ∀ᵐ x ∂(riemannianVolumeMeasure I M g),
      |physicalNorm g u x - physicalNorm g v x| ≤ physicalNorm g (u - v) x := by
  have hn : physicalNorm g (v - u) = physicalNorm g (u - v) := by
    rw [show v - u = (-1 : ℝ) • (u - v) by module, physicalNorm_smul]
    simp only [abs_neg, abs_one, one_smul]
  have hrev := physicalNorm_sub_le g v u
  rw [hn] at hrev
  filter_upwards [physicalNorm_sub_le g u v, hrev] with x hx hy
  exact abs_le.mpr ⟨by linarith, hx⟩

/-- The completed physical norm satisfies every clause of its original native contract. -/
theorem physicalNorm_spec (g : SmoothRiemannianMetric I M) : PhysicalNorm g (physicalNorm g) := by
  refine ⟨physicalNorm_lipschitz g, physicalNorm_zero g,
    fun u => ⟨physicalNorm_norm g u, physicalNorm_nonneg g u⟩,
    physicalNorm_smul g, physicalNorm_reverse_triangle g, ?_, physicalNorm_integrated_cauchy g⟩
  intro α
  exact ⟨coreNorm_memLp g α, physicalNorm_oneL2 g α⟩

/-- The canonical physical norm is the unique map with the full original contract. -/
theorem physicalNorm_exists_unique (g : SmoothRiemannianMetric I M) :
    ∃! N : CovectorL2 g → ScalarL2 g, PhysicalNorm g N := by
  refine ⟨physicalNorm g, physicalNorm_spec g, ?_⟩
  intro N hN
  apply physicalNorm_unique g N hN.1.continuous
  intro α
  obtain ⟨hα, hh⟩ := hN.2.2.2.2.2.1 α
  exact hh

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] in
private lemma asCovector_add_form (α β : DifferentialForm I M 1) :
    asCovector (α + β) = asCovector α + asCovector β := by
  funext x
  ext v
  simp only [asCovector_apply, DifferentialForm.add_apply,
    ContinuousAlternatingMap.add_apply, Pi.add_apply, add_apply]

omit [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
private lemma covectorPair_add_self (g : SmoothRiemannianMetric I M) (x : M)
    (a b : Covector (I := I) x) :
    covectorPair g x (a + b) (a + b) =
      covectorPair g x a a + 2 * covectorPair g x a b + covectorPair g x b b := by
  simp_rw [covectorPair_eq_sum]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [add_apply]
  ring

omit [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
private lemma cotangentCov_add_form (g : SmoothRiemannianMetric I M)
    (α β : DifferentialForm I M 1) (x : M) :
    (cotangentCov (LeviCivita g)).toFun (asCovector (α + β)) x =
      (cotangentCov (LeviCivita g)).toFun (asCovector α) x +
        (cotangentCov (LeviCivita g)).toFun (asCovector β) x := by
  rw [asCovector_add_form]
  exact (cotangentCov (LeviCivita g)).isCovariantDerivativeOnUniv.add
    ((asCovector_contMDiff α).mdifferentiable (by simp) x)
    ((asCovector_contMDiff β).mdifferentiable (by simp) x)

omit [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
/-- Polarization of the literal Levi-Civita frame contraction. -/
theorem connectionEnergy_add (g : SmoothRiemannianMetric I M)
    (α β : DifferentialForm I M 1) (x : M) :
    connectionEnergy g (α + β) x = connectionEnergy g α x +
      2 * connectionPair g α β x + connectionEnergy g β x := by
  simp only [connectionEnergy, connectionPair, cotangentCov_add_form, add_apply,
    covectorPair_add_self]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]

omit [SigmaCompactSpace M] [I.Boundaryless] in
/-- Polarization of the original physical Ricci pairing. -/
theorem ricciPair_add (g : SmoothRiemannianMetric I M)
    (α β : DifferentialForm I M 1) (x : M) :
    ricciPair g (α + β) (α + β) x =
      ricciPair g α α x + 2 * ricciPair g α β x + ricciPair g β β x := by
  simp only [ricciPair, asCovector_add_form, Pi.add_apply,
    ContinuousLinearMap.toLinearMap_add, metricSharp_def, map_add, add_apply]
  rw [ricciTensor_symm g x ((metricFlatMap g x).symm (asCovector β x).toLinearMap)
    ((metricFlatMap g x).symm (asCovector α x).toLinearMap)]
  ring

/-- Mixed physical connection pairings are integrable before polarization is integrated. -/
theorem integrable_connectionPair (g : SmoothRiemannianMetric I M)
    (α β : compactForms (I := I) (M := M) 1) :
    Integrable (connectionPair g α.val β.val) (riemannianVolumeMeasure I M g) := by
  have h := (((integrable_connectionEnergy g (α + β)).sub
    (integrable_connectionEnergy g α)).sub (integrable_connectionEnergy g β)).div_const 2
  apply h.congr
  filter_upwards with x
  change (connectionEnergy g (α.val + β.val) x - connectionEnergy g α.val x -
    connectionEnergy g β.val x) / 2 = connectionPair g α.val β.val x
  rw [connectionEnergy_add]
  ring

/-- The actual compact Hodge energy polarizes through its existing closed form. -/
theorem coreEnergy_add (g : SmoothRiemannianMetric I M)
    (α β : compactForms (I := I) (M := M) 1) :
    coreEnergy g (α + β).val (α + β).val =
      coreEnergy g α.val α.val + 2 * coreEnergy g α.val β.val + coreEnergy g β.val β.val := by
  have hform := (baseCore_spec g).2.2.1
  have hcore := hform.2.2.2.2.2.2.2.2.2.2.1
  rw [← hcore, ← hcore, ← hcore, ← hcore]
  rw [map_add (coreInclusion (baseCore g)) α β]
  change ⟪derivatives (baseCore g) (coreInclusion (baseCore g) α + coreInclusion (baseCore g) β),
      derivatives (baseCore g) (coreInclusion (baseCore g) α + coreInclusion (baseCore g) β)⟫_ℝ =
    ⟪derivatives (baseCore g) (coreInclusion (baseCore g) α),
      derivatives (baseCore g) (coreInclusion (baseCore g) α)⟫_ℝ +
      2 * ⟪derivatives (baseCore g) (coreInclusion (baseCore g) α),
        derivatives (baseCore g) (coreInclusion (baseCore g) β)⟫_ℝ +
      ⟪derivatives (baseCore g) (coreInclusion (baseCore g) β),
        derivatives (baseCore g) (coreInclusion (baseCore g) β)⟫_ℝ
  rw [map_add (derivatives (baseCore g)), inner_add_left, inner_add_right, inner_add_right,
    real_inner_comm (derivatives (baseCore g) (coreInclusion (baseCore g) β))
      (derivatives (baseCore g) (coreInclusion (baseCore g) α))]
  ring

/-- The full mixed physical Weitzenböck identity has the coefficient-one Ricci correction. -/
theorem coreEnergy_eq_connectionPair_add_ricciPair (g : SmoothRiemannianMetric I M)
    (α β : compactForms (I := I) (M := M) 1) :
    coreEnergy g α.val β.val =
      (∫ x, connectionPair g α.val β.val x ∂(riemannianVolumeMeasure I M g)) +
        ∫ x, ricciPair g α.val β.val x ∂(riemannianVolumeMeasure I M g) := by
  have hc : (∫ x, connectionEnergy g (α + β).val x ∂(riemannianVolumeMeasure I M g)) =
      (∫ x, connectionEnergy g α.val x ∂(riemannianVolumeMeasure I M g)) +
        2 * (∫ x, connectionPair g α.val β.val x ∂(riemannianVolumeMeasure I M g)) +
          ∫ x, connectionEnergy g β.val x ∂(riemannianVolumeMeasure I M g) := by
    simp_rw [show (α + β).val = α.val + β.val from rfl, connectionEnergy_add]
    have ha := integral_add ((integrable_connectionEnergy g α).add
      ((integrable_connectionPair g α β).const_mul 2)) (integrable_connectionEnergy g β)
    simp only [Pi.add_apply] at ha
    rw [ha, integral_add (integrable_connectionEnergy g α)
      ((integrable_connectionPair g α β).const_mul 2), integral_const_mul]
  have hr : (∫ x, ricciPair g (α + β).val (α + β).val x ∂(riemannianVolumeMeasure I M g)) =
      (∫ x, ricciPair g α.val α.val x ∂(riemannianVolumeMeasure I M g)) +
        2 * (∫ x, ricciPair g α.val β.val x ∂(riemannianVolumeMeasure I M g)) +
          ∫ x, ricciPair g β.val β.val x ∂(riemannianVolumeMeasure I M g) := by
    simp_rw [show (α + β).val = α.val + β.val from rfl, ricciPair_add]
    have ha := integral_add ((integrable_ricciPair g α α.val).add
      ((integrable_ricciPair g α β.val).const_mul 2)) (integrable_ricciPair g β β.val)
    simp only [Pi.add_apply] at ha
    rw [ha, integral_add (integrable_ricciPair g α α.val)
      ((integrable_ricciPair g α β.val).const_mul 2), integral_const_mul]
  have hs := coreEnergy_eq_connection_add_ricci g (α + β)
  rw [coreEnergy_add, hc, hr] at hs
  linarith [coreEnergy_eq_connection_add_ricci g α, coreEnergy_eq_connection_add_ricci g β]

omit [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
private lemma smoothCovariant_ext {g : SmoothRiemannianMetric I M} {k : ℕ}
    (S T : SmoothCcTensor g 0 k)
    (h : ∀ x v, covariantValue (S.toSection x) v = covariantValue (T.toSection x) v) : S = T := by
  apply SmoothCcTensor.ext
  rw [← TensorRSField.toRS0_rs0 S.toSection, ← TensorRSField.toRS0_rs0 T.toSection]
  congr 1
  apply ContMDiffSection.ext
  intro x
  apply (tensor0SSpaceFiberContinuousLinearEquiv k x).injective
  apply ContinuousMultilinearMap.ext
  intro v
  simpa only [TensorRSField.rs0_apply, covariantValue, Tensor0SSpace.eval] using h x v

/-- The actual tensor, exterior derivative and codifferential evaluations uniquely fix the core. -/
theorem baseCore_unique (g : SmoothRiemannianMetric I M) (B : CoreMaps g)
    (hB : CoreMapIdentities B) : B = baseCore g := by
  have hC := (baseCore_spec g).1
  have h1 : B.one = (baseCore g).one := by
    apply LinearMap.ext
    intro α
    apply smoothCovariant_ext
    intro x v
    exact (hB.1 α x v).trans (hC.1 α x v).symm
  have h2 : B.two = (baseCore g).two := by
    apply LinearMap.ext
    intro α
    apply smoothCovariant_ext
    intro x v
    exact (hB.2.1 α x v).trans (hC.2.1 α x v).symm
  have h0 : B.scalar = (baseCore g).scalar := by
    apply LinearMap.ext
    intro f
    apply SmoothCcTensor.ext_scalar0
    funext x
    exact (hB.2.2.1 f x).trans (hC.2.2.1 f x).symm
  have hd : B.d = (baseCore g).d := by
    apply LinearMap.ext
    intro α
    apply Subtype.ext
    exact (hB.2.2.2.1 α).trans (hC.2.2.2.1 α).symm
  have hδ : B.delta = (baseCore g).delta := by
    apply LinearMap.ext
    intro α
    apply Subtype.ext
    apply ContMDiffMap.ext
    intro x
    exact (hB.2.2.2.2.1 α x).trans (hC.2.2.2.2.1 α x).symm
  cases B
  cases h : baseCore g
  simp only [h] at h1 h2 h0 hd hδ
  congr

/-- The complete compact-core Weitzenböck producer retains all physical integrability clauses. -/
theorem coreWeitzenbock (g : SmoothRiemannianMetric I M) : CoreWeitzenbock g := by
  refine ⟨baseCore_spec g, baseCore_unique g, ?_⟩
  intro α β
  exact ⟨(coreEnergy_green g α β).1, integrable_connectionPair g α β,
    integrable_ricciPair g α β.val, coreEnergy_eq_connectionPair_add_ricciPair g α β⟩

/-- The literal epsilon regularization remains in the actual compact smooth scalar core. -/
def coreRegularization (g : SmoothRiemannianMetric I M)
    (α : compactForms (I := I) (M := M) 1) (ε : ℝ) (hε : 0 < ε) :
    compactScalars (I := I) (M := M) :=
  ⟨CovectorWeakNorm.regularizedSlice g α.val ε hε, by
    apply HasCompactSupport.of_support_subset_isCompact α.property
    intro x hx
    apply subset_closure
    intro hz
    apply hx
    exact regularizedNorm_eq_zero g α.val hε x (asCovector_eq_zero_of_form_zero α.val x hz)⟩

omit [SigmaCompactSpace M] in
/-- Its value is the original square-root regularization, with no positive-rank restriction. -/
theorem coreRegularization_apply (g : SmoothRiemannianMetric I M)
    (α : compactForms (I := I) (M := M) 1) (ε : ℝ) (hε : 0 < ε) (x : M) :
    (coreRegularization g α ε hε).val x = regularizedNorm g α.val ε x := rfl

omit [BoundarylessManifold I M] in
/-- Compact scalar evaluation uses the physical L² class of its original values. -/
theorem scalarLift_ae (g : SmoothRiemannianMetric I M)
    (f : compactScalars (I := I) (M := M)) :
    scalarH1ToL2 g (scalarLift g f) =ᵐ[riemannianVolumeMeasure I M g] (f.val : M → ℝ) := by
  rw [scalarLift, scalarH1ToL2_smoothToTensorH1Compl]
  exact (MemLp.coeFn_toLp (SmoothCcTensor.memLp_scalar0 g
    (SmoothCcTensor.ofScalar g f.val f.val.contMDiff f.property) 2)).trans
      (Filter.Eventually.of_forall fun x => congrFun
        (SmoothCcTensor.scalar0_ofScalar g f.val f.val.contMDiff f.property) x)

omit [BoundarylessManifold I M] in
/-- The scalar compact lift preserves the literal difference. -/
theorem scalarLift_sub (g : SmoothRiemannianMetric I M)
    (f h : compactScalars (I := I) (M := M)) :
    scalarLift g (f - h) = scalarLift g f - scalarLift g h := by
  unfold scalarLift
  rw [← map_sub]
  congr 1
  apply SmoothCcTensorH1.ext
  apply SmoothCcTensor.ext_scalar0
  simp only [SmoothCcTensorH1.toCcTensor_sub, SmoothCcTensor.toSection_sub,
    TensorRSField.scalar0_sub]
  erw [SmoothCcTensor.scalar0_ofScalar g (f - h).val,
    SmoothCcTensor.scalar0_ofScalar g f.val, SmoothCcTensor.scalar0_ofScalar g h.val]
  rfl

omit [BoundarylessManifold I M] in
/-- The compact scalar lift has the exact physical value and gradient norm. -/
theorem scalarLift_norm_sq (g : SmoothRiemannianMetric I M)
    (f : compactScalars (I := I) (M := M)) :
    ‖scalarLift g f‖ ^ 2 =
      (∫ x, (f.val x) ^ 2 ∂(riemannianVolumeMeasure I M g)) +
        ∫ x, g.inner x (gradFun g f.val x) (gradFun g f.val x)
          ∂(riemannianVolumeMeasure I M g) := by
  rw [scalarLift, smoothToTensorH1Compl_apply, UniformSpace.Completion.norm_coe,
    ← real_inner_self_eq_norm_sq, SmoothCcTensorH1.inner_eq_scalar0_energy]
  erw [SmoothCcTensor.scalar0_ofScalar g f.val f.val.contMDiff f.property]
  simp only [pow_two]

omit [BoundarylessManifold I M] in
/-- Differences of compact scalar lifts are measured by the original physical gradients. -/
theorem scalarLift_sub_norm_sq (g : SmoothRiemannianMetric I M)
    (f h : compactScalars (I := I) (M := M)) :
    ‖scalarLift g f - scalarLift g h‖ ^ 2 =
      (∫ x, (f.val x - h.val x) ^ 2 ∂(riemannianVolumeMeasure I M g)) +
        ∫ x, g.inner x (gradFun g f.val x - gradFun g h.val x)
          (gradFun g f.val x - gradFun g h.val x) ∂(riemannianVolumeMeasure I M g) := by
  rw [← scalarLift_sub, scalarLift_norm_sq]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  have hg : gradFun g ((f - h).val : M → ℝ) x = gradFun g f.val x - gradFun g h.val x := by
    exact DifferentialGeometry.Geometry.Connection.gradFun_sub g
      (f.val.contMDiff.mdifferentiable (by simp) x)
      (h.val.contMDiff.mdifferentiable (by simp) x)
  rw [hg]

omit [SigmaCompactSpace M] in
/-- Every compact regularized gradient has the coefficient-one connection-energy bound. -/
theorem coreRegularization_gradient_bound (g : SmoothRiemannianMetric I M)
    (α : compactForms (I := I) (M := M) 1) {ε : ℝ} (hε : 0 < ε) (x : M) :
    g.inner x (gradFun g (coreRegularization g α ε hε).val x)
      (gradFun g (coreRegularization g α ε hε).val x) ≤ connectionEnergy g α.val x := by
  obtain ⟨q, hq, _, hb⟩ := covector_gradient g α.val
  have heq : (q : M → ℝ) = normSq g α.val := funext hq
  have hg : g.inner x (gradFun g (normSq g α.val) x) (gradFun g (normSq g α.val) x) ≤
      4 * normSq g α.val x * connectionEnergy g α.val x := by
    simpa only [heq, hq] using (hb x).2.2
  have hp : 0 < normSq g α.val x + ε ^ 2 :=
    add_pos_of_nonneg_of_pos (normSq_nonneg g α.val x) (sq_pos_of_pos hε)
  have hs : Real.sqrt (normSq g α.val x + ε ^ 2) ^ 2 = normSq g α.val x + ε ^ 2 :=
    Real.sq_sqrt hp.le
  change g.inner x (gradFun g (regularizedNorm g α.val ε) x)
    (gradFun g (regularizedNorm g α.val ε) x) ≤ _
  rw [CovectorWeakNorm.grad_regularizedNorm g α.val hε, g.metric_inner_smul_self]
  calc
    _ ≤ (2 * Real.sqrt (normSq g α.val x + ε ^ 2))⁻¹ ^ 2 *
        (4 * normSq g α.val x * connectionEnergy g α.val x) :=
      mul_le_mul_of_nonneg_left hg (sq_nonneg _)
    _ = (normSq g α.val x / (normSq g α.val x + ε ^ 2)) * connectionEnergy g α.val x := by
      rw [inv_pow, mul_pow, hs]
      field_simp
      ring
    _ ≤ 1 * connectionEnergy g α.val x :=
      mul_le_mul_of_nonneg_right ((div_le_one hp).mpr (le_add_of_nonneg_right (sq_nonneg ε)))
        (connectionEnergy_nonneg g α.val x)
    _ = _ := one_mul _

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] in
private lemma metric_sub_sq_le (g : SmoothRiemannianMetric I M) (x : M)
    (a b : TangentSpace I x) :
    g.inner x (a - b) (a - b) ≤ 2 * g.inner x a a + 2 * g.inner x b b := by
  have hp := metric_inner_self_nonneg g x (a + b)
  have hd : g.inner x (a - b) (a - b) =
      g.inner x a a - g.inner x b a - g.inner x a b + g.inner x b b := by
    simp only [map_sub, sub_apply]
    ring
  simp only [map_add, add_apply] at hp
  rw [hd]
  linarith

private def normEpsilon (n : ℕ) : ℝ := ((n + 1 : ℕ) : ℝ)⁻¹

private lemma normEpsilon_pos (n : ℕ) : 0 < normEpsilon n := by
  unfold normEpsilon
  positivity

private lemma normEpsilon_tendsto : Tendsto normEpsilon atTop (𝓝[>] (0 : ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, Eventually.of_forall normEpsilon_pos⟩
  change Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0)
  simpa only [Nat.cast_add, Nat.cast_one, one_div] using
    tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

private lemma coreRegularization_pair_integrals (g : SmoothRiemannianMetric I M)
    (α : compactForms (I := I) (M := M) 1) :
    let f := fun n => coreRegularization g α (normEpsilon n) (normEpsilon_pos n)
    Tendsto (fun p : ℕ × ℕ =>
      (∫ x, ((f p.1).val x - (f p.2).val x) ^ 2 ∂(riemannianVolumeMeasure I M g)) +
        ∫ x, g.inner x
          (gradFun g (f p.1).val x - gradFun g (f p.2).val x)
          (gradFun g (f p.1).val x - gradFun g (f p.2).val x)
          ∂(riemannianVolumeMeasure I M g)) atTop (𝓝 0) := by
  dsimp only
  let f := fun n => coreRegularization g α (normEpsilon n) (normEpsilon_pos n)
  have hp₁ : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_fst
  have hp₂ : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_snd
  have hv x : Tendsto (fun n => (f n).val x) atTop (𝓝 (coreNorm g α.val x)) :=
    (tendsto_regularizedNorm g α.val x).comp normEpsilon_tendsto
  have hG x : Tendsto (fun n => gradFun g (f n).val x) atTop
      (𝓝 (CovectorWeakNorm.normGradient g α.val x)) :=
    (CovectorWeakNorm.tendsto_grad_regularizedNorm g α.val x).comp normEpsilon_tendsto
  have hs := tendsto_integral_filter_of_dominated_convergence
    (μ := riemannianVolumeMeasure I M g) (l := (atTop : Filter (ℕ × ℕ)))
    (F := fun p x => ((f p.1).val x - (f p.2).val x) ^ 2) (f := fun _ => (0 : ℝ))
    (fun x => 4 * normSq g α.val x)
    (Eventually.of_forall fun p =>
      (((f p.1).val.contMDiff.continuous.sub
        (f p.2).val.contMDiff.continuous).pow 2).aestronglyMeasurable)
    (Eventually.of_forall fun p => Eventually.of_forall fun x => ?_)
    ((integrable_covectorPair g α α.val).const_mul 4)
    (Eventually.of_forall fun x => ?_)
  · have hg := tendsto_integral_filter_of_dominated_convergence
      (μ := riemannianVolumeMeasure I M g) (l := (atTop : Filter (ℕ × ℕ)))
      (F := fun p x => g.inner x
        (gradFun g (f p.1).val x - gradFun g (f p.2).val x)
        (gradFun g (f p.1).val x - gradFun g (f p.2).val x))
      (f := fun _ => (0 : ℝ)) (fun x => 4 * connectionEnergy g α.val x)
      (Eventually.of_forall fun p => ?_)
      (Eventually.of_forall fun p => Eventually.of_forall fun x => ?_)
      ((integrable_connectionEnergy g α).const_mul 4)
      (Eventually.of_forall fun x => ?_)
    · simpa only [integral_zero, add_zero] using hs.add hg
    · exact (TangentBundle.continuous_g_inner_of_smooth_sections g
        (gradG g (f p.1).val - gradG g (f p.2).val)
        (gradG g (f p.1).val - gradG g (f p.2).val)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (metric_inner_self_nonneg g x _)]
      have h₁ := coreRegularization_gradient_bound g α (normEpsilon_pos p.1) x
      have h₂ := coreRegularization_gradient_bound g α (normEpsilon_pos p.2) x
      have hd := metric_sub_sq_le g x (gradFun g (f p.1).val x) (gradFun g (f p.2).val x)
      change g.inner x (gradFun g (f p.1).val x) (gradFun g (f p.1).val x) ≤ _ at h₁
      change g.inner x (gradFun g (f p.2).val x) (gradFun g (f p.2).val x) ≤ _ at h₂
      linarith
    · have hd := ((hG x).comp hp₁).sub ((hG x).comp hp₂)
      have hi := (g.inner x).continuous₂.tendsto
        (CovectorWeakNorm.normGradient g α.val x - CovectorWeakNorm.normGradient g α.val x,
          CovectorWeakNorm.normGradient g α.val x - CovectorWeakNorm.normGradient g α.val x)
      convert hi.comp (hd.prodMk_nhds hd) using 1 <;>
        simp only [Function.comp_def, Function.uncurry_apply_pair, sub_self, map_zero]
      rfl
  · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h₁ := regularizedNorm_bounds g α.val (normEpsilon_pos p.1) x
    have h₂ := regularizedNorm_bounds g α.val (normEpsilon_pos p.2) x
    have hq := Real.sq_sqrt (normSq_nonneg g α.val x)
    change 0 ≤ (f p.1).val x ∧ (f p.1).val x ≤ Real.sqrt (normSq g α.val x) ∧ _ at h₁
    change 0 ≤ (f p.2).val x ∧ (f p.2).val x ≤ Real.sqrt (normSq g α.val x) ∧ _ at h₂
    nlinarith [sq_nonneg ((f p.1).val x + (f p.2).val x),
      mul_nonneg h₁.1 h₂.1,
      mul_self_le_mul_self h₁.1 h₁.2.1, mul_self_le_mul_self h₂.1 h₂.2.1]
  · convert (((hv x).comp hp₁).sub ((hv x).comp hp₂)).pow 2 using 1 <;>
      simp only [Function.comp_def, sub_self, zero_pow (by decide : 2 ≠ 0)]

/-- The literal whole epsilon sequence converges in the original scalar H¹ completion. -/
theorem coreRegularization_exists_limit (g : SmoothRiemannianMetric I M)
    (α : compactForms (I := I) (M := M) 1) :
    ∃ a : ScalarDomain g,
      Tendsto (fun n => scalarLift g
        (coreRegularization g α ((n + 1 : ℕ) : ℝ)⁻¹ (by positivity))) atTop (𝓝 a) := by
  let f := fun n => coreRegularization g α (normEpsilon n) (normEpsilon_pos n)
  have hsq : Tendsto (fun p : ℕ × ℕ =>
      ‖scalarLift g (f p.1) - scalarLift g (f p.2)‖ ^ 2) atTop (𝓝 0) := by
    simpa only [scalarLift_sub_norm_sq] using coreRegularization_pair_integrals g α
  have hc : CauchySeq (fun n => scalarLift g (f n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have he := hsq.eventually (gt_mem_nhds (sq_pos_of_pos hε))
    obtain ⟨N, hN⟩ := eventually_atTop_prod_self'.mp he
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp (hN m hm n hn)
  exact cauchySeq_tendsto_of_complete hc

/-- The compact fibre norm is realized by the actual whole regularization limit. -/
def coreNormH1 (g : SmoothRiemannianMetric I M)
    (α : compactForms (I := I) (M := M) 1) : ScalarDomain g :=
  Classical.choose (coreRegularization_exists_limit g α)

/-- The prescribed epsilon sequence converges to this native compact norm. -/
theorem coreNormH1_tendsto (g : SmoothRiemannianMetric I M)
    (α : compactForms (I := I) (M := M) 1) :
    Tendsto (fun n => scalarLift g
      (coreRegularization g α ((n + 1 : ℕ) : ℝ)⁻¹ (by positivity)))
      atTop (𝓝 (coreNormH1 g α)) :=
  Classical.choose_spec (coreRegularization_exists_limit g α)

/-- The minimal scalar limit represents the physical fibre norm almost everywhere. -/
theorem coreNormH1_scalar_ae (g : SmoothRiemannianMetric I M)
    (α : compactForms (I := I) (M := M) 1) :
    scalarH1ToL2 g (coreNormH1 g α) =ᵐ[riemannianVolumeMeasure I M g] coreNorm g α.val := by
  let f := fun n => coreRegularization g α (normEpsilon n) (normEpsilon_pos n)
  have hl : Tendsto (fun n => scalarH1ToL2 g (scalarLift g (f n))) atTop
      (𝓝 (scalarH1ToL2 g (coreNormH1 g α))) :=
    (scalarH1ToL2 g).continuous.continuousAt.tendsto.comp (coreNormH1_tendsto g α)
  obtain ⟨σ, hσ, hpoint⟩ := (tendstoInMeasure_of_tendsto_Lp hl).exists_seq_tendsto_ae
  filter_upwards [hpoint, ae_all_iff.mpr (fun n => scalarLift_ae g (f n))] with x hx hfx
  have hv : Tendsto (fun n => (f (σ n)).val x) atTop (𝓝 (coreNorm g α.val x)) :=
    ((tendsto_regularizedNorm g α.val x).comp normEpsilon_tendsto).comp hσ.tendsto_atTop
  exact tendsto_nhds_unique (hx.congr' (Eventually.of_forall fun n => hfx (σ n))) hv

/-- The compact minimal norm maps to the same physical L² norm already constructed. -/
theorem scalarH1ToL2_coreNormH1 (g : SmoothRiemannianMetric I M)
    (α : compactForms (I := I) (M := M) 1) :
    scalarH1ToL2 g (coreNormH1 g α) = physicalNorm g (oneL2 (baseCore g) α) := by
  rw [physicalNorm_oneL2]
  apply Lp.ext
  exact (coreNormH1_scalar_ae g α).trans (coreNormL2_ae g α).symm

omit [BoundarylessManifold I M] in
/-- Scalar compact energy is the physical gradient integral of the literal core values. -/
theorem scalarLift_energy (g : SmoothRiemannianMetric I M)
    (f h : compactScalars (I := I) (M := M)) :
    scalarMinimalEnergy g (scalarLift g f) (scalarLift g h) =
      ∫ x, g.inner x (gradFun g f.val x) (gradFun g h.val x)
        ∂(riemannianVolumeMeasure I M g) := by
  rw [scalarLift, scalarLift, scalarMinimalEnergy_smoothToTensorH1Compl]
  erw [SmoothCcTensor.scalar0_ofScalar g f.val f.val.contMDiff f.property,
    SmoothCcTensor.scalar0_ofScalar g h.val h.val.contMDiff h.property]

omit [BoundarylessManifold I M] in
private lemma scalarLift_gradient_integrable (g : SmoothRiemannianMetric I M)
    (f : compactScalars (I := I) (M := M)) :
    Integrable (fun x => g.inner x (gradFun g f.val x) (gradFun g f.val x))
      (riemannianVolumeMeasure I M g) := by
  apply Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
    (TangentBundle.continuous_g_inner_of_smooth_sections g (gradG g f.val) (gradG g f.val))
  apply HasCompactSupport.of_support_subset_isCompact f.property
  intro x hx
  by_contra hz
  have hg : gradFun g f.val x = 0 := by
    by_contra hn
    exact hz (support_gradFun_subset g f.val hn)
  apply hx
  change g.inner x (gradFun g f.val x) (gradFun g f.val x) = 0
  rw [hg, map_zero]

/-- The compact minimal fibre norm has the sharp integrated connection bound. -/
theorem coreNormH1_energy_le (g : SmoothRiemannianMetric I M)
    (α : compactForms (I := I) (M := M) 1) :
    scalarMinimalEnergy g (coreNormH1 g α) (coreNormH1 g α) ≤
      ∫ x, connectionEnergy g α.val x ∂(riemannianVolumeMeasure I M g) := by
  have hl := (scalarMinimalEnergy g).continuous₂.tendsto (coreNormH1 g α, coreNormH1 g α)
    |>.comp ((coreNormH1_tendsto g α).prodMk_nhds (coreNormH1_tendsto g α))
  apply le_of_tendsto hl
  filter_upwards with n
  change scalarMinimalEnergy g
    (scalarLift g (coreRegularization g α (normEpsilon n) (normEpsilon_pos n)))
    (scalarLift g (coreRegularization g α (normEpsilon n) (normEpsilon_pos n))) ≤ _
  rw [scalarLift_energy]
  exact integral_mono_ae (scalarLift_gradient_integrable g _)
    (integrable_connectionEnergy g α)
    (Eventually.of_forall fun x => coreRegularization_gradient_bound g α (normEpsilon_pos n) x)

/-- The regularization limit has the original totalized weak norm gradient. -/
theorem coreNormH1_gradient_ae (g : SmoothRiemannianMetric I M)
    (α : compactForms (I := I) (M := M) 1) :
    scalarGlobalGradient g (coreNormH1 g α) =ᵐ[riemannianVolumeMeasure I M g]
      CovectorWeakNorm.normGradient g α.val := by
  let f := fun n => coreRegularization g α (normEpsilon n) (normEpsilon_pos n)
  let S := fun n : ℕ => (⟨SmoothCcTensor.ofScalar g (f n).val (f n).val.contMDiff
    (f n).property⟩ : SmoothCcTensorH1 g 0 0)
  have hS : Tendsto (fun n => smoothToTensorH1Compl g 0 0 (S n)) atTop
      (𝓝 (coreNormH1 g α)) := coreNormH1_tendsto g α
  have hsc n : TensorRSField.scalar0 (S n).toCcTensor.toSection = (f n).val :=
    SmoothCcTensor.scalar0_ofScalar g (f n).val (f n).val.contMDiff (f n).property
  have h := scalarGlobalGradient_core_tendsto g (coreNormH1 g α) S hS
  dsimp only at h
  simp_rw [hsc] at h
  let err := fun n x => Real.sqrt (g.inner x
    (gradFun g (f n).val x - scalarGlobalGradient g (coreNormH1 g α) x)
    (gradFun g (f n).val x - scalarGlobalGradient g (coreNormH1 g α) x))
  have hl : Tendsto (fun n => eLpNorm (err n - (0 : M → ℝ)) 2
      (riemannianVolumeMeasure I M g)) atTop (𝓝 0) := by
    simpa only [sub_zero] using h.2.2.1
  obtain ⟨σ, hσ, hp⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    hl).exists_seq_tendsto_ae
  filter_upwards [hp] with x hx
  have hv : Tendsto (fun n => gradFun g (f (σ n)).val x) atTop
      (𝓝 (CovectorWeakNorm.normGradient g α.val x)) :=
    ((CovectorWeakNorm.tendsto_grad_regularizedNorm g α.val x).comp normEpsilon_tendsto).comp
      hσ.tendsto_atTop
  have hd := hv.sub_const (scalarGlobalGradient g (coreNormH1 g α) x)
  let d := CovectorWeakNorm.normGradient g α.val x - scalarGlobalGradient g (coreNormH1 g α) x
  have hi := ((g.inner x).continuous₂.tendsto (d, d)).comp (hd.prodMk_nhds hd)
  have he : Tendsto (fun n => err (σ n) x) atTop (𝓝 (Real.sqrt (g.inner x d d))) := by
    convert hi.sqrt using 1 <;> rfl
  have hz : Real.sqrt (g.inner x d d) = 0 := tendsto_nhds_unique he hx
  have hd0 : d = 0 := by
    by_contra hn
    have hpos := g.pos x d hn
    exact (Real.sqrt_pos.mpr hpos).ne' hz
  exact (sub_eq_zero.mp hd0).symm

/-- Coefficient-one Kato holds for the canonical global gradient of the compact norm. -/
theorem coreNormH1_kato (g : SmoothRiemannianMetric I M)
    (α : compactForms (I := I) (M := M) 1) :
    ∀ᵐ x ∂(riemannianVolumeMeasure I M g),
      g.inner x (scalarGlobalGradient g (coreNormH1 g α) x)
        (scalarGlobalGradient g (coreNormH1 g α) x) ≤ connectionEnergy g α.val x := by
  filter_upwards [coreNormH1_gradient_ae g α] with x hx
  rw [hx]
  exact CovectorWeakNorm.normGradient_bound g α.val x

/-- The compact covector mass is the original physical integral. -/
theorem oneL2_norm_sq (g : SmoothRiemannianMetric I M)
    (α : compactForms (I := I) (M := M) 1) :
    ‖oneL2 (baseCore g) α‖ ^ 2 =
      ∫ x, normSq g α.val x ∂(riemannianVolumeMeasure I M g) := by
  rw [← real_inner_self_eq_norm_sq, (baseCore_spec g).1.2.2.2.2.2.2.2.1]
  rfl

/-- The lower Ricci input controls the actual compact connection energy. -/
theorem connectionEnergy_integral_le_shifted (g : SmoothRiemannianMetric I M)
    (κ : ℝ) (hRic : RicciLower g κ) (α : compactForms (I := I) (M := M) 1) :
    (∫ x, connectionEnergy g α.val x ∂(riemannianVolumeMeasure I M g)) ≤
      coreEnergy g α.val α.val + κ * ‖oneL2 (baseCore g) α‖ ^ 2 := by
  have hr : ∀ x, -κ * normSq g α.val x ≤ ricciPair g α.val α.val x := by
    intro x
    simpa only [inner_metricSharp, ContinuousLinearMap.coe_coe, normSq, covectorPair,
      ricciPair] using hRic x (metricSharp g x (asCovector α.val x).toLinearMap)
  have hi := integral_mono ((integrable_covectorPair g α α.val).const_mul (-κ))
    (integrable_ricciPair g α α.val) hr
  rw [integral_const_mul] at hi
  change -κ * (∫ x, normSq g α.val x ∂(riemannianVolumeMeasure I M g)) ≤ _ at hi
  rw [← oneL2_norm_sq] at hi
  have he := coreEnergy_eq_connection_add_ricci g α
  linarith

/-- Compact norm lifting has coefficient-one energy with the explicit Ricci shift. -/
theorem coreNormH1_energy_shifted (g : SmoothRiemannianMetric I M)
    (κ : ℝ) (hRic : RicciLower g κ) (α : compactForms (I := I) (M := M) 1) :
    scalarMinimalEnergy g (coreNormH1 g α) (coreNormH1 g α) ≤
      energy (baseCore g) (coreInclusion (baseCore g) α) (coreInclusion (baseCore g) α) +
        κ * ‖oneL2 (baseCore g) α‖ ^ 2 := by
  rw [(baseCore_spec g).2.2.1.2.2.2.2.2.2.2.2.2.2.1]
  exact (coreNormH1_energy_le g α).trans (connectionEnergy_integral_le_shifted g κ hRic α)

/-- The original Hodge graph norm bounds the actual compact scalar H¹ norm. -/
theorem coreNormH1_norm_sq_le (g : SmoothRiemannianMetric I M)
    (κ : ℝ) (hκ : 0 ≤ κ) (hRic : RicciLower g κ)
    (α : compactForms (I := I) (M := M) 1) :
    ‖coreNormH1 g α‖ ^ 2 ≤ (1 + κ) * ‖coreInclusion (baseCore g) α‖ ^ 2 := by
  have hscalar : ‖scalarH1ToL2 g (coreNormH1 g α)‖ = ‖oneL2 (baseCore g) α‖ := by
    rw [scalarH1ToL2_coreNormH1, physicalNorm_norm]
  have hs := norm_scalarH1ToL2_sq_add_scalarMinimalEnergy g (coreNormH1 g α)
  rw [hscalar] at hs
  have hg := (baseCore_spec g).2.2.1.2.2.2.2.2.2.2.2.2.1 (coreInclusion (baseCore g) α)
  have hr := (baseCore_spec g).2.2.1.2.2.2.2.2.1 α
  rw [hr.1] at hg
  have he := coreNormH1_energy_shifted g κ hRic α
  have hE := (baseCore_spec g).2.2.1.2.2.2.2.2.2.2.2.1 (coreInclusion (baseCore g) α)
  nlinarith

/-- Every element of the existing Hodge graph has a genuine whole compact-core approximation. -/
theorem hodgeDomain_core_sequence (g : SmoothRiemannianMetric I M) (u : HodgeDomain g) :
    ∃ α : ℕ → compactForms (I := I) (M := M) 1,
      Tendsto (fun n => coreInclusion (baseCore g) (α n)) atTop (𝓝 u) := by
  have hd := (baseCore_spec g).2.2.1.2.1 u
  obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.mp hd
  choose α hα using hv
  exact ⟨α, hlim.congr' (Eventually.of_forall fun n => (hα n).symm)⟩

/-- Arbitrary minimal Hodge elements have a unique scalar minimal norm with sharp energy.
The proof produces membership by weak compactness of actual compact norms. -/
theorem exists_formNorm_value (g : SmoothRiemannianMetric I M)
    (κ : ℝ) (hκ : 0 ≤ κ) (hRic : RicciLower g κ) (u : HodgeDomain g) :
    ∃ a : ScalarDomain g,
      scalarH1ToL2 g a = physicalNorm g (realize (baseCore g) u) ∧
      scalarMinimalEnergy g a a ≤ energy (baseCore g) u u + κ * ‖realize (baseCore g) u‖ ^ 2 ∧
      ‖a‖ ^ 2 ≤ (1 + κ) * ‖u‖ ^ 2 := by
  obtain ⟨α, hα⟩ := hodgeDomain_core_sequence g u
  let s := fun n => coreNormH1 g (α n)
  obtain ⟨C, hCpos, hC⟩ := (Metric.isBounded_range_of_tendsto _ hα).exists_pos_norm_le
  have hs : ∀ n, ‖s n‖ ≤ Real.sqrt (1 + κ) * C := by
    intro n
    have hc := hC _ (mem_range_self n)
    have hb := coreNormH1_norm_sq_le g κ hκ hRic (α n)
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hCpos.le)).mp
    rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ 1 + κ)]
    exact hb.trans (mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (norm_nonneg _) hCpos.le).mpr hc) (by linarith))
  have hr : Tendsto (fun n => oneL2 (baseCore g) (α n)) atTop
      (𝓝 (realize (baseCore g) u)) := by
    have h := (realize (baseCore g)).continuous.continuousAt.tendsto.comp hα
    exact h.congr' (Eventually.of_forall fun n =>
      ((baseCore_spec g).2.2.1.2.2.2.2.2.1 (α n)).1)
  have hscalar : Tendsto (fun n => scalarH1ToL2 g (s n)) atTop
      (𝓝 (physicalNorm g (realize (baseCore g) u))) := by
    simp only [s, scalarH1ToL2_coreNormH1]
    exact (physicalNorm_lipschitz g).continuous.continuousAt.tendsto.comp hr
  obtain ⟨a, σ, _, ha, _, _, _, _, hdef⟩ :=
    scalarH1_weak_subsequence_of_tendsto_L2 g s (physicalNorm g (realize (baseCore g) u))
      ⟨Real.sqrt (1 + κ) * C, mul_nonneg (Real.sqrt_nonneg _) hCpos.le⟩ hs hscalar
  have hE : scalarMinimalEnergy g a a ≤
      energy (baseCore g) u u + κ * ‖realize (baseCore g) u‖ ^ 2 := by
    have hlow : IsBoundedUnder (· ≥ ·) atTop
        (fun n => ‖s n‖ ^ 2 - ‖scalarH1ToL2 g (s n)‖ ^ 2) := by
      apply isBoundedUnder_of_eventually_ge (a := (0 : ℝ))
      exact Eventually.of_forall fun n => by
        have he := norm_scalarH1ToL2_sq_add_scalarMinimalEnergy g (s n)
        linarith [scalarMinimalEnergy_nonneg g (s n)]
    have hQ : Tendsto (fun n => energy (baseCore g) (coreInclusion (baseCore g) (α n))
        (coreInclusion (baseCore g) (α n)) + κ * ‖oneL2 (baseCore g) (α n)‖ ^ 2) atTop
        (𝓝 (energy (baseCore g) u u + κ * ‖realize (baseCore g) u‖ ^ 2)) := by
      exact (((energy (baseCore g)).continuous₂.tendsto (u, u)).comp
        (hα.prodMk_nhds hα)).add ((hr.norm.pow 2).const_mul κ)
    have hupper : Filter.liminf (fun n => ‖s n‖ ^ 2 - ‖scalarH1ToL2 g (s n)‖ ^ 2)
        atTop ≤ energy (baseCore g) u u + κ * ‖realize (baseCore g) u‖ ^ 2 := by
      apply le_of_forall_pos_le_add
      intro ε hε
      have he := hQ.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))
      apply liminf_le_of_frequently_le _ hlow
      apply Eventually.frequently
      filter_upwards [he] with n hn
      have hnE := norm_scalarH1ToL2_sq_add_scalarMinimalEnergy g (s n)
      have hb := coreNormH1_energy_shifted g κ hRic (α n)
      dsimp only [s] at hnE ⊢
      linarith
    have haE := norm_scalarH1ToL2_sq_add_scalarMinimalEnergy g a
    rw [ha] at haE
    linarith [hdef.trans hupper]
  refine ⟨a, ha, hE, ?_⟩
  have hsE := norm_scalarH1ToL2_sq_add_scalarMinimalEnergy g a
  rw [ha, physicalNorm_norm] at hsE
  have hg := (baseCore_spec g).2.2.1.2.2.2.2.2.2.2.2.2.1 u
  have hnonneg := (baseCore_spec g).2.2.1.2.2.2.2.2.2.2.2.1 u
  nlinarith

/-- The scalar minimal realization is canonical because the native L² projection is injective. -/
def formNorm (g : SmoothRiemannianMetric I M)
    (κ : ℝ) (hκ : 0 ≤ κ) (hRic : RicciLower g κ) (u : HodgeDomain g) : ScalarDomain g :=
  Classical.choose (exists_formNorm_value g κ hκ hRic u)

/-- Scalar realization and the sharp shifted energy and H¹ bounds hold for every native input. -/
theorem formNorm_spec (g : SmoothRiemannianMetric I M)
    (κ : ℝ) (hκ : 0 ≤ κ) (hRic : RicciLower g κ) (u : HodgeDomain g) :
    scalarH1ToL2 g (formNorm g κ hκ hRic u) = physicalNorm g (realize (baseCore g) u) ∧
      scalarMinimalEnergy g (formNorm g κ hκ hRic u) (formNorm g κ hκ hRic u) ≤
        energy (baseCore g) u u + κ * ‖realize (baseCore g) u‖ ^ 2 ∧
      ‖formNorm g κ hκ hRic u‖ ^ 2 ≤ (1 + κ) * ‖u‖ ^ 2 :=
  Classical.choose_spec (exists_formNorm_value g κ hκ hRic u)

/-- On the actual compact core the canonical scalar norm is the literal regularization limit. -/
theorem formNorm_core (g : SmoothRiemannianMetric I M)
    (κ : ℝ) (hκ : 0 ≤ κ) (hRic : RicciLower g κ)
    (α : compactForms (I := I) (M := M) 1) :
    formNorm g κ hκ hRic (coreInclusion (baseCore g) α) = coreNormH1 g α := by
  apply scalarH1ToL2_injective g
  rw [(formNorm_spec g κ hκ hRic _).1, scalarH1ToL2_coreNormH1,
    ((baseCore_spec g).2.2.1.2.2.2.2.2.1 α).1]

/-- No different native scalar value can have the same physical norm realization. -/
theorem formNorm_unique (g : SmoothRiemannianMetric I M)
    (κ : ℝ) (hκ : 0 ≤ κ) (hRic : RicciLower g κ)
    (ν : HodgeDomain g → ScalarDomain g)
    (hν : ∀ u, scalarH1ToL2 g (ν u) = physicalNorm g (realize (baseCore g) u)) :
    ν = formNorm g κ hκ hRic := by
  funext u
  exact scalarH1ToL2_injective g ((hν u).trans (formNorm_spec g κ hκ hRic u).1.symm)


omit [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
private lemma tensor_one_component (g : SmoothRiemannianMetric I M) (x : M)
    (A : TensorRSSpace 0 1 I x) {n : ℕ} (e : Fin n → TangentSpace I x)
    (K : Fin 0 → Fin n) (J : Fin 1 → Fin n) :
    fiberNormSqComponent g x 0 1 A n e K J =
      cotangentToCLM (A (unitZeroSec (I := I) (M := M) x)) (e (J 0)) := by
  have hu :
      (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 0 x).symm
        ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 0) ℝ).compContinuousLinearMap
          (fun i => g.inner x (e (K i)))) = unitZeroSec (I := I) (M := M) x := by
    apply ContinuousMultilinearMap.ext
    intro v
    change (∏ i : Fin 0, g.inner x (e (K i)) (v i)) = 1
    simp
  unfold fiberNormSqComponent
  rw [hu]
  change (A (unitZeroSec (I := I) (M := M) x)) (fun j => e (J j)) =
    (A (unitZeroSec (I := I) (M := M) x)) (fun _ => e (J 0))
  congr 1
  funext j
  exact congrArg (fun i => e (J i)) (Subsingleton.elim j 0)

omit [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
/-- The native one-slot tensor metric is the actual physical covector metric. -/
theorem tensor_one_inner (g : SmoothRiemannianMetric I M) (x : M)
    (A B : TensorRSSpace 0 1 I x) :
    tensorInnerPointwise g 0 1 x (TensorRSSpace.toModel A) (TensorRSSpace.toModel B) =
      covectorPair g x (cotangentToCLM (A (unitZeroSec (I := I) (M := M) x)))
        (cotangentToCLM (B (unitZeroSec (I := I) (M := M) x))) := by
  let e := fun i : Fin (Module.finrank ℝ E) => smoothOrthoFrame g x i x
  have ho (i j : Fin (Module.finrank ℝ E)) :
      g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0 := by
    let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
    exact smoothOrthoFrame_orthonormal_at_center g x i j
  rw [tensorInnerPointwise_eq_sum_componentS_mul g 0 1 x e (smoothOrthoFrameBasis g x)
    rfl (smoothOrthoFrameBasis_apply g x) ho]
  simp only [tensor_one_component, Fintype.sum_unique]
  rw [covectorPair_eq_sum]
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin (Module.finrank ℝ E))) _ _
    (fun _ => rfl)

/-- The selected public compact tensor is literally the original one-form. -/
theorem ccTensorOneForm_baseCore (g : SmoothRiemannianMetric I M)
    (α : compactForms (I := I) (M := M) 1) :
    ccTensorOneForm g ((baseCore g).one α) = asCovector α.val := by
  funext x
  ext v
  have hu : unitZeroSec (I := I) (M := M) x =
      Tensor0SField.one0 (𝕜 := ℝ) (I := I) (M := M) ∞ x := by
    apply ContinuousMultilinearMap.ext
    intro w
    exact (Tensor0SField.one0_apply (I := I) (M := M) ∞ x w).symm
  change (((baseCore g).one α).toSection x (unitZeroSec (I := I) (M := M) x))
    (fun _ => v) = _
  rw [hu]
  exact (baseCore_spec g).1.1 α x (fun _ => v)

/-- The native tensor derivative is the physical covector derivative on the compact core. -/
theorem tensor_one_derivative (g : SmoothRiemannianMetric I M)
    (α : compactForms (I := I) (M := M) 1) (x : M) (v : TangentSpace I x) :
    cotangentToCLM ((tensorCovDerivAt g 0 1 ((baseCore g).one α) x
      (tangentSpaceModelContinuousLinearEquiv (I := I) x v))
      (unitZeroSec (I := I) (M := M) x)) =
        cotangentCov (LeviCivita g) (asCovector α.val) x v := by
  have hθ : MDiffAtCotangent (ccTensorOneForm g ((baseCore g).one α)) x := by
    rw [ccTensorOneForm_baseCore]
    exact (asCovector_contMDiff α.val).contMDiffAt.mdifferentiableAt (by simp)
  have hU : TensorSectionMDiffAt (I := I) 1
      (unitEvalSection (I := I) (M := M) g 1 ((baseCore g).one α)) x :=
    (contMDiff_unitEvalSection g 1 ((baseCore g).one α)).contMDiffAt.mdifferentiableAt
      (by simp)
  ext w
  simpa only [ccTensorOneForm_baseCore] using
    (cotangentCov_eq_tensorCovDerivAt_ccTensor01 g ((baseCore g).one α) hθ hU v w).symm

/-- The actual native covariant derivative pairing agrees with the physical connection pairing. -/
theorem tensor_one_connectionPair (g : SmoothRiemannianMetric I M)
    (α β : compactForms (I := I) (M := M) 1) (x : M) :
    tensorCovDerivPointwiseInner g 0 1 ((baseCore g).one α) ((baseCore g).one β) x =
      connectionPair g α.val β.val x := by
  let e := tangentSpaceModelContinuousLinearEquiv (I := I) x
  let b := (smoothOrthoFrameBasis g x).map e.toLinearEquiv
  have ho (i j : Fin (Module.finrank ℝ E)) :
      TensorMetric.modelInnerAt g x (b i) (b j) = if i = j then (1 : ℝ) else 0 := by
    simp only [b, Module.Basis.map_apply,
      TensorMetric.modelInnerAt_apply, smoothOrthoFrameBasis_apply]
    let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
    exact smoothOrthoFrame_orthonormal_at_center g x i j
  rw [tensorCovDerivPointwiseInner_eq_orthoFrame_diag_sum g 0 1
    ((baseCore g).one α) ((baseCore g).one β) x b ho]
  unfold connectionPair
  apply Finset.sum_congr rfl
  intro i _
  rw [tensor_one_inner]
  simp only [b, Module.Basis.map_apply, smoothOrthoFrameBasis_apply]
  change covectorPair g x
    (cotangentToCLM ((tensorCovDerivAt g 0 1 ((baseCore g).one α) x
      (tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame g x i x)))
      (unitZeroSec (I := I) (M := M) x)))
    (cotangentToCLM ((tensorCovDerivAt g 0 1 ((baseCore g).one β) x
      (tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame g x i x)))
      (unitZeroSec (I := I) (M := M) x))) = _
  rw [tensor_one_derivative, tensor_one_derivative]

/-- The original smooth one-form has a canonical lift into the covariant H¹ completion. -/
def connectionLift (g : SmoothRiemannianMetric I M)
    (α : compactForms (I := I) (M := M) 1) : TensorH1Compl g 0 1 :=
  smoothToTensorH1Compl g 0 1 ⟨(baseCore g).one α⟩

/-- The lift's norm is exactly physical mass plus physical connection energy. -/
theorem connectionLift_norm_sq (g : SmoothRiemannianMetric I M)
    (α : compactForms (I := I) (M := M) 1) :
    ‖connectionLift g α‖ ^ 2 = ‖oneL2 (baseCore g) α‖ ^ 2 +
      ∫ x, connectionEnergy g α.val x ∂(riemannianVolumeMeasure I M g) := by
  rw [connectionLift, smoothToTensorH1Compl_apply, UniformSpace.Completion.norm_coe,
    SmoothCcTensorH1.norm_sq_eq_inner_self, tensorH1Inner_def]
  congr 1
  · rw [← SmoothCcTensor.norm_sq_eq_inner_self]
    exact congrArg (fun t : ℝ => t ^ 2)
      (UniformSpace.Completion.norm_coe ((baseCore g).one α)).symm
  · apply integral_congr_ae
    filter_upwards with x
    exact tensor_one_connectionPair g α α x

/-- The compact Weitzenböck estimate controls the full covariant H¹ lift. -/
theorem connectionLift_norm_sq_le (g : SmoothRiemannianMetric I M)
    (κ : ℝ) (hκ : 0 ≤ κ) (hRic : RicciLower g κ)
    (α : compactForms (I := I) (M := M) 1) :
    ‖connectionLift g α‖ ^ 2 ≤ (1 + κ) * ‖coreInclusion (baseCore g) α‖ ^ 2 := by
  rw [connectionLift_norm_sq]
  have h := connectionEnergy_integral_le_shifted g κ hRic α
  have hE := (baseCore_spec g).2.2.1.2.2.2.2.2.2.2.2.1 (coreInclusion (baseCore g) α)
  have hg := (baseCore_spec g).2.2.1.2.2.2.2.2.2.2.2.2.1 (coreInclusion (baseCore g) α)
  rw [((baseCore_spec g).2.2.1.2.2.2.2.2.1 α).1] at hg
  rw [(baseCore_spec g).2.2.1.2.2.2.2.2.2.2.2.2.2.1] at hg hE
  nlinarith


/-- The actual compact covector lift is linear before its completion extension. -/
def connectionLiftLinear (g : SmoothRiemannianMetric I M) :
    compactForms (I := I) (M := M) 1 →ₗ[ℝ] TensorH1Compl g 0 1 where
  toFun := connectionLift g
  map_add' α β := by
    unfold connectionLift
    rw [← map_add]
    congr 1
    apply SmoothCcTensorH1.ext
    exact map_add (baseCore g).one α β
  map_smul' c α := by
    unfold connectionLift
    rw [← map_smul]
    congr 1
    apply SmoothCcTensorH1.ext
    exact map_smul (baseCore g).one c α

/-- The square-root bound is valid also when the model tangent rank is zero. -/
theorem connectionLift_norm_le (g : SmoothRiemannianMetric I M)
    (κ : ℝ) (hκ : 0 ≤ κ) (hRic : RicciLower g κ)
    (α : compactForms (I := I) (M := M) 1) :
    ‖connectionLift g α‖ ≤ Real.sqrt (1 + κ) * ‖coreInclusion (baseCore g) α‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ 1 + κ)]
  exact connectionLift_norm_sq_le g κ hκ hRic α

/-- The Hodge graph maps continuously to the existing covariant H¹ completion.
This map is built from actual compact tensors and the physical Weitzenböck estimate. -/
def hodgeToConnectionH1 (g : SmoothRiemannianMetric I M) :
    HodgeDomain g →L[ℝ] TensorH1Compl g 0 1 :=
  (connectionLiftLinear g).extendOfNorm (coreInclusion (baseCore g))

/-- The continuous extension agrees with the original compact tensor, with no new representative. -/
theorem hodgeToConnectionH1_core (g : SmoothRiemannianMetric I M)
    (κ : ℝ) (hκ : 0 ≤ κ) (hRic : RicciLower g κ)
    (α : compactForms (I := I) (M := M) 1) :
    hodgeToConnectionH1 g (coreInclusion (baseCore g) α) = connectionLift g α := by
  exact LinearMap.extendOfNorm_eq ((baseCore_spec g).2.2.1.2.1)
    ⟨Real.sqrt (1 + κ), connectionLift_norm_le g κ hκ hRic⟩ α

/-- The completed connection H¹ norm is controlled by the original Hodge graph norm. -/
theorem hodgeToConnectionH1_norm_le (g : SmoothRiemannianMetric I M)
    (κ : ℝ) (hκ : 0 ≤ κ) (hRic : RicciLower g κ) (u : HodgeDomain g) :
    ‖hodgeToConnectionH1 g u‖ ≤ Real.sqrt (1 + κ) * ‖u‖ :=
  LinearMap.norm_extendOfNorm_apply_le ((baseCore_spec g).2.2.1.2.1)
    (Real.sqrt (1 + κ)) (connectionLift_norm_le g κ hκ hRic) u

/-- The continuous H¹ bridge commutes with the original physical L² realization. -/
theorem hodgeToConnectionH1_realize (g : SmoothRiemannianMetric I M)
    (κ : ℝ) (hκ : 0 ≤ κ) (hRic : RicciLower g κ) (u : HodgeDomain g) :
    TensorH1ComplToTensorL2 g 0 1 (hodgeToConnectionH1 g u) = realize (baseCore g) u := by
  refine ((baseCore_spec g).2.2.1.2.1).induction_on u
    (isClosed_eq ((TensorH1ComplToTensorL2 g 0 1).continuous.comp
      (hodgeToConnectionH1 g).continuous) (realize (baseCore g)).continuous) ?_
  intro α
  rw [hodgeToConnectionH1_core g κ hκ hRic, connectionLift,
    TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe,
    ((baseCore_spec g).2.2.1.2.2.2.2.2.1 α).1]
  rfl

/-- Every original Hodge-core approximation converges in the native covariant H¹ space. -/
theorem hodgeToConnectionH1_core_tendsto (g : SmoothRiemannianMetric I M)
    (κ : ℝ) (hκ : 0 ≤ κ) (hRic : RicciLower g κ)
    (u : HodgeDomain g) (α : ℕ → compactForms (I := I) (M := M) 1)
    (hα : Tendsto (fun n => coreInclusion (baseCore g) (α n)) atTop (𝓝 u)) :
    Tendsto (fun n => connectionLift g (α n)) atTop (𝓝 (hodgeToConnectionH1 g u)) := by
  have h := (hodgeToConnectionH1 g).continuous.continuousAt.tendsto.comp hα
  exact h.congr' (Eventually.of_forall fun n =>
    hodgeToConnectionH1_core g κ hκ hRic (α n))


/-- The completed physical norm satisfies its actual pointwise triangle inequality. -/
theorem physicalNorm_add_le (g : SmoothRiemannianMetric I M) (u v : CovectorL2 g) :
    ∀ᵐ x ∂(riemannianVolumeMeasure I M g),
      physicalNorm g (u + v) x ≤ physicalNorm g u x + physicalNorm g v x := by
  have h := physicalNorm_sub_le g (u + v) v
  simp only [add_sub_cancel_right] at h
  filter_upwards [h] with x hx
  linarith

/-- Radial alignment uniquely determines a covector when the scalar test is dominated by its norm.
The proof uses the physical norm triangle inequality and strict Hilbert convexity. -/
theorem aligned_unique (g : SmoothRiemannianMetric I M) (u w₁ w₂ : CovectorL2 g)
    (f : ScalarL2 g)
    (hf : ∀ᵐ x ∂(riemannianVolumeMeasure I M g), 0 ≤ f x ∧ f x ≤ physicalNorm g u x)
    (h₁ : Aligned g (physicalNorm g) u w₁ f)
    (h₂ : Aligned g (physicalNorm g) u w₂ f) : w₁ = w₂ := by
  let μ := riemannianVolumeMeasure I M g
  let d : ScalarL2 g := (2 : ℝ) • f - physicalNorm g (w₁ + w₂)
  have hd : ∀ᵐ x ∂μ, 0 ≤ d x := by
    filter_upwards [physicalNorm_add_le g w₁ w₂, Lp.coeFn_sub ((2 : ℝ) • f)
      (physicalNorm g (w₁ + w₂)), Lp.coeFn_smul (2 : ℝ) f] with x ht hs hm
    rw [h₁.1, h₂.1] at ht
    change 0 ≤ ((2 : ℝ) • f - physicalNorm g (w₁ + w₂)) x
    rw [hs, Pi.sub_apply, hm, Pi.smul_apply, smul_eq_mul]
    linarith
  have hi : Integrable (fun x => physicalNorm g u x * d x) μ := by
    simpa only [Real.inner_apply] using L2.integrable_inner (𝕜 := ℝ) (physicalNorm g u) d
  have hnonneg : 0 ≤ᵐ[μ] (fun x => physicalNorm g u x * d x) := by
    filter_upwards [physicalNorm_nonneg g u, hd] with x hu hx
    exact mul_nonneg hu hx
  have hz : (∫ x, physicalNorm g u x * d x ∂μ) = 0 := by
    have hlow := integral_nonneg_of_ae hnonneg
    have he : (∫ x, physicalNorm g u x * d x ∂μ) =
        2 * ⟪physicalNorm g u, f⟫_ℝ - ⟪physicalNorm g u, physicalNorm g (w₁ + w₂)⟫_ℝ := by
      rw [show (∫ x, physicalNorm g u x * d x ∂μ) = ⟪physicalNorm g u, d⟫_ℝ by
        rw [L2.inner_def]; simp only [Real.inner_apply]; rfl]
      dsimp only [d]
      rw [inner_sub_right, inner_smul_right]
    have hc := (physicalNorm_integrated_cauchy g u (w₁ + w₂)).2
    have hp : (∫ x, physicalNorm g u x * physicalNorm g (w₁ + w₂) x ∂μ) =
        ⟪physicalNorm g u, physicalNorm g (w₁ + w₂)⟫_ℝ := by
      rw [L2.inner_def]
      simp only [Real.inner_apply]
      rfl
    rw [hp, inner_add_right, h₁.2, h₂.2] at hc
    linarith
  have hprod := (integral_eq_zero_iff_of_nonneg_ae hnonneg hi).mp hz
  have heq : physicalNorm g (w₁ + w₂) = (2 : ℝ) • f := by
    apply Lp.ext
    filter_upwards [hprod, hd, hf, physicalNorm_nonneg g (w₁ + w₂),
      Lp.coeFn_sub ((2 : ℝ) • f) (physicalNorm g (w₁ + w₂)),
      Lp.coeFn_smul (2 : ℝ) f] with x hp hdx hfx hn hs hm
    change physicalNorm g u x * d x = 0 at hp
    change 0 ≤ ((2 : ℝ) • f - physicalNorm g (w₁ + w₂)) x at hdx
    dsimp only [d] at hp
    rw [hs, Pi.sub_apply, hm, Pi.smul_apply, smul_eq_mul] at hp hdx
    rw [hm, Pi.smul_apply, smul_eq_mul]
    by_cases hu : physicalNorm g u x = 0
    · rw [hu] at hfx
      have hfx0 : f x = 0 := le_antisymm hfx.2 hfx.1
      rw [hfx0] at hdx ⊢
      linarith
    · have hz' := (mul_eq_zero.mp hp).resolve_left hu
      linarith
  have hn : ‖w₁ + w₂‖ ^ 2 = 4 * ‖f‖ ^ 2 := by
    rw [← physicalNorm_norm g (w₁ + w₂), heq, norm_smul, Real.norm_eq_abs]
    norm_num
    ring
  have hw₁ : ‖w₁‖ = ‖f‖ := by rw [← physicalNorm_norm g w₁, h₁.1]
  have hw₂ : ‖w₂‖ = ‖f‖ := by rw [← physicalNorm_norm g w₂, h₂.1]
  rw [norm_add_sq_real, hw₁, hw₂] at hn
  have hz' : ‖w₁ - w₂‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, hw₁, hw₂]
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz'))

/-- Uniqueness of a radial ideal test holds inside the original minimal Hodge domain. -/
theorem ideal_test_unique (g : SmoothRiemannianMetric I M)
    (u w₁ w₂ : HodgeDomain g) (b : ScalarDomain g)
    (hb : ∀ᵐ x ∂(riemannianVolumeMeasure I M g),
      0 ≤ scalarH1ToL2 g b x ∧ scalarH1ToL2 g b x ≤ physicalNorm g (realize (baseCore g) u) x)
    (h₁ : Aligned g (physicalNorm g) (realize (baseCore g) u) (realize (baseCore g) w₁)
      (scalarH1ToL2 g b))
    (h₂ : Aligned g (physicalNorm g) (realize (baseCore g) u) (realize (baseCore g) w₂)
      (scalarH1ToL2 g b)) : w₁ = w₂ := by
  apply (baseCore_spec g).2.2.1.2.2.1
  exact aligned_unique g _ _ _ _ hb h₁ h₂


omit [IsManifold I ∞ M] [T2Space M] [I.Boundaryless] [BoundarylessManifold I M] in
/-- The actual real manifold admits a countable orthonormal-frame cover when nonempty. -/
theorem exists_frame_centers [Nonempty M] :
    ∃ c : ℕ → M, ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := I) (c n) := by
  classical
  obtain ⟨s, hs, hcover⟩ := isLindelof_univ.elim_countable_subcover
    (fun a : M => smoothOrthoOpen (I := I) a) (fun a => smoothOrthoOpen_open a)
    (fun x _ => mem_iUnion.mpr ⟨x, mem_smoothOrthoOpen x⟩)
  have hne : s.Nonempty := by
    obtain ⟨x⟩ := ‹Nonempty M›
    obtain ⟨y, hy⟩ := mem_iUnion.mp (hcover (mem_univ x))
    obtain ⟨hy, _⟩ := mem_iUnion.mp hy
    exact ⟨y, hy⟩
  obtain ⟨c, hc⟩ := hs.exists_eq_range hne
  refine ⟨c, fun x => ?_⟩
  obtain ⟨y, hy⟩ := mem_iUnion.mp (hcover (mem_univ x))
  obtain ⟨hy, hx⟩ := mem_iUnion.mp hy
  rw [hc] at hy
  obtain ⟨n, rfl⟩ := hy
  exact ⟨n, hx⟩

/-- Finite real coordinates refer to actual orthonormal frames, not a trivial-bundle assumption. -/
abbrev FiberCoordinates := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- The least chart center covering a point selects its physical orthonormal frame. -/
def frameIndex (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := I) (c n))
    (x : M) : ℕ := by
  classical
  exact Nat.find (hc x)

omit [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
/-- The selected frame is orthonormal in the original metric, also in rank zero. -/
theorem selected_frame_orthonormal (g : SmoothRiemannianMetric I M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := I) (c n))
    (x : M) (i j : Fin (Module.finrank ℝ E)) :
    g.inner x (smoothOrthoFrame g (c (frameIndex c hc x)) i x)
      (smoothOrthoFrame g (c (frameIndex c hc x)) j x) =
        if i = j then (1 : ℝ) else 0 := by
  classical
  let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
  apply smoothOrthoFrame_orthonormal
  exact interior_subset (Nat.find_spec (hc x))

/-- Covector coordinates in the selected physical frame. -/
def fiberCoordinates (g : SmoothRiemannianMetric I M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := I) (c n)) (x : M) :
    (TangentSpace I x →L[ℝ] ℝ) →ₗ[ℝ] FiberCoordinates (E := E) where
  toFun a := WithLp.toLp 2 (fun i => a (smoothOrthoFrame g (c (frameIndex c hc x)) i x))
  map_add' a b := by ext i; rfl
  map_smul' t a := by ext i; rfl

omit [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
/-- Euclidean coordinate pairing is exactly the physical metric pairing. -/
theorem fiberCoordinates_inner (g : SmoothRiemannianMetric I M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := I) (c n))
    (x : M) (a b : TangentSpace I x →L[ℝ] ℝ) :
    ⟪fiberCoordinates g c hc x a, fiberCoordinates g c hc x b⟫_ℝ = covectorPair g x a b := by
  have hp : covectorPair g x a b = g.inner x (metricSharp g x a.toLinearMap)
      (metricSharp g x b.toLinearMap) := (inner_metricSharp g x a.toLinearMap _).symm
  rw [hp, g_inner_eq_orthonormal_parseval_sum g x _ _
    (fun i => smoothOrthoFrame g (c (frameIndex c hc x)) i x)
    (selected_frame_orthonormal g c hc x), PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_metricSharp, g.symm, inner_metricSharp]
  change b _ * a _ = a _ * b _
  exact mul_comm _ _

omit [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
/-- Actual core coordinates are measurable despite the countable frame selection. -/
theorem measurable_coreCoordinates (g : SmoothRiemannianMetric I M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := I) (c n))
    (α : DifferentialForm I M 1) :
    Measurable (fun x => fiberCoordinates g c hc x (asCovector α x)) := by
  classical
  change Measurable (fun x => WithLp.toLp 2 (fun i =>
    asCovector α x (smoothOrthoFrame g (c (Nat.find (hc x))) i x)))
  apply Measurable.find
    (f := fun n x => WithLp.toLp 2 (fun i : Fin (Module.finrank ℝ E) =>
      asCovector α x (smoothOrthoFrame g (c n) i x)))
    (p := fun n x => x ∈ smoothOrthoOpen (I := I) (c n))
  · intro n
    apply (PiLp.continuous_toLp 2 (fun _ : Fin (Module.finrank ℝ E) => ℝ)).measurable.comp
    apply Measurable.of_eval
    intro i
    let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
    exact (cotangentCov_pairing_contMDiff (asCovector_contMDiff α)
      (smoothOrthoFrame_smooth g (c n) i)).continuous.measurable
  · exact fun n => (smoothOrthoOpen_open (I := I) (c n)).measurableSet

omit [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
/-- Core coordinate length is the literal physical norm. -/
theorem coreCoordinates_norm (g : SmoothRiemannianMetric I M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := I) (c n))
    (α : DifferentialForm I M 1) (x : M) :
    ‖fiberCoordinates g c hc x (asCovector α x)‖ = coreNorm g α x := by
  have h := fiberCoordinates_inner g c hc x (asCovector α x) (asCovector α x)
  rw [real_inner_self_eq_norm_sq] at h
  rw [coreNorm, normSq, ← h, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]

omit [I.Boundaryless] [BoundarylessManifold I M] in
/-- The original compact covector has square-integrable genuine physical coordinates. -/
theorem coreCoordinates_memLp (g : SmoothRiemannianMetric I M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := I) (c n))
    (α : compactForms (I := I) (M := M) 1) :
    MemLp (fun x => fiberCoordinates g c hc x (asCovector α.val x)) 2
      (riemannianVolumeMeasure I M g) := by
  apply (coreNorm_memLp g α).mono (measurable_coreCoordinates g c hc α.val).aestronglyMeasurable
  filter_upwards with x
  rw [coreCoordinates_norm, Real.norm_eq_abs]
  exact le_abs_self _


/-- The compact core has a linear realization in genuine measurable frame coordinates. -/
def coreCoordinateLp (g : SmoothRiemannianMetric I M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := I) (c n)) :
    compactForms (I := I) (M := M) 1 →ₗ[ℝ]
      Lp (FiberCoordinates (E := E)) 2 (riemannianVolumeMeasure I M g) where
  toFun α := (coreCoordinates_memLp g c hc α).toLp _
  map_add' α β := by
    rw [← MemLp.toLp_add]
    apply MemLp.toLp_congr
    filter_upwards with x
    rw [show asCovector (α + β).val x = asCovector α.val x + asCovector β.val x from
      congrFun (asCovector_add_form α.val β.val) x, map_add]
    rfl
  map_smul' t α := by
    rw [← MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    filter_upwards with x
    have h : asCovector (t • α).val x = t • asCovector α.val x := by
      change asCovector (t • α.val) x = t • asCovector α.val x
      ext v
      simp only [asCovector_apply, DifferentialForm.smul_apply,
        ContinuousAlternatingMap.smul_apply, smul_apply]
    rw [h, map_smul]
    rfl

/-- Core coordinate pairings recover the same physical covector Hilbert pairing. -/
theorem coreCoordinateLp_inner (g : SmoothRiemannianMetric I M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := I) (c n))
    (α β : compactForms (I := I) (M := M) 1) :
    ⟪coreCoordinateLp g c hc α, coreCoordinateLp g c hc β⟫_ℝ =
      ⟪oneL2 (baseCore g) α, oneL2 (baseCore g) β⟫_ℝ := by
  rw [L2.inner_def, (baseCore_spec g).1.2.2.2.2.2.2.2.1]
  apply integral_congr_ae
  filter_upwards [(coreCoordinates_memLp g c hc α).coeFn_toLp,
    (coreCoordinates_memLp g c hc β).coeFn_toLp] with x ha hb
  change ⟪((coreCoordinates_memLp g c hc α).toLp _) x,
    ((coreCoordinates_memLp g c hc β).toLp _) x⟫_ℝ = _
  rw [ha, hb]
  exact fiberCoordinates_inner g c hc x _ _

/-- No mass is lost by the coordinate realization, including in rank zero. -/
theorem coreCoordinateLp_norm (g : SmoothRiemannianMetric I M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := I) (c n))
    (α : compactForms (I := I) (M := M) 1) :
    ‖coreCoordinateLp g c hc α‖ = ‖oneL2 (baseCore g) α‖ := by
  have h := coreCoordinateLp_inner g c hc α α
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (coreCoordinateLp g c hc α), norm_nonneg (oneL2 (baseCore g) α)]

/-- The completed native covector is realized by actual physical frame coefficient classes. -/
def covectorCoordinates (g : SmoothRiemannianMetric I M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := I) (c n)) :
    CovectorL2 g →L[ℝ] Lp (FiberCoordinates (E := E)) 2 (riemannianVolumeMeasure I M g) :=
  (coreCoordinateLp g c hc).extendOfNorm (oneL2 (baseCore g))

/-- The coordinate extension keeps the literal original compact covector. -/
theorem covectorCoordinates_core (g : SmoothRiemannianMetric I M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := I) (c n))
    (α : compactForms (I := I) (M := M) 1) :
    covectorCoordinates g c hc (oneL2 (baseCore g) α) = coreCoordinateLp g c hc α := by
  exact LinearMap.extendOfNorm_eq (oneL2_dense g)
    ⟨1, fun β => by rw [one_mul, coreCoordinateLp_norm]⟩ α

/-- The extension is a physical isometry, not a new definition of the original norm. -/
theorem covectorCoordinates_norm (g : SmoothRiemannianMetric I M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := I) (c n))
    (u : CovectorL2 g) : ‖covectorCoordinates g c hc u‖ = ‖u‖ := by
  refine (oneL2_dense g).induction_on u
    (isClosed_eq (covectorCoordinates g c hc).continuous.norm continuous_norm) ?_
  intro α
  rw [covectorCoordinates_core, coreCoordinateLp_norm]


omit [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
/-- Every selected frame gives an actual basis of the original tangent fiber. -/
theorem exists_selected_frame_basis (g : SmoothRiemannianMetric I M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := I) (c n)) (x : M) :
    ∃ b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x),
      ∀ i, b i = smoothOrthoFrame g (c (frameIndex c hc x)) i x := by
  classical
  let v := fun i => smoothOrthoFrame g (c (frameIndex c hc x)) i x
  have hli : LinearIndependent ℝ v := by
    rw [linearIndependent_iff']
    intro s a hsum k hk
    have hzero := congrArg (g.inner x (v k)) hsum
    rw [map_sum, map_zero] at hzero
    simp only [map_smul, smul_eq_mul, v, selected_frame_orthonormal] at hzero
    rw [Finset.sum_eq_single_of_mem k hk] at hzero
    · simpa using hzero
    · intro j _ hj
      simp only [ite_eq_right (Ne.symm hj), mul_zero]
  have hcard : Fintype.card (Fin (Module.finrank ℝ E)) =
      Module.finrank ℝ (TangentSpace I x) := by rw [Fintype.card_fin]; rfl
  refine ⟨basisOfLinearIndependentOfCardEqFinrank' v hli hcard, ?_⟩
  intro i
  rw [coe_basisOfLinearIndependentOfCardEqFinrank']

/-- The physical covariant derivative has finite orthonormal coefficient values. -/
abbrev ConnectionCoordinates :=
  EuclideanSpace ℝ (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E))

/-- Both derivative slots use the SAME selected physical frame. -/
def coreDerivativeCoordinates (g : SmoothRiemannianMetric I M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := I) (c n))
    (α : DifferentialForm I M 1) (x : M) : ConnectionCoordinates (E := E) :=
  WithLp.toLp 2 (fun ij => (cotangentCov (LeviCivita g)).toFun (asCovector α) x
    (smoothOrthoFrame g (c (frameIndex c hc x)) ij.1 x)
    (smoothOrthoFrame g (c (frameIndex c hc x)) ij.2 x))

/-- Actual connection coefficient squares equal the invariant connection energy. -/
theorem coreDerivativeCoordinates_norm_sq (g : SmoothRiemannianMetric I M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := I) (c n))
    (α : compactForms (I := I) (M := M) 1) (x : M) :
    ‖coreDerivativeCoordinates g c hc α.val x‖ ^ 2 = connectionEnergy g α.val x := by
  classical
  obtain ⟨b, hb⟩ := exists_selected_frame_basis g c hc x
  let e := tangentSpaceModelContinuousLinearEquiv (I := I) x
  let bm := b.map e.toLinearEquiv
  have ho (i j : Fin (Module.finrank ℝ E)) :
      modelInnerAt g x (bm i) (bm j) = if i = j then (1 : ℝ) else 0 := by
    simp only [bm, Module.Basis.map_apply, modelInnerAt_apply, hb]
    exact selected_frame_orthonormal g c hc x i j
  have he := tensorCovDerivPointwiseInner_eq_orthoFrame_diag_sum g 0 1
    ((baseCore g).one α) ((baseCore g).one α) x bm ho
  rw [tensor_one_connectionPair] at he
  change connectionEnergy g α.val x = _ at he
  rw [he, ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [tensor_one_inner]
  simp only [bm, Module.Basis.map_apply, hb]
  change _ = covectorPair g x
    (cotangentToCLM ((tensorCovDerivAt g 0 1 ((baseCore g).one α) x
      (tangentSpaceModelContinuousLinearEquiv (I := I) x
        (smoothOrthoFrame g (c (frameIndex c hc x)) i x))) (unitZeroSec (I := I) x)))
    (cotangentToCLM ((tensorCovDerivAt g 0 1 ((baseCore g).one α) x
      (tangentSpaceModelContinuousLinearEquiv (I := I) x
        (smoothOrthoFrame g (c (frameIndex c hc x)) i x))) (unitZeroSec (I := I) x)))
  rw [tensor_one_derivative]
  have hi := fiberCoordinates_inner g c hc x
    ((cotangentCov (LeviCivita g)).toFun (asCovector α.val) x
      (smoothOrthoFrame g (c (frameIndex c hc x)) i x))
    ((cotangentCov (LeviCivita g)).toFun (asCovector α.val) x
      (smoothOrthoFrame g (c (frameIndex c hc x)) i x))
  rw [← hi, PiLp.inner_apply]
  rfl

omit [SigmaCompactSpace M] [I.Boundaryless] in
/-- The physical covariant derivative coefficients are measurable on the actual manifold. -/
theorem measurable_coreDerivativeCoordinates (g : SmoothRiemannianMetric I M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := I) (c n))
    (α : DifferentialForm I M 1) : Measurable (coreDerivativeCoordinates g c hc α) := by
  classical
  change Measurable (fun x => WithLp.toLp 2
    (fun ij : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) =>
    (cotangentCov (LeviCivita g)).toFun (asCovector α) x
      (smoothOrthoFrame g (c (Nat.find (hc x))) ij.1 x)
      (smoothOrthoFrame g (c (Nat.find (hc x))) ij.2 x)))
  apply Measurable.find
    (f := fun n x => WithLp.toLp 2
      (fun ij : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) =>
        (cotangentCov (LeviCivita g)).toFun (asCovector α) x
          (smoothOrthoFrame g (c n) ij.1 x) (smoothOrthoFrame g (c n) ij.2 x)))
    (p := fun n x => x ∈ smoothOrthoOpen (I := I) (c n))
  · intro n
    apply (PiLp.continuous_toLp 2 (fun _ :
      Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) => ℝ)).measurable.comp
    apply Measurable.of_eval
    intro ij
    let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt ij.1.isLt)⟩
    exact (cotangentCov_double_apply_smooth (LeviCivita g) (asCovector_contMDiff α)
      ⟨_, smoothOrthoFrame_smooth g (c n) ij.1⟩
      ⟨_, smoothOrthoFrame_smooth g (c n) ij.2⟩).continuous.measurable
  · exact fun n => (smoothOrthoOpen_open (I := I) (c n)).measurableSet

/-- Physical compact connection energy gives the genuine L² derivative coefficients. -/
theorem coreDerivativeCoordinates_memLp (g : SmoothRiemannianMetric I M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := I) (c n))
    (α : compactForms (I := I) (M := M) 1) :
    MemLp (coreDerivativeCoordinates g c hc α.val) 2 (riemannianVolumeMeasure I M g) := by
  rw [memLp_two_iff_integrable_sq_norm
    (measurable_coreDerivativeCoordinates g c hc α.val).aestronglyMeasurable]
  simp_rw [coreDerivativeCoordinates_norm_sq]
  exact integrable_connectionPair g α α


/-- The norm of actual coordinate representatives is the already fixed physical norm. -/
theorem covectorCoordinates_physicalNorm (g : SmoothRiemannianMetric I M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := I) (c n))
    (u : CovectorL2 g) :
    ∀ᵐ x ∂(riemannianVolumeMeasure I M g),
      ‖covectorCoordinates g c hc u x‖ = physicalNorm g u x := by
  let N : CovectorL2 g → ScalarL2 g := fun u =>
    lipschitzWith_one_norm.compLp (norm_zero : ‖(0 : FiberCoordinates (E := E))‖ = 0)
      (covectorCoordinates g c hc u)
  have hN : N = physicalNorm g := by
    apply physicalNorm_unique g N
      ((lipschitzWith_one_norm.continuous_compLp (norm_zero :
        ‖(0 : FiberCoordinates (E := E))‖ = 0)).comp (covectorCoordinates g c hc).continuous)
    intro α
    apply Lp.ext
    have hcore := covectorCoordinates_core g c hc α
    filter_upwards [lipschitzWith_one_norm.coeFn_compLp
      (norm_zero : ‖(0 : FiberCoordinates (E := E))‖ = 0)
      (covectorCoordinates g c hc (oneL2 (baseCore g) α)),
      (coreCoordinates_memLp g c hc α).coeFn_toLp, coreNormL2_ae g α] with x hn ha hb
    change N (oneL2 (baseCore g) α) x = _
    rw [hn, Function.comp_apply, hcore, hb]
    change ‖((coreCoordinates_memLp g c hc α).toLp _) x‖ = _
    rw [ha, coreCoordinates_norm]
  have h := lipschitzWith_one_norm.coeFn_compLp
    (norm_zero : ‖(0 : FiberCoordinates (E := E))‖ = 0) (covectorCoordinates g c hc u)
  change N u =ᵐ[_] _ at h
  rw [hN] at h
  exact h.symm

/-- The physical covariant derivative is linear on the exact compact form core. -/
def coreDerivativeLp (g : SmoothRiemannianMetric I M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := I) (c n)) :
    compactForms (I := I) (M := M) 1 →ₗ[ℝ]
      Lp (ConnectionCoordinates (E := E)) 2 (riemannianVolumeMeasure I M g) where
  toFun α := (coreDerivativeCoordinates_memLp g c hc α).toLp _
  map_add' α β := by
    rw [← MemLp.toLp_add]
    apply MemLp.toLp_congr
    filter_upwards with x
    ext ij
    change ((cotangentCov (LeviCivita g)).toFun (asCovector (α.val + β.val)) x _ _) = _
    rw [cotangentCov_add_form]
    rfl
  map_smul' t α := by
    rw [← MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    filter_upwards with x
    have hα : asCovector (t • α.val) = t • asCovector α.val := by
      funext y
      ext v
      simp only [asCovector_apply, DifferentialForm.smul_apply,
        ContinuousAlternatingMap.smul_apply, Pi.smul_apply, smul_apply]
    have hd := (cotangentCov (LeviCivita g)).isCovariantDerivativeOnUniv.smul_const t
      ((asCovector_contMDiff α.val).mdifferentiable (by simp) x) (mem_univ x)
    ext ij
    change ((cotangentCov (LeviCivita g)).toFun (asCovector (t • α.val)) x _ _) = _
    rw [hα, hd]
    rfl

/-- The completed derivative's core norm is the literal physical connection integral. -/
theorem coreDerivativeLp_norm_sq (g : SmoothRiemannianMetric I M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := I) (c n))
    (α : compactForms (I := I) (M := M) 1) :
    ‖coreDerivativeLp g c hc α‖ ^ 2 =
      ∫ x, connectionEnergy g α.val x ∂(riemannianVolumeMeasure I M g) := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(coreDerivativeCoordinates_memLp g c hc α).coeFn_toLp] with x ha
  change ⟪((coreDerivativeCoordinates_memLp g c hc α).toLp _) x,
    ((coreDerivativeCoordinates_memLp g c hc α).toLp _) x⟫_ℝ = _
  rw [ha, real_inner_self_eq_norm_sq, coreDerivativeCoordinates_norm_sq]

/-- The derivative coordinate map has a geometric Hodge-graph bound. -/
theorem coreDerivativeLp_norm_le (g : SmoothRiemannianMetric I M)
    (κ : ℝ) (hκ : 0 ≤ κ) (hRic : RicciLower g κ)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := I) (c n))
    (α : compactForms (I := I) (M := M) 1) :
    ‖coreDerivativeLp g c hc α‖ ≤ Real.sqrt (1 + κ) * ‖coreInclusion (baseCore g) α‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ 1 + κ), coreDerivativeLp_norm_sq]
  have h := connectionLift_norm_sq_le g κ hκ hRic α
  rw [connectionLift_norm_sq] at h
  linarith [sq_nonneg ‖oneL2 (baseCore g) α‖]

/-- The native Hodge graph has actual L² covariant-derivative coefficient representatives. -/
def covariantCoordinates (g : SmoothRiemannianMetric I M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := I) (c n)) :
    HodgeDomain g →L[ℝ] Lp (ConnectionCoordinates (E := E)) 2
      (riemannianVolumeMeasure I M g) :=
  (coreDerivativeLp g c hc).extendOfNorm (coreInclusion (baseCore g))

/-- Every compact derivative is retained by the native completion map. -/
theorem covariantCoordinates_core (g : SmoothRiemannianMetric I M)
    (κ : ℝ) (hκ : 0 ≤ κ) (hRic : RicciLower g κ)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := I) (c n))
    (α : compactForms (I := I) (M := M) 1) :
    covariantCoordinates g c hc (coreInclusion (baseCore g) α) = coreDerivativeLp g c hc α :=
  LinearMap.extendOfNorm_eq ((baseCore_spec g).2.2.1.2.1)
    ⟨Real.sqrt (1 + κ), coreDerivativeLp_norm_le g κ hκ hRic c hc⟩ α

/-- Covariant coefficients converge along every original Hodge-core approximation. -/
theorem covariantCoordinates_core_tendsto (g : SmoothRiemannianMetric I M)
    (κ : ℝ) (hκ : 0 ≤ κ) (hRic : RicciLower g κ)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := I) (c n))
    (u : HodgeDomain g) (α : ℕ → compactForms (I := I) (M := M) 1)
    (hα : Tendsto (fun n => coreInclusion (baseCore g) (α n)) atTop (𝓝 u)) :
    Tendsto (fun n => coreDerivativeLp g c hc (α n)) atTop
      (𝓝 (covariantCoordinates g c hc u)) := by
  have h := (covariantCoordinates g c hc).continuous.continuousAt.tendsto.comp hα
  exact h.congr' (Eventually.of_forall fun n =>
    covariantCoordinates_core g κ hκ hRic c hc (α n))


/-- The accepted physical exterior/trace estimate bounds Hodge energy by connection energy. -/
theorem coreEnergy_le_connectionEnergy (g : SmoothRiemannianMetric I M)
    (α : compactForms (I := I) (M := M) 1) :
    coreEnergy g α.val α.val ≤ ((Module.finrank ℝ E : ℝ) + 2) *
      ∫ x, connectionEnergy g α.val x ∂(riemannianVolumeMeasure I M g) := by
  rw [coreEnergy, ← integral_const_mul]
  apply integral_mono_ae ((coreWeitzenbock g).2.2 α α).1
    ((integrable_connectionPair g α α).const_mul _)
  filter_upwards with x
  have h := connectionControlsFormEnergy g α.val x
  change _ + deltaOne g α.val x * deltaOne g α.val x ≤
    ((Module.finrank ℝ E : ℝ) + 2) * connectionEnergy g α.val x
  nlinarith [h.1, h.2]

/-- The reverse compact-core estimate needs no Ricci upper bound or compact manifold. -/
theorem coreInclusion_norm_le_connectionLift (g : SmoothRiemannianMetric I M)
    (α : compactForms (I := I) (M := M) 1) :
    ‖coreInclusion (baseCore g) α‖ ≤ Real.sqrt ((Module.finrank ℝ E : ℝ) + 2) *
      ‖connectionLift g α‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), connectionLift_norm_sq]
  have hg := (baseCore_spec g).2.2.1.2.2.2.2.2.2.2.2.2.1 (coreInclusion (baseCore g) α)
  rw [((baseCore_spec g).2.2.1.2.2.2.2.2.1 α).1,
    (baseCore_spec g).2.2.1.2.2.2.2.2.2.2.2.2.2.1] at hg
  have h := coreEnergy_le_connectionEnergy g α
  have hp : 0 ≤ (Module.finrank ℝ E : ℝ) * ‖oneL2 (baseCore g) α‖ ^ 2 :=
    mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  nlinarith [sq_nonneg ‖oneL2 (baseCore g) α‖]

/-- The actual covector compact core is dense in the existing covariant H¹ completion. -/
theorem connectionLift_dense (g : SmoothRiemannianMetric I M) :
    DenseRange (connectionLiftLinear g) := by
  have h := (UniformSpace.Completion.denseRange_coe :
    DenseRange (fun S : SmoothCcTensorH1 g 0 1 => (S : TensorH1Compl g 0 1)))
  apply h.mono
  rintro _ ⟨S, rfl⟩
  refine ⟨(oneCoreEquiv g).symm S.toCcTensor, ?_⟩
  change smoothToTensorH1Compl g 0 1 _ = _
  rw [smoothToTensorH1Compl_apply]
  congr 1
  apply SmoothCcTensorH1.ext
  exact (oneCoreEquiv g).apply_symm_apply S.toCcTensor

/-- Completeness is supplied by the original physical closed graph theorem. -/
private instance hodgeDomainComplete (g : SmoothRiemannianMetric I M) :
    CompleteSpace (HodgeDomain g) := (baseCore_spec g).2.2.1.1

/-- The canonical reverse map is constructed from the real exterior/trace estimate. -/
def connectionH1ToHodge (g : SmoothRiemannianMetric I M) :
    TensorH1Compl g 0 1 →L[ℝ] HodgeDomain g :=
  (coreInclusion (baseCore g)).extendOfNorm (connectionLiftLinear g)

/-- The reverse map fixes the original compact form, not an arbitrary replacement core. -/
theorem connectionH1ToHodge_core (g : SmoothRiemannianMetric I M)
    (α : compactForms (I := I) (M := M) 1) :
    connectionH1ToHodge g (connectionLift g α) = coreInclusion (baseCore g) α :=
  LinearMap.extendOfNorm_eq (connectionLift_dense g)
    ⟨Real.sqrt ((Module.finrank ℝ E : ℝ) + 2), coreInclusion_norm_le_connectionLift g⟩ α

/-- The original minimal Hodge domain is recovered exactly from its covariant realization. -/
theorem connectionH1ToHodge_leftInverse (g : SmoothRiemannianMetric I M)
    (κ : ℝ) (hκ : 0 ≤ κ) (hRic : RicciLower g κ) (u : HodgeDomain g) :
    connectionH1ToHodge g (hodgeToConnectionH1 g u) = u := by
  refine ((baseCore_spec g).2.2.1.2.1).induction_on u
    (isClosed_eq ((connectionH1ToHodge g).continuous.comp (hodgeToConnectionH1 g).continuous)
      continuous_id) ?_
  intro α
  rw [hodgeToConnectionH1_core g κ hκ hRic, connectionH1ToHodge_core]

/-- Under the actual Ricci lower bound the two existing completions agree in both directions. -/
theorem connectionH1ToHodge_rightInverse (g : SmoothRiemannianMetric I M)
    (κ : ℝ) (hκ : 0 ≤ κ) (hRic : RicciLower g κ) (u : TensorH1Compl g 0 1) :
    hodgeToConnectionH1 g (connectionH1ToHodge g u) = u := by
  refine (connectionLift_dense g).induction_on u
    (isClosed_eq ((hodgeToConnectionH1 g).continuous.comp (connectionH1ToHodge g).continuous)
      continuous_id) ?_
  intro α
  change hodgeToConnectionH1 g (connectionH1ToHodge g (connectionLift g α)) = _
  rw [connectionH1ToHodge_core, hodgeToConnectionH1_core g κ hκ hRic]
  rfl


omit [SigmaCompactSpace M] [I.Boundaryless] in
/-- Differentiation of the actual dual pairing uses Levi-Civita metric compatibility. -/
theorem covectorPair_mvfderiv (g : SmoothRiemannianMetric I M)
    (α β : DifferentialForm I M 1) (x : M) (v : TangentSpace I x) :
    mvfderiv I (fun y => covectorPair g y (asCovector α y) (asCovector β y)) x v =
      covectorPair g x ((cotangentCov (LeviCivita g)).toFun (asCovector α) x v)
        (asCovector β x) +
      covectorPair g x (asCovector α x)
        ((cotangentCov (LeviCivita g)).toFun (asCovector β) x v) := by
  let X := fun y => metricSharp g y (asCovector α y).toLinearMap
  let Y := fun y => metricSharp g y (asCovector β y).toLinearMap
  have hX : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% X) := (raiseForm g α).contMDiff_toFun
  have hY : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Y) := (raiseForm g β).contMDiff_toFun
  have hmX : MDiffAt (T% X) x := (hX x).mdifferentiableAt (by simp)
  have hmY : MDiffAt (T% Y) x := (hY x).mdifferentiableAt (by simp)
  have hflatX : metricFlat g X = asCovector α := by
    funext y
    ext w
    exact inner_metricSharp g y (asCovector α y).toLinearMap w
  have hflatY : metricFlat g Y = asCovector β := by
    funext y
    ext w
    exact inner_metricSharp g y (asCovector β y).toLinearMap w
  have hpair : (fun y => g.inner y (X y) (Y y)) =
      (fun y => covectorPair g y (asCovector α y) (asCovector β y)) := by
    funext y
    exact inner_metricSharp g y (asCovector α y).toLinearMap (Y y)
  have hd := LeviCivita_isMetricCompatible g hmX hmY (mem_univ x) v
  rw [hpair] at hd
  have hcx := cotangentCov_metricDuality g hmX v (Y x)
  have hcy := cotangentCov_metricDuality g hmY v (X x)
  rw [hflatX] at hcx
  rw [hflatY] at hcy
  rw [covectorPair_symm g x (asCovector α x)]
  change mvfderiv I _ x v =
    ((cotangentCov (LeviCivita g)).toFun (asCovector α) x v) (Y x) +
    ((cotangentCov (LeviCivita g)).toFun (asCovector β) x v) (X x)
  rw [hcx, hcy, g.symm x ((LeviCivita g).toFun Y x v) (X x)]
  exact hd

/-- A fixed actual compact covector defines a genuine compact scalar pairing core. -/
def pairingScalar (g : SmoothRiemannianMetric I M)
    (β α : compactForms (I := I) (M := M) 1) : compactScalars (I := I) (M := M) :=
  ⟨⟨fun x => covectorPair g x (asCovector α.val x) (asCovector β.val x),
    contMDiff_covectorPair g α.val β.val⟩, hasCompactSupport_covectorPair g α β.val⟩

omit [SigmaCompactSpace M] [I.Boundaryless] in
/-- The scalar gradient of a covector pairing has the physical product estimate. -/
theorem pairingScalar_gradient_bound (g : SmoothRiemannianMetric I M)
    (β α : compactForms (I := I) (M := M) 1) (x : M) :
    g.inner x (gradFun g (pairingScalar g β α).val x)
      (gradFun g (pairingScalar g β α).val x) ≤
        2 * normSq g β.val x * connectionEnergy g α.val x +
        2 * normSq g α.val x * connectionEnergy g β.val x := by
  classical
  by_cases hz : Module.finrank ℝ E = 0
  · let : Subsingleton (TangentSpace I x) :=
      (Module.finrank_eq_zero_iff_of_free ℝ (TangentSpace I x)).mp hz
    have hg0 : gradFun g (pairingScalar g β α).val x = 0 := Subsingleton.elim _ _
    rw [hg0, map_zero]
    exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (normSq_nonneg g β.val x))
      (connectionEnergy_nonneg g α.val x))
      (mul_nonneg (mul_nonneg (by norm_num) (normSq_nonneg g α.val x))
        (connectionEnergy_nonneg g β.val x))
  let : NeZero (Module.finrank ℝ E) := ⟨hz⟩
  let e := fun i : Fin (Module.finrank ℝ E) => smoothOrthoFrame g x i x
  have hcard : Fintype.card (Fin (Module.finrank ℝ E)) =
      Module.finrank ℝ (TangentSpace I x) := by rw [Fintype.card_fin]; rfl
  have he (i j) : g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0 := by
    let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
    exact smoothOrthoFrame_orthonormal_at_center g x i j
  rw [DifferentialGeometry.Geometry.Riemannian.inner_self_eq_sum_sq g x hcard e he]
  simp only [connectionEnergy, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [inner_gradFun_right]
  change (mvfderiv I (fun y => covectorPair g y (asCovector α.val y)
    (asCovector β.val y)) x (e i)) ^ 2 ≤ _
  rw [covectorPair_mvfderiv]
  have h₁ := covectorPair_sq_le g x
    ((cotangentCov (LeviCivita g)).toFun (asCovector α.val) x (e i)) (asCovector β.val x)
  have h₂ := covectorPair_sq_le g x (asCovector α.val x)
    ((cotangentCov (LeviCivita g)).toFun (asCovector β.val) x (e i))
  change _ ≤ 2 * covectorPair g x (asCovector β.val x) (asCovector β.val x) * _ +
    2 * covectorPair g x (asCovector α.val x) (asCovector α.val x) * _
  nlinarith [sq_nonneg (covectorPair g x
    ((cotangentCov (LeviCivita g)).toFun (asCovector α.val) x (e i)) (asCovector β.val x) -
      covectorPair g x (asCovector α.val x)
        ((cotangentCov (LeviCivita g)).toFun (asCovector β.val) x (e i)))]

/-- The actual compact norm and connection energy have genuine global finite bounds. -/
theorem compact_covector_bounds (g : SmoothRiemannianMetric I M)
    (β : compactForms (I := I) (M := M) 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, normSq g β.val x ≤ C ∧ connectionEnergy g β.val x ≤ C := by
  have hq := hasCompactSupport_covectorPair g β β.val
  have hqc := (contMDiff_covectorPair g β.val β.val).continuous
  have he : (fun x => connectionEnergy g β.val x) =
      tensorCovDerivPointwiseInner g 0 1 ((baseCore g).one β) ((baseCore g).one β) := by
    funext x
    exact (tensor_one_connectionPair g β β x).symm
  have hec : Continuous (fun x => connectionEnergy g β.val x) := by
    rw [he]
    exact tensorCovDerivPointwiseInner_continuous g 0 1 _ _
  have hes : HasCompactSupport (fun x => connectionEnergy g β.val x) := by
    rw [he]
    exact tensorCovDerivPointwiseInner_hasCompactSupport g 0 1 _ _
  obtain ⟨A, hA⟩ := hq.exists_bound_of_continuous hqc
  obtain ⟨B, hB⟩ := hes.exists_bound_of_continuous hec
  refine ⟨max 0 (max A B), le_max_left _ _, fun x => ⟨?_, ?_⟩⟩
  · exact (le_abs_self _).trans ((hA x).trans ((le_max_left A B).trans (le_max_right _ _)))
  · exact (le_abs_self _).trans ((hB x).trans ((le_max_right A B).trans (le_max_right _ _)))


/-- Compact physical covector evaluation is linear in the original scalar H¹ core. -/
def pairingLiftCore (g : SmoothRiemannianMetric I M)
    (β : compactForms (I := I) (M := M) 1) :
    compactForms (I := I) (M := M) 1 →ₗ[ℝ] ScalarDomain g where
  toFun α := scalarLift g (pairingScalar g β α)
  map_add' α γ := by
    apply scalarH1ToL2_injective g
    rw [map_add]
    apply Lp.ext
    filter_upwards [scalarLift_ae g (pairingScalar g β (α + γ)),
      scalarLift_ae g (pairingScalar g β α), scalarLift_ae g (pairingScalar g β γ),
      Lp.coeFn_add (scalarH1ToL2 g (scalarLift g (pairingScalar g β α)))
        (scalarH1ToL2 g (scalarLift g (pairingScalar g β γ)))] with x ha hb hc hd
    rw [ha, hd, Pi.add_apply, hb, hc]
    change covectorPair g x (asCovector (α.val + γ.val) x) (asCovector β.val x) = _
    rw [asCovector_add_form]
    rfl
  map_smul' t α := by
    apply scalarH1ToL2_injective g
    rw [map_smul]
    apply Lp.ext
    filter_upwards [scalarLift_ae g (pairingScalar g β (t • α)),
      scalarLift_ae g (pairingScalar g β α),
      Lp.coeFn_smul t (scalarH1ToL2 g (scalarLift g (pairingScalar g β α)))]
        with x ha hb hc
    simp only [RingHom.id_apply]
    rw [ha, hc, Pi.smul_apply, hb]
    change (asCovector (t • α.val) x) _ = _
    simp only [asCovector_apply, DifferentialForm.smul_apply,
      ContinuousAlternatingMap.smul_apply]
    rfl

/-- A fixed compact smooth covector acts boundedly from covariant H¹ to scalar H¹. -/
theorem pairingLiftCore_bound (g : SmoothRiemannianMetric I M)
    (β : compactForms (I := I) (M := M) 1) :
    ∃ K : ℝ, ∀ α : compactForms (I := I) (M := M) 1,
      ‖pairingLiftCore g β α‖ ≤ K * ‖connectionLift g α‖ := by
  obtain ⟨C, hC, hb⟩ := compact_covector_bounds g β
  refine ⟨Real.sqrt (3 * C), fun α => ?_⟩
  let μ := riemannianVolumeMeasure I M g
  let f := pairingScalar g β α
  have hf : Integrable (fun x => (f.val x) ^ 2) μ :=
    Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
      (f.val.contMDiff.continuous.pow 2)
      (by
        apply HasCompactSupport.of_support_subset_isCompact f.property
        intro x hx
        apply subset_closure
        intro hz
        apply hx
        change (f.val x) ^ 2 = 0
        rw [hz]
        norm_num)
  have hq : Integrable (normSq g α.val) μ := integrable_covectorPair g α α.val
  have hE : Integrable (connectionEnergy g α.val) μ := integrable_connectionEnergy g α
  have hv : (∫ x, (f.val x) ^ 2 ∂μ) ≤ C * ∫ x, normSq g α.val x ∂μ := by
    rw [← integral_const_mul]
    apply integral_mono_ae hf (hq.const_mul C)
    filter_upwards with x
    have h := covectorPair_sq_le g x (asCovector α.val x) (asCovector β.val x)
    change _ ≤ C * normSq g α.val x
    have hh := mul_le_mul_of_nonneg_left (hb x).1 (normSq_nonneg g α.val x)
    change _ ≤ normSq g α.val x * C at hh
    change (f.val x) ^ 2 ≤ normSq g α.val x * normSq g β.val x at h
    nlinarith
  have hd : (∫ x, g.inner x (gradFun g f.val x) (gradFun g f.val x) ∂μ) ≤
      2 * C * (∫ x, connectionEnergy g α.val x ∂μ) +
        2 * C * (∫ x, normSq g α.val x ∂μ) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hE.const_mul (2 * C)) (hq.const_mul (2 * C))]
    apply integral_mono_ae (scalarLift_gradient_integrable g f)
      ((hE.const_mul (2 * C)).add (hq.const_mul (2 * C)))
    filter_upwards with x
    have h := pairingScalar_gradient_bound g β α x
    have h₁ := mul_le_mul_of_nonneg_right (hb x).1 (connectionEnergy_nonneg g α.val x)
    have h₂ := mul_le_mul_of_nonneg_left (hb x).2 (normSq_nonneg g α.val x)
    simp only [Pi.add_apply]
    dsimp only [f]
    nlinarith
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), connectionLift_norm_sq, oneL2_norm_sq]
  change ‖scalarLift g f‖ ^ 2 ≤ _
  rw [scalarLift_norm_sq]
  have he0 : 0 ≤ ∫ x, connectionEnergy g α.val x ∂μ :=
    integral_nonneg fun x => connectionEnergy_nonneg g α.val x
  nlinarith [mul_nonneg hC he0]

/-- The scalar evaluation map is built in the existing native completion. -/
def connectionPairingH1 (g : SmoothRiemannianMetric I M)
    (β : compactForms (I := I) (M := M) 1) : TensorH1Compl g 0 1 →L[ℝ] ScalarDomain g :=
  (pairingLiftCore g β).extendOfNorm (connectionLiftLinear g)

/-- Completed scalar evaluation has its exact physical compact-core value. -/
theorem connectionPairingH1_core (g : SmoothRiemannianMetric I M)
    (β α : compactForms (I := I) (M := M) 1) :
    connectionPairingH1 g β (connectionLift g α) = scalarLift g (pairingScalar g β α) :=
  LinearMap.extendOfNorm_eq (connectionLift_dense g) (pairingLiftCore_bound g β) α

/-- The actual original Hodge element can be tested in scalar H¹ against every compact covector. -/
def hodgePairingH1 (g : SmoothRiemannianMetric I M)
    (β : compactForms (I := I) (M := M) 1) : HodgeDomain g →L[ℝ] ScalarDomain g :=
  (connectionPairingH1 g β).comp (hodgeToConnectionH1 g)

/-- This scalar test retains the original physical compact pairing under the Ricci lower bound. -/
theorem hodgePairingH1_core (g : SmoothRiemannianMetric I M)
    (κ : ℝ) (hκ : 0 ≤ κ) (hRic : RicciLower g κ)
    (β α : compactForms (I := I) (M := M) 1) :
    hodgePairingH1 g β (coreInclusion (baseCore g) α) = scalarLift g (pairingScalar g β α) := by
  change connectionPairingH1 g β (hodgeToConnectionH1 g (coreInclusion (baseCore g) α)) = _
  rw [hodgeToConnectionH1_core g κ hκ hRic, connectionPairingH1_core]


private theorem lp_limit_pointwise_relation
    {Ω F G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup F] [NormedAddCommGroup G]
    (a : ℕ → Lp F 2 μ) (b : ℕ → Lp G 2 μ) (a₀ : Lp F 2 μ) (b₀ : Lp G 2 μ)
    (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀))
    (T : Ω → F → G) (hT : ∀ x, Continuous (T x))
    (he : ∀ n, ∀ᵐ x ∂μ, b n x = T x (a n x)) :
    ∀ᵐ x ∂μ, b₀ x = T x (a₀ x) := by
  obtain ⟨σ, hσ, hpa⟩ := (tendstoInMeasure_of_tendsto_Lp ha).exists_seq_tendsto_ae
  obtain ⟨τ, hτ, hpb⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hb.comp hσ.tendsto_atTop)).exists_seq_tendsto_ae
  filter_upwards [hpa, hpb, ae_all_iff.mpr he] with x hax hbx hex
  have ht := (hT x).continuousAt.tendsto.comp (hax.comp hτ.tendsto_atTop)
  have hh : Tendsto (fun n => b (σ (τ n)) x) atTop (𝓝 (T x (a₀ x))) :=
    ht.congr' (Eventually.of_forall fun n => (hex (σ (τ n))).symm)
  exact tendsto_nhds_unique hbx hh

/-- Every completed scalar pairing is the literal pairing of the physical representatives. -/
theorem hodgePairingH1_scalar_ae (g : SmoothRiemannianMetric I M)
    (κ : ℝ) (hκ : 0 ≤ κ) (hRic : RicciLower g κ)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := I) (c n))
    (β : compactForms (I := I) (M := M) 1) (u : HodgeDomain g) :
    ∀ᵐ x ∂(riemannianVolumeMeasure I M g),
      scalarH1ToL2 g (hodgePairingH1 g β u) x =
        ⟪covectorCoordinates g c hc (realize (baseCore g) u) x,
          fiberCoordinates g c hc x (asCovector β.val x)⟫_ℝ := by
  obtain ⟨α, hα⟩ := hodgeDomain_core_sequence g u
  have hval : Tendsto (fun n => coreCoordinateLp g c hc (α n)) atTop
      (𝓝 (covectorCoordinates g c hc (realize (baseCore g) u))) := by
    have h := ((covectorCoordinates g c hc).continuous.comp
      (realize (baseCore g)).continuous).continuousAt.tendsto.comp hα
    exact h.congr' (Eventually.of_forall fun n => by
      simp only [Function.comp_apply]
      rw [((baseCore_spec g).2.2.1.2.2.2.2.2.1 (α n)).1, covectorCoordinates_core])
  have hsc : Tendsto (fun n => scalarH1ToL2 g (scalarLift g (pairingScalar g β (α n))))
      atTop (𝓝 (scalarH1ToL2 g (hodgePairingH1 g β u))) := by
    have h := ((scalarH1ToL2 g).continuous.comp
      (hodgePairingH1 g β).continuous).continuousAt.tendsto.comp hα
    exact h.congr' (Eventually.of_forall fun n => by
      simp only [Function.comp_apply]
      rw [hodgePairingH1_core g κ hκ hRic])
  apply lp_limit_pointwise_relation _ _ _ _ hval hsc
    (fun x v => ⟪v, fiberCoordinates g c hc x (asCovector β.val x)⟫_ℝ)
    (fun _ => continuous_id.inner continuous_const)
  intro n
  filter_upwards [scalarLift_ae g (pairingScalar g β (α n)),
    (coreCoordinates_memLp g c hc (α n)).coeFn_toLp] with x hs hv
  rw [hs]
  change covectorPair g x (asCovector (α n).val x) (asCovector β.val x) =
    ⟪((coreCoordinates_memLp g c hc (α n)).toLp _) x, _⟫_ℝ
  rw [hv, fiberCoordinates_inner]

/-- The actual scalar evaluation vanishes on the physical zero set of the native covector. -/
theorem hodgePairingH1_zero_on_norm_zero (g : SmoothRiemannianMetric I M)
    (κ : ℝ) (hκ : 0 ≤ κ) (hRic : RicciLower g κ)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := I) (c n))
    (β : compactForms (I := I) (M := M) 1) (u : HodgeDomain g) :
    ∀ᵐ x ∂(riemannianVolumeMeasure I M g),
      physicalNorm g (realize (baseCore g) u) x = 0 →
        scalarH1ToL2 g (hodgePairingH1 g β u) x = 0 := by
  filter_upwards [hodgePairingH1_scalar_ae g κ hκ hRic c hc β u,
    covectorCoordinates_physicalNorm g c hc (realize (baseCore g) u)] with x hp hn
  intro hz
  have hv : covectorCoordinates g c hc (realize (baseCore g) u) x = 0 :=
    norm_eq_zero.mp (hn.trans hz)
  rw [hp, hv, inner_zero_left]

/-- Native scalar locality applies to these produced H¹ pairings on the physical zero set. -/
theorem hodgePairingH1_gradient_zero_on_norm_zero (g : SmoothRiemannianMetric I M)
    (κ : ℝ) (hκ : 0 ≤ κ) (hRic : RicciLower g κ)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := I) (c n))
    (β : compactForms (I := I) (M := M) 1) (u : HodgeDomain g) :
    ∀ᵐ x ∂(riemannianVolumeMeasure I M g),
      physicalNorm g (realize (baseCore g) u) x = 0 →
        scalarGlobalGradient g (hodgePairingH1 g β u) x = 0 := by
  filter_upwards [hodgePairingH1_zero_on_norm_zero g κ hκ hRic c hc β u,
    scalarGlobalGradient_eq_zero_on_zero g (hodgePairingH1 g β u)] with x hp hg
  exact fun hz => hg (hp hz)

/-- A derivative row retains the original physical covector components. -/
def connectionRow (i : Fin (Module.finrank ℝ E))
    (v : ConnectionCoordinates (E := E)) : FiberCoordinates (E := E) :=
  WithLp.toLp 2 (fun j => v (i, j))

omit [FiniteDimensional ℝ E] in
/-- Each row extraction is continuous in the genuine finite-dimensional topology. -/
theorem continuous_connectionRow (i : Fin (Module.finrank ℝ E)) :
    Continuous (connectionRow (E := E) i) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin (Module.finrank ℝ E) => ℝ)).comp
  exact continuous_pi fun j => (continuous_apply (i, j)).comp (PiLp.continuous_ofLp 2 _)

omit [SigmaCompactSpace M] [I.Boundaryless] in
/-- The physical scalar product rule in the SAME selected orthonormal frame. -/
theorem pairingScalar_gradient_coordinates (g : SmoothRiemannianMetric I M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := I) (c n))
    (β α : compactForms (I := I) (M := M) 1) (x : M)
    (i : Fin (Module.finrank ℝ E)) :
    g.inner x (smoothOrthoFrame g (c (frameIndex c hc x)) i x)
      (gradFun g (pairingScalar g β α).val x) =
      ⟪connectionRow i (coreDerivativeCoordinates g c hc α.val x),
        fiberCoordinates g c hc x (asCovector β.val x)⟫_ℝ +
      ⟪fiberCoordinates g c hc x (asCovector α.val x),
        connectionRow i (coreDerivativeCoordinates g c hc β.val x)⟫_ℝ := by
  rw [inner_gradFun_right]
  change mvfderiv I (fun y => covectorPair g y (asCovector α.val y)
    (asCovector β.val y)) x _ = _
  rw [covectorPair_mvfderiv]
  have ha : connectionRow i (coreDerivativeCoordinates g c hc α.val x) =
      fiberCoordinates g c hc x ((cotangentCov (LeviCivita g)).toFun
        (asCovector α.val) x (smoothOrthoFrame g (c (frameIndex c hc x)) i x)) := rfl
  have hb : connectionRow i (coreDerivativeCoordinates g c hc β.val x) =
      fiberCoordinates g c hc x ((cotangentCov (LeviCivita g)).toFun
        (asCovector β.val) x (smoothOrthoFrame g (c (frameIndex c hc x)) i x)) := rfl
  rw [ha, hb, fiberCoordinates_inner, fiberCoordinates_inner]

/-- The completed scalar pairing has the actual connection product rule almost everywhere. -/
theorem hodgePairingH1_gradient_coordinates (g : SmoothRiemannianMetric I M)
    (κ : ℝ) (hκ : 0 ≤ κ) (hRic : RicciLower g κ)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := I) (c n))
    (β : compactForms (I := I) (M := M) 1) (u : HodgeDomain g) :
    ∀ᵐ x ∂(riemannianVolumeMeasure I M g), ∀ i : Fin (Module.finrank ℝ E),
      g.inner x (smoothOrthoFrame g (c (frameIndex c hc x)) i x)
        (scalarGlobalGradient g (hodgePairingH1 g β u) x) =
        ⟪connectionRow i (covariantCoordinates g c hc u x),
          fiberCoordinates g c hc x (asCovector β.val x)⟫_ℝ +
        ⟪covectorCoordinates g c hc (realize (baseCore g) u) x,
          connectionRow i (coreDerivativeCoordinates g c hc β.val x)⟫_ℝ := by
  obtain ⟨α, hα⟩ := hodgeDomain_core_sequence g u
  let f := fun n => pairingScalar g β (α n)
  let a := hodgePairingH1 g β u
  have hf : Tendsto (fun n => scalarLift g (f n)) atTop (𝓝 a) := by
    have h := (hodgePairingH1 g β).continuous.continuousAt.tendsto.comp hα
    exact h.congr' (Eventually.of_forall fun n => hodgePairingH1_core g κ hκ hRic β (α n))
  let S := fun n : ℕ => (⟨SmoothCcTensor.ofScalar g (f n).val (f n).val.contMDiff
    (f n).property⟩ : SmoothCcTensorH1 g 0 0)
  have hS : Tendsto (fun n => smoothToTensorH1Compl g 0 0 (S n)) atTop (𝓝 a) := hf
  have hsc n : TensorRSField.scalar0 (S n).toCcTensor.toSection = (f n).val :=
    SmoothCcTensor.scalar0_ofScalar g (f n).val (f n).val.contMDiff (f n).property
  have h := scalarGlobalGradient_core_tendsto g a S hS
  dsimp only at h
  simp_rw [hsc] at h
  let err := fun n x => Real.sqrt (g.inner x
    (gradFun g (f n).val x - scalarGlobalGradient g a x)
    (gradFun g (f n).val x - scalarGlobalGradient g a x))
  have he : TendstoInMeasure (riemannianVolumeMeasure I M g) err atTop (0 : M → ℝ) := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    simpa only [sub_zero] using h.2.2.1
  have hv : Tendsto (fun n => coreCoordinateLp g c hc (α n)) atTop
      (𝓝 (covectorCoordinates g c hc (realize (baseCore g) u))) := by
    have ht := ((covectorCoordinates g c hc).continuous.comp
      (realize (baseCore g)).continuous).continuousAt.tendsto.comp hα
    exact ht.congr' (Eventually.of_forall fun n => by
      simp only [Function.comp_apply]
      rw [((baseCore_spec g).2.2.1.2.2.2.2.2.1 (α n)).1, covectorCoordinates_core])
  have hd := covariantCoordinates_core_tendsto g κ hκ hRic c hc u α hα
  obtain ⟨σ, hσ, hpv⟩ := (tendstoInMeasure_of_tendsto_Lp hv).exists_seq_tendsto_ae
  obtain ⟨τ, hτ, hpd⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hd.comp hσ.tendsto_atTop)).exists_seq_tendsto_ae
  obtain ⟨γ, hγ, hpe⟩ := (he.comp (hσ.tendsto_atTop.comp hτ.tendsto_atTop)).exists_seq_tendsto_ae
  have hev : ∀ n, ∀ᵐ x ∂(riemannianVolumeMeasure I M g),
      coreCoordinateLp g c hc (α n) x = fiberCoordinates g c hc x (asCovector (α n).val x) :=
    fun n => (coreCoordinates_memLp g c hc (α n)).coeFn_toLp
  have hed : ∀ n, ∀ᵐ x ∂(riemannianVolumeMeasure I M g),
      coreDerivativeLp g c hc (α n) x = coreDerivativeCoordinates g c hc (α n).val x :=
    fun n => (coreDerivativeCoordinates_memLp g c hc (α n)).coeFn_toLp
  filter_upwards [hpv, hpd, hpe, ae_all_iff.mpr hev, ae_all_iff.mpr hed]
    with x hxv hxd hxe hxev hxed
  intro i
  let k := fun n => σ (τ (γ n))
  have hv' := (hxv.comp (hτ.tendsto_atTop.comp hγ.tendsto_atTop)).congr'
    (Eventually.of_forall fun n => hxev (k n))
  have hd' := (hxd.comp hγ.tendsto_atTop).congr'
    (Eventually.of_forall fun n => hxed (k n))
  have hr := (((continuous_connectionRow i).continuousAt.tendsto.comp hd').inner (𝕜 := ℝ)
    (tendsto_const_nhds (x := fiberCoordinates g c hc x (asCovector β.val x)))).add
      (hv'.inner (𝕜 := ℝ) (tendsto_const_nhds
        (x := connectionRow i (coreDerivativeCoordinates g c hc β.val x))))
  have hr' : Tendsto (fun n => g.inner x (smoothOrthoFrame g (c (frameIndex c hc x)) i x)
      (gradFun g (f (k n)).val x)) atTop (𝓝 _) :=
    hr.congr' (Eventually.of_forall fun n =>
      (pairingScalar_gradient_coordinates g c hc β (α (k n)) x i).symm)
  have hz : Tendsto (fun n => g.inner x (smoothOrthoFrame g (c (frameIndex c hc x)) i x)
      (gradFun g (f (k n)).val x - scalarGlobalGradient g a x)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => ?_) hxe
    rw [Real.norm_eq_abs]
    have hh := SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic g x
      (smoothOrthoFrame g (c (frameIndex c hc x)) i x)
      (gradFun g (f (k n)).val x - scalarGlobalGradient g a x)
    rw [selected_frame_orthonormal, ite_eq_left rfl, Real.sqrt_one, one_mul] at hh
    exact hh
  have hz' := hz.add_const (g.inner x (smoothOrthoFrame g (c (frameIndex c hc x)) i x)
    (scalarGlobalGradient g a x))
  simp only [map_sub, sub_add_cancel, zero_add] at hz'
  exact tendsto_nhds_unique hz' hr'

/-- A compact metric-dual frame covector is built from an actual native smooth bump. -/
def compactFrameForm (g : SmoothRiemannianMetric I M) (a : M)
    (ψ : SmoothBumpFunction I a) (i : Fin (Module.finrank ℝ E)) :
    compactForms (I := I) (M := M) 1 := by
  let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
  let θ := fun x => ψ x • g.inner x (smoothOrthoFrame g a i x)
  have hθ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (E →L[ℝ] ℝ) x (θ x)) := by
    apply ψ.contMDiff.smul_section
    exact ContMDiff.clm_bundle_apply (b := id) g.contMDiff (smoothOrthoFrame_smooth g a i)
  refine ⟨DifferentialForm.ofCotangent θ hθ, ?_⟩
  apply ψ.hasCompactSupport.of_isClosed_subset isClosed_closure
  apply closure_mono
  intro x hx
  change ψ x ≠ 0
  intro hz
  apply hx
  ext v
  simp only [DifferentialForm.ofCotangent_apply, θ, hz, zero_smul,
    zero_apply]
  rfl

omit [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
/-- The compact form is literally the bump times the physical metric dual. -/
theorem compactFrameForm_asCovector (g : SmoothRiemannianMetric I M) (a : M)
    (ψ : SmoothBumpFunction I a) (i : Fin (Module.finrank ℝ E)) (x : M) :
    asCovector (compactFrameForm g a ψ i).val x = ψ x • g.inner x (smoothOrthoFrame g a i x) := rfl

omit [I.Boundaryless] [BoundarylessManifold I M] in
/-- A countable compact smooth family is a physical cotangent basis near every point. -/
theorem exists_compact_frame_family (g : SmoothRiemannianMetric I M) [Nonempty M] :
    ∃ β : ℕ → Fin (Module.finrank ℝ E) → compactForms (I := I) (M := M) 1,
      ∀ x : M, ∃ n, ∀ i j : Fin (Module.finrank ℝ E),
        covectorPair g x (asCovector (β n i).val x) (asCovector (β n j).val x) =
          if i = j then 1 else 0 := by
  classical
  let ψ : ∀ a : M, SmoothBumpFunction I a := fun a => Classical.choice inferInstance
  let O := fun a => interior {x : M | ψ a x = 1} ∩ smoothOrthoOpen (I := I) a
  have hO a : IsOpen (O a) := isOpen_interior.inter (smoothOrthoOpen_open a)
  have haO a : a ∈ O a := by
    exact ⟨mem_interior_iff_mem_nhds.mpr (ψ a).eventuallyEq_one, mem_smoothOrthoOpen a⟩
  obtain ⟨s, hs, hcover⟩ := isLindelof_univ.elim_countable_subcover O hO
    (fun x _ => mem_iUnion.mpr ⟨x, haO x⟩)
  have hne : s.Nonempty := by
    obtain ⟨x⟩ := ‹Nonempty M›
    obtain ⟨y, hy⟩ := mem_iUnion.mp (hcover (mem_univ x))
    obtain ⟨hy, _⟩ := mem_iUnion.mp hy
    exact ⟨y, hy⟩
  obtain ⟨d, hd⟩ := hs.exists_eq_range hne
  refine ⟨fun n i => compactFrameForm g (d n) (ψ (d n)) i, fun x => ?_⟩
  obtain ⟨a, ha⟩ := mem_iUnion.mp (hcover (mem_univ x))
  obtain ⟨ha, hx⟩ := mem_iUnion.mp ha
  rw [hd] at ha
  obtain ⟨n, rfl⟩ := ha
  refine ⟨n, fun i j => ?_⟩
  have hψ : ψ (d n) x = 1 :=
    show x ∈ {y : M | ψ (d n) y = 1} from interior_subset hx.1
  rw [compactFrameForm_asCovector, compactFrameForm_asCovector, hψ, one_smul, one_smul]
  change (g.inner x (smoothOrthoFrame g (d n) i x))
    (metricSharp g x (g.inner x (smoothOrthoFrame g (d n) j x)).toLinearMap) = _
  rw [show (g.inner x (smoothOrthoFrame g (d n) j x)).toLinearMap =
    metricFlatMap g x (smoothOrthoFrame g (d n) j x) from rfl,
    show metricSharp g x (metricFlatMap g x (smoothOrthoFrame g (d n) j x)) =
      smoothOrthoFrame g (d n) j x from (metricFlatMap g x).symm_apply_apply _]
  let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
  exact smoothOrthoFrame_orthonormal g (d n) (interior_subset hx.2) i j

/-- The native connection derivative vanishes on the physical zero set, by scalar locality. -/
theorem covariantCoordinates_zero_on_norm_zero (g : SmoothRiemannianMetric I M)
    (κ : ℝ) (hκ : 0 ≤ κ) (hRic : RicciLower g κ)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := I) (c n))
    (u : HodgeDomain g) :
    ∀ᵐ x ∂(riemannianVolumeMeasure I M g),
      physicalNorm g (realize (baseCore g) u) x = 0 → covariantCoordinates g c hc u x = 0 := by
  classical
  cases isEmpty_or_nonempty M with
  | inl he =>
      let := he
      exact Eventually.of_forall fun x => isEmptyElim x
  | inr he =>
      let := he
      obtain ⟨β, hβ⟩ := exists_compact_frame_family g
      have hp : ∀ n j, ∀ᵐ x ∂(riemannianVolumeMeasure I M g),
          physicalNorm g (realize (baseCore g) u) x = 0 →
          ∀ i : Fin (Module.finrank ℝ E),
            ⟪connectionRow i (covariantCoordinates g c hc u x),
              fiberCoordinates g c hc x (asCovector (β n j).val x)⟫_ℝ = 0 := by
        intro n j
        filter_upwards [hodgePairingH1_gradient_coordinates g κ hκ hRic c hc (β n j) u,
          hodgePairingH1_gradient_zero_on_norm_zero g κ hκ hRic c hc (β n j) u,
          covectorCoordinates_physicalNorm g c hc (realize (baseCore g) u)] with x hprod hz hn
        intro hzero i
        have hv : covectorCoordinates g c hc (realize (baseCore g) u) x = 0 :=
          norm_eq_zero.mp (hn.trans hzero)
        have hh := hprod i
        rw [hz hzero, hv, map_zero, inner_zero_left, add_zero] at hh
        exact hh.symm
      filter_upwards [ae_all_iff.mpr fun n => ae_all_iff.mpr (hp n)] with x hx
      intro hz
      obtain ⟨n, hn⟩ := hβ x
      let v := fun j => fiberCoordinates g c hc x (asCovector (β n j).val x)
      have ho : Orthonormal ℝ v := by
        rw [orthonormal_iff_ite]
        intro i j
        rw [fiberCoordinates_inner]
        exact hn i j
      have hcard : Fintype.card (Fin (Module.finrank ℝ E)) =
          Module.finrank ℝ (FiberCoordinates (E := E)) := by simp [FiberCoordinates]
      let b := basisOfLinearIndependentOfCardEqFinrank' v ho.linearIndependent hcard
      have hrow i : connectionRow i (covariantCoordinates g c hc u x) = 0 := by
        let z := connectionRow i (covariantCoordinates g c hc u x)
        have hl : (innerSL ℝ z).toLinearMap = 0 := by
          apply b.ext
          intro j
          change ⟪z, b j⟫_ℝ = 0
          rw [show b j = v j from congrFun (coe_basisOfLinearIndependentOfCardEqFinrank'
            v ho.linearIndependent hcard) j]
          exact hx n j hz i
        have hi := LinearMap.congr_fun hl z
        change ⟪z, z⟫_ℝ = 0 at hi
        exact inner_self_eq_zero.mp hi
      apply PiLp.ext
      intro ij
      have h := congrArg (fun z : FiberCoordinates (E := E) => z ij.2) (hrow ij.1)
      exact h

/-- The totalized derivative of the fiber norm in genuine orthonormal coordinates. -/
def normDerivative {n : ℕ} (v : EuclideanSpace ℝ (Fin n))
    (D : EuclideanSpace ℝ (Fin n × Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => ‖v‖⁻¹ * ⟪WithLp.toLp 2 (fun j => D (i, j)), v⟫_ℝ)

/-- At the zero fiber the totalized derivative is zero. -/
theorem normDerivative_zero {n : ℕ} (D : EuclideanSpace ℝ (Fin n × Fin n)) :
    normDerivative (0 : EuclideanSpace ℝ (Fin n)) D = 0 := by
  ext i
  simp [normDerivative]

/-- The derivative is linear in the covariant derivative variable. -/
theorem normDerivative_sub {n : ℕ} (v : EuclideanSpace ℝ (Fin n))
    (D T : EuclideanSpace ℝ (Fin n × Fin n)) :
    normDerivative v (D - T) = normDerivative v D - normDerivative v T := by
  ext i
  have h : (WithLp.toLp 2 (fun j => (D - T) (i, j)) : EuclideanSpace ℝ (Fin n)) =
      WithLp.toLp 2 (fun j => D (i, j)) - WithLp.toLp 2 (fun j => T (i, j)) := by ext j; rfl
  change ‖v‖⁻¹ * ⟪WithLp.toLp 2 (fun j => (D - T) (i, j)), v⟫_ℝ =
    ‖v‖⁻¹ * ⟪WithLp.toLp 2 (fun j => D (i, j)), v⟫_ℝ -
      ‖v‖⁻¹ * ⟪WithLp.toLp 2 (fun j => T (i, j)), v⟫_ℝ
  rw [h, inner_sub_left, mul_sub]

/-- Every actual coordinate derivative is a contraction in its derivative slot. -/
theorem normDerivative_norm_le {n : ℕ} (v : EuclideanSpace ℝ (Fin n))
    (D : EuclideanSpace ℝ (Fin n × Fin n)) : ‖normDerivative v D‖ ≤ ‖D‖ := by
  by_cases hv : v = 0
  · rw [hv, normDerivative_zero, norm_zero]
    exact norm_nonneg _
  have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hsum : ‖normDerivative v D‖ ^ 2 ≤ ‖D‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply,
      ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fintype.sum_prod_type]
    apply Finset.sum_le_sum
    intro i _
    let r : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j => D (i, j))
    have hc := real_inner_mul_inner_self_le r v
    have hr : ∑ j : Fin n, D (i, j) * D (i, j) = ‖r‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      rfl
    change (‖v‖⁻¹ * ⟪r, v⟫_ℝ) * (‖v‖⁻¹ * ⟪r, v⟫_ℝ) ≤ _
    simp only [RCLike.inner_apply, conj_trivial] at ⊢
    rw [hr]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hc
    have hmul := mul_le_mul_of_nonneg_left hc (sq_nonneg ‖v‖⁻¹)
    have he : ‖v‖⁻¹ ^ 2 * ‖v‖ ^ 2 = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hvp.ne', one_pow]
    nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsum

/-- A zero covariant derivative contributes no norm derivative at any fiber value. -/
theorem normDerivative_zero_right {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    normDerivative v 0 = 0 := by
  apply norm_eq_zero.mp
  exact le_antisymm (by simpa only [norm_zero] using normDerivative_norm_le v 0) (norm_nonneg _)

/-- Away from the zero fiber, the actual derivative formula is jointly continuous. -/
theorem normDerivative_continuousAt {n : ℕ} (v : EuclideanSpace ℝ (Fin n))
    (D : EuclideanSpace ℝ (Fin n × Fin n)) (hv : v ≠ 0) :
    ContinuousAt (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n × Fin n) =>
      normDerivative p.1 p.2) (v, D) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).continuousAt.comp
  apply continuousAt_pi.mpr
  intro i
  apply ((continuous_fst.norm.continuousAt).inv₀ (norm_ne_zero_iff.mpr hv)).mul
  apply ContinuousAt.inner
  · apply (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).continuousAt.comp
    apply continuousAt_pi.mpr
    intro j
    exact ((continuous_apply (i, j)).comp
      ((PiLp.continuous_ofLp 2 _).comp continuous_snd)).continuousAt
  · exact continuous_fst.continuousAt

/-- The totalized formula is measurable, including on the physical zero set. -/
theorem normDerivative_aestronglyMeasurable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {v : Ω → EuclideanSpace ℝ (Fin n)}
    {D : Ω → EuclideanSpace ℝ (Fin n × Fin n)}
    (hv : AEStronglyMeasurable v μ) (hD : AEStronglyMeasurable D μ) :
    AEStronglyMeasurable (fun x => normDerivative (v x) (D x)) μ := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp_aestronglyMeasurable
  apply AEMeasurable.aestronglyMeasurable
  apply aemeasurable_pi_iff.mpr
  intro i
  apply AEStronglyMeasurable.aemeasurable
  apply hv.norm.aemeasurable.inv.aestronglyMeasurable.mul
  apply AEStronglyMeasurable.inner
  · apply (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp_aestronglyMeasurable
    apply AEMeasurable.aestronglyMeasurable
    apply aemeasurable_pi_iff.mpr
    intro j
    apply AEStronglyMeasurable.aemeasurable
    exact ((continuous_apply (i, j)).comp (PiLp.continuous_ofLp 2 _)).comp_aestronglyMeasurable hD
  · exact hv

/-- The actual derivative formula preserves physical square integrability. -/
theorem normDerivative_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {v : Ω → EuclideanSpace ℝ (Fin n)}
    {D : Ω → EuclideanSpace ℝ (Fin n × Fin n)}
    (hv : AEStronglyMeasurable v μ) (hD : MemLp D 2 μ) :
    MemLp (fun x => normDerivative (v x) (D x)) 2 μ :=
  hD.mono (normDerivative_aestronglyMeasurable hv hD.aestronglyMeasurable)
    (Eventually.of_forall fun x => normDerivative_norm_le (v x) (D x))

private theorem raw_vector_norm_sq {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {f : Ω → V} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

private theorem vector_eLpNorm_tendsto_of_integral_sq
    {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {f : ℕ → Ω → V}
    (hf : ∀ k, MemLp (f k) 2 μ)
    (hlim : Tendsto (fun k => ∫ x, ‖f k x‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (f k) 2 μ) atTop (𝓝 0) := by
  have hn : Tendsto (fun k => ‖(hf k).toLp (f k)‖) atTop (𝓝 0) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp hlim
    simpa only [Function.comp_def, ← raw_vector_norm_sq (hf _), Real.sqrt_sq_eq_abs,
      abs_norm, Real.sqrt_zero] using h
  have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hn
  simpa only [Function.comp_def, Lp.norm_toLp, ENNReal.ofReal_toReal (hf _).eLpNorm_ne_top,
    ENNReal.ofReal_zero] using h

private theorem normDerivative_fixed_tendsto_ae
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    {v : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {v₀ : Ω → EuclideanSpace ℝ (Fin n)}
    {D : Ω → EuclideanSpace ℝ (Fin n × Fin n)}
    (hv : ∀ k, AEStronglyMeasurable (v k) μ) (hv₀ : AEStronglyMeasurable v₀ μ)
    (hD : MemLp D 2 μ) (hz : ∀ᵐ x ∂μ, v₀ x = 0 → D x = 0)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun k => v k x) atTop (𝓝 (v₀ x))) :
    Tendsto (fun k => eLpNorm (fun x => normDerivative (v k x) (D x) -
      normDerivative (v₀ x) (D x)) 2 μ) atTop (𝓝 0) := by
  let e := fun k x => normDerivative (v k x) (D x) - normDerivative (v₀ x) (D x)
  have hm k : MemLp (e k) 2 μ :=
    (normDerivative_memLp (hv k) hD).sub (normDerivative_memLp hv₀ hD)
  apply vector_eLpNorm_tendsto_of_integral_sq hm
  have hb : ∀ k, ∀ᵐ x ∂μ, ‖‖e k x‖ ^ 2‖ ≤ 4 * ‖D x‖ ^ 2 := by
    intro k
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h₁ := normDerivative_norm_le (v k x) (D x)
    have h₂ := normDerivative_norm_le (v₀ x) (D x)
    have h : ‖e k x‖ ≤ 2 * ‖D x‖ :=
      (norm_sub_le _ _).trans (by linarith)
    nlinarith [norm_nonneg (e k x), norm_nonneg (D x)]
  have hp : ∀ᵐ x ∂μ, Tendsto (fun k => ‖e k x‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [ht, hz] with x hx hzero
    by_cases h0 : v₀ x = 0
    · have he : ∀ k, e k x = 0 := by
        intro k
        simp only [e, hzero h0, normDerivative_zero_right, sub_self]
      simp only [he, norm_zero, zero_pow (by decide : 2 ≠ 0)]
      exact tendsto_const_nhds
    · have h := ((normDerivative_continuousAt (v₀ x) (D x) h0).tendsto.comp
        (hx.prodMk_nhds tendsto_const_nhds)).sub_const (normDerivative (v₀ x) (D x))
      simpa only [Function.comp_apply, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), e]
        using h.norm.pow 2
  have h := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun k x => ‖e k x‖ ^ 2) (f := fun _ => (0 : ℝ)) (fun x => 4 * ‖D x‖ ^ 2)
    (fun k => (hm k).aestronglyMeasurable.norm.pow 2)
    (((memLp_two_iff_integrable_sq_norm hD.aestronglyMeasurable).mp hD).const_mul 4) hb hp
  simpa only [integral_zero] using h

private theorem normDerivative_fixed_tendsto
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    {v : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {v₀ : Ω → EuclideanSpace ℝ (Fin n)}
    {D : Ω → EuclideanSpace ℝ (Fin n × Fin n)}
    (hv : ∀ k, AEStronglyMeasurable (v k) μ) (hv₀ : AEStronglyMeasurable v₀ μ)
    (hD : MemLp D 2 μ) (hz : ∀ᵐ x ∂μ, v₀ x = 0 → D x = 0)
    (ht : TendstoInMeasure μ v atTop v₀) :
    Tendsto (fun k => eLpNorm (fun x => normDerivative (v k x) (D x) -
      normDerivative (v₀ x) (D x)) 2 μ) atTop (𝓝 0) := by
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ms, _, hms⟩ := (ht.comp hns).exists_seq_tendsto_ae
  exact ⟨ms, normDerivative_fixed_tendsto_ae (fun k => hv (ns (ms k))) hv₀ hD hz hms⟩

/-- Strong physical L² convergence of values and derivatives gives the norm-gradient limit.
The zero-set locality condition is explicit here and is produced by the native bundle theorem. -/
theorem normDerivative_tendsto
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    {v : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {v₀ : Ω → EuclideanSpace ℝ (Fin n)}
    {D : ℕ → Ω → EuclideanSpace ℝ (Fin n × Fin n)}
    {D₀ : Ω → EuclideanSpace ℝ (Fin n × Fin n)}
    (hv : ∀ k, AEStronglyMeasurable (v k) μ) (hv₀ : AEStronglyMeasurable v₀ μ)
    (hD : ∀ k, MemLp (D k) 2 μ) (hD₀ : MemLp D₀ 2 μ)
    (hz : ∀ᵐ x ∂μ, v₀ x = 0 → D₀ x = 0)
    (htv : TendstoInMeasure μ v atTop v₀)
    (htD : Tendsto (fun k => eLpNorm (fun x => D k x - D₀ x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (fun x => normDerivative (v k x) (D k x) -
      normDerivative (v₀ x) (D₀ x)) 2 μ) atTop (𝓝 0) := by
  have hfix := normDerivative_fixed_tendsto hv hv₀ hD₀ hz htv
  have hfirst : Tendsto (fun k => eLpNorm
      (fun x => normDerivative (v k x) (D k x - D₀ x)) 2 μ) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htD
      (fun _ => bot_le) (fun k => ?_)
    exact eLpNorm_mono_ae
      (normDerivative_memLp (hv k) ((hD k).sub hD₀)).aestronglyMeasurable
      (Eventually.of_forall fun x => normDerivative_norm_le _ _)
  have hbound k : eLpNorm (fun x => normDerivative (v k x) (D k x) -
      normDerivative (v₀ x) (D₀ x)) 2 μ ≤
        eLpNorm (fun x => normDerivative (v k x) (D k x - D₀ x)) 2 μ +
          eLpNorm (fun x => normDerivative (v k x) (D₀ x) -
            normDerivative (v₀ x) (D₀ x)) 2 μ := by
    have he : (fun x => normDerivative (v k x) (D k x) - normDerivative (v₀ x) (D₀ x)) =
        (fun x => normDerivative (v k x) (D k x - D₀ x)) +
          (fun x => normDerivative (v k x) (D₀ x) - normDerivative (v₀ x) (D₀ x)) := by
      funext x
      rw [Pi.add_apply, normDerivative_sub]
      abel
    rw [he]
    exact eLpNorm_add_le (by norm_num)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hfirst.add hfix) (fun _ => bot_le) hbound

/-- The actual norm derivative of a native Hodge element is a physical L² class. -/
def completedNormDerivative (g : SmoothRiemannianMetric I M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := I) (c n))
    (u : HodgeDomain g) : Lp (FiberCoordinates (E := E)) 2 (riemannianVolumeMeasure I M g) :=
  (normDerivative_memLp (Lp.aestronglyMeasurable (covectorCoordinates g c hc
    (realize (baseCore g) u))) (Lp.memLp (covariantCoordinates g c hc u))).toLp _

/-- Actual value and connection convergence produce strong convergence of the norm derivative. -/
theorem completedNormDerivative_tendsto (g : SmoothRiemannianMetric I M)
    (κ : ℝ) (hκ : 0 ≤ κ) (hRic : RicciLower g κ)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := I) (c n))
    {u : ℕ → HodgeDomain g} {u₀ : HodgeDomain g} (hu : Tendsto u atTop (𝓝 u₀)) :
    Tendsto (fun k => completedNormDerivative g c hc (u k)) atTop
      (𝓝 (completedNormDerivative g c hc u₀)) := by
  have hv := ((covectorCoordinates g c hc).continuous.comp
    (realize (baseCore g)).continuous).continuousAt.tendsto.comp hu
  have hD := (covariantCoordinates g c hc).continuous.continuousAt.tendsto.comp hu
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ _ _ _).mpr
  apply normDerivative_tendsto
    (fun k => Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
    (fun k => Lp.memLp _) (Lp.memLp _)
  · filter_upwards [covariantCoordinates_zero_on_norm_zero g κ hκ hRic c hc u₀,
      covectorCoordinates_physicalNorm g c hc (realize (baseCore g) u₀)] with x hz hn
    intro hx
    exact hz (hn.symm.trans (by rw [hx, norm_zero]))
  · exact tendstoInMeasure_of_tendsto_Lp hv
  · exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hD

/-- The fiber-norm derivative depends continuously on the original Hodge graph element. -/
theorem completedNormDerivative_continuous (g : SmoothRiemannianMetric I M)
    (κ : ℝ) (hκ : 0 ≤ κ) (hRic : RicciLower g κ)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := I) (c n)) :
    Continuous (completedNormDerivative g c hc) := by
  apply continuous_iff_seqContinuous.mpr
  intro u u₀ hu
  exact completedNormDerivative_tendsto g κ hκ hRic c hc hu

omit [SigmaCompactSpace M] [I.Boundaryless] in
/-- The compact norm derivative has its physical totalized coordinate formula. -/
theorem core_normGradient_coordinates (g : SmoothRiemannianMetric I M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := I) (c n))
    (α : compactForms (I := I) (M := M) 1) (x : M) (i : Fin (Module.finrank ℝ E)) :
    g.inner x (smoothOrthoFrame g (c (frameIndex c hc x)) i x)
      (CovectorWeakNorm.normGradient g α.val x) =
      normDerivative (fiberCoordinates g c hc x (asCovector α.val x))
        (coreDerivativeCoordinates g c hc α.val x) i := by
  rw [CovectorWeakNorm.normGradient, map_smul, smul_eq_mul, inner_gradFun_right]
  have hd := covectorPair_mvfderiv g α.val α.val x
    (smoothOrthoFrame g (c (frameIndex c hc x)) i x)
  change mvfderiv I (normSq g α.val) x _ = _ at hd
  change (2 * Real.sqrt (normSq g α.val x))⁻¹ *
    mvfderiv I (normSq g α.val) x (smoothOrthoFrame g (c (frameIndex c hc x)) i x) = _
  rw [hd]
  have he : connectionRow i (coreDerivativeCoordinates g c hc α.val x) =
      fiberCoordinates g c hc x ((cotangentCov (LeviCivita g)).toFun (asCovector α.val) x
        (smoothOrthoFrame g (c (frameIndex c hc x)) i x)) := rfl
  change (2 * Real.sqrt (normSq g α.val x))⁻¹ * _ =
    ‖fiberCoordinates g c hc x (asCovector α.val x)‖⁻¹ *
      ⟪connectionRow i (coreDerivativeCoordinates g c hc α.val x),
        fiberCoordinates g c hc x (asCovector α.val x)⟫_ℝ
  rw [he, fiberCoordinates_inner, coreCoordinates_norm]
  rw [covectorPair_symm g x (asCovector α.val x)]
  simp only [coreNorm, mul_inv_rev]
  ring

/-- On each compact core, the completed derivative is the literal physical formula. -/
theorem completedNormDerivative_core_ae (g : SmoothRiemannianMetric I M)
    (κ : ℝ) (hκ : 0 ≤ κ) (hRic : RicciLower g κ)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := I) (c n))
    (α : compactForms (I := I) (M := M) 1) :
    ∀ᵐ x ∂(riemannianVolumeMeasure I M g),
      completedNormDerivative g c hc (coreInclusion (baseCore g) α) x =
        normDerivative (fiberCoordinates g c hc x (asCovector α.val x))
          (coreDerivativeCoordinates g c hc α.val x) := by
  have h := (normDerivative_memLp (Lp.aestronglyMeasurable (covectorCoordinates g c hc
    (realize (baseCore g) (coreInclusion (baseCore g) α))))
      (Lp.memLp (covariantCoordinates g c hc (coreInclusion (baseCore g) α)))).coeFn_toLp
  change completedNormDerivative g c hc (coreInclusion (baseCore g) α) =ᵐ[_] _ at h
  rw [((baseCore_spec g).2.2.1.2.2.2.2.2.1 α).1, covectorCoordinates_core,
    covariantCoordinates_core g κ hκ hRic] at h
  filter_upwards [h, (coreCoordinates_memLp g c hc α).coeFn_toLp,
    (coreDerivativeCoordinates_memLp g c hc α).coeFn_toLp] with x hx hv hD
  exact hx.trans (congrArg₂ normDerivative hv hD)

/-- The scalar H¹ norm difference is exactly its physical value and derivative differences. -/
theorem coreNormH1_sub_norm_sq (g : SmoothRiemannianMetric I M)
    (κ : ℝ) (hκ : 0 ≤ κ) (hRic : RicciLower g κ)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := I) (c n))
    (α β : compactForms (I := I) (M := M) 1) :
    ‖coreNormH1 g α - coreNormH1 g β‖ ^ 2 =
      ‖physicalNorm g (oneL2 (baseCore g) α) - physicalNorm g (oneL2 (baseCore g) β)‖ ^ 2 +
      ‖completedNormDerivative g c hc (coreInclusion (baseCore g) α) -
        completedNormDerivative g c hc (coreInclusion (baseCore g) β)‖ ^ 2 := by
  have h := (scalarGlobalGradient_sub_energy g (coreNormH1 g α) (coreNormH1 g β)).2.2
  rw [map_sub, scalarH1ToL2_coreNormH1, scalarH1ToL2_coreNormH1] at h
  rw [h]
  congr 1
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coreNormH1_gradient_ae g α, coreNormH1_gradient_ae g β,
    completedNormDerivative_core_ae g κ hκ hRic c hc α,
    completedNormDerivative_core_ae g κ hκ hRic c hc β,
    Lp.coeFn_sub (completedNormDerivative g c hc (coreInclusion (baseCore g) α))
      (completedNormDerivative g c hc (coreInclusion (baseCore g) β))] with x ha hb hDa hDb hs
  rw [ha, hb, hs]
  simp only [Pi.sub_apply]
  rw [hDa, hDb, PiLp.inner_apply]
  rw [g_inner_eq_orthonormal_parseval_sum g x _ _
    (fun i => smoothOrthoFrame g (c (frameIndex c hc x)) i x)
    (selected_frame_orthonormal g c hc x)]
  apply Finset.sum_congr rfl
  intro i _
  rw [g.symm x _ (smoothOrthoFrame g (c (frameIndex c hc x)) i x), map_sub]
  rw [core_normGradient_coordinates, core_normGradient_coordinates]
  rfl

/-- Every genuine original core approximation converges after taking the fiber norm in scalar H¹. -/
theorem formNorm_core_sequence_tendsto (g : SmoothRiemannianMetric I M)
    (κ : ℝ) (hκ : 0 ≤ κ) (hRic : RicciLower g κ)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := I) (c n))
    (u : HodgeDomain g) (α : ℕ → compactForms (I := I) (M := M) 1)
    (hα : Tendsto (fun n => coreInclusion (baseCore g) (α n)) atTop (𝓝 u)) :
    Tendsto (fun n => coreNormH1 g (α n)) atTop (𝓝 (formNorm g κ hκ hRic u)) := by
  have hN : Tendsto (fun n => physicalNorm g (oneL2 (baseCore g) (α n))) atTop
      (𝓝 (physicalNorm g (realize (baseCore g) u))) := by
    have h := ((physicalNorm_lipschitz g).continuous.comp
      (realize (baseCore g)).continuous).continuousAt.tendsto.comp hα
    exact h.congr' (Eventually.of_forall fun n => by
      simp only [Function.comp_def]
      rw [((baseCore_spec g).2.2.1.2.2.2.2.2.1 (α n)).1])
  have hD := completedNormDerivative_tendsto g κ hκ hRic c hc hα
  have hp₁ : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_fst
  have hp₂ : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_snd
  have hsq : Tendsto (fun p : ℕ × ℕ => ‖coreNormH1 g (α p.1) -
      coreNormH1 g (α p.2)‖ ^ 2) atTop (𝓝 0) := by
    have h := (((hN.comp hp₁).sub (hN.comp hp₂)).norm.pow 2).add
      (((hD.comp hp₁).sub (hD.comp hp₂)).norm.pow 2)
    simpa only [coreNormH1_sub_norm_sq g κ hκ hRic c hc, Function.comp_def, sub_self, norm_zero,
      zero_pow (by decide : 2 ≠ 0), zero_add] using h
  have hC : CauchySeq (fun n => coreNormH1 g (α n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have he := hsq.eventually (gt_mem_nhds (sq_pos_of_pos hε))
    obtain ⟨N, hNN⟩ := eventually_atTop_prod_self'.mp he
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp (hNN m hm n hn)
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hC
  have hsa := (scalarH1ToL2 g).continuous.continuousAt.tendsto.comp ha
  have hab : scalarH1ToL2 g a = physicalNorm g (realize (baseCore g) u) := by
    simp only [Function.comp_def, scalarH1ToL2_coreNormH1] at hsa
    exact tendsto_nhds_unique hsa hN
  have hea : a = formNorm g κ hκ hRic u :=
    scalarH1ToL2_injective g (hab.trans (formNorm_spec g κ hκ hRic u).1.symm)
  rwa [hea] at ha

/-- The native norm difference is recovered from its actual physical value and derivative. -/
theorem formNorm_sub_norm_sq (g : SmoothRiemannianMetric I M)
    (κ : ℝ) (hκ : 0 ≤ κ) (hRic : RicciLower g κ)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := I) (c n))
    (u v : HodgeDomain g) :
    ‖formNorm g κ hκ hRic u - formNorm g κ hκ hRic v‖ ^ 2 =
      ‖physicalNorm g (realize (baseCore g) u) - physicalNorm g (realize (baseCore g) v)‖ ^ 2 +
      ‖completedNormDerivative g c hc u - completedNormDerivative g c hc v‖ ^ 2 := by
  obtain ⟨α, hα⟩ := hodgeDomain_core_sequence g u
  obtain ⟨β, hβ⟩ := hodgeDomain_core_sequence g v
  have ha := formNorm_core_sequence_tendsto g κ hκ hRic c hc u α hα
  have hb := formNorm_core_sequence_tendsto g κ hκ hRic c hc v β hβ
  have hNa := ((physicalNorm_lipschitz g).continuous.comp
    (realize (baseCore g)).continuous).continuousAt.tendsto.comp hα
  have hNb := ((physicalNorm_lipschitz g).continuous.comp
    (realize (baseCore g)).continuous).continuousAt.tendsto.comp hβ
  have hDa := completedNormDerivative_tendsto g κ hκ hRic c hc hα
  have hDb := completedNormDerivative_tendsto g κ hκ hRic c hc hβ
  have hleft := (ha.sub hb).norm.pow 2
  have hright := ((hNa.sub hNb).norm.pow 2).add ((hDa.sub hDb).norm.pow 2)
  apply tendsto_nhds_unique (hleft.congr' (Eventually.of_forall fun n => ?_)) hright
  simp only [Function.comp_def]
  rw [((baseCore_spec g).2.2.1.2.2.2.2.2.1 (α n)).1,
    ((baseCore_spec g).2.2.1.2.2.2.2.2.1 (β n)).1]
  exact coreNormH1_sub_norm_sq g κ hκ hRic c hc (α n) (β n)

/-- The canonical fiber norm is strongly continuous in the original minimal Hodge graph topology. -/
theorem formNorm_continuous (g : SmoothRiemannianMetric I M)
    (κ : ℝ) (hκ : 0 ≤ κ) (hRic : RicciLower g κ) :
    Continuous (formNorm g κ hκ hRic) := by
  classical
  cases isEmpty_or_nonempty M with
  | inl he =>
      let := he
      have hz (a : ScalarDomain g) : a = 0 := by
        apply scalarH1ToL2_injective g
        apply Lp.ext
        exact Eventually.of_forall fun x => isEmptyElim x
      have hh : formNorm g κ hκ hRic = fun _ => 0 := funext fun u => hz _
      rw [hh]
      exact continuous_const
  | inr he =>
      let := he
      obtain ⟨c, hc⟩ := exists_frame_centers (I := I) (M := M)
      apply continuous_iff_seqContinuous.mpr
      intro u u₀ hu
      have hN := ((physicalNorm_lipschitz g).continuous.comp
        (realize (baseCore g)).continuous).continuousAt.tendsto.comp hu
      have hD := completedNormDerivative_tendsto g κ hκ hRic c hc hu
      have hsq : Tendsto (fun n => ‖formNorm g κ hκ hRic (u n) -
          formNorm g κ hκ hRic u₀‖ ^ 2) atTop (𝓝 0) := by
        have h := ((hN.sub_const (physicalNorm g (realize (baseCore g) u₀))).norm.pow 2).add
          ((hD.sub_const (completedNormDerivative g c hc u₀)).norm.pow 2)
        simpa only [formNorm_sub_norm_sq g κ hκ hRic c hc, Function.comp_def,
          sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add] using h
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      have h := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
      simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using h

/-- Genuine compact scalar regularizations approximate the completed norm in its minimal domain. -/
theorem formNorm_approximating_cores (g : SmoothRiemannianMetric I M)
    (κ : ℝ) (hκ : 0 ≤ κ) (hRic : RicciLower g κ) (u : HodgeDomain g) :
    ∃ (α : ℕ → compactForms (I := I) (M := M) 1)
      (f : ℕ → compactScalars (I := I) (M := M)),
      Tendsto (fun n => coreInclusion (baseCore g) (α n)) atTop (𝓝 u) ∧
      Tendsto (fun n => scalarLift g (f n)) atTop (𝓝 (formNorm g κ hκ hRic u)) := by
  obtain ⟨α, hα⟩ := hodgeDomain_core_sequence g u
  have hν : Tendsto (fun n => coreNormH1 g (α n)) atTop
      (𝓝 (formNorm g κ hκ hRic u)) := by
    have h := (formNorm_continuous g κ hκ hRic).continuousAt.tendsto.comp hα
    exact h.congr' (Eventually.of_forall fun n => formNorm_core g κ hκ hRic (α n))
  have hm : ∀ n, ∃ k, dist (scalarLift g
      (coreRegularization g (α n) (normEpsilon k) (normEpsilon_pos k)))
        (coreNormH1 g (α n)) < normEpsilon n := by
    intro n
    have h := (tendsto_iff_dist_tendsto_zero.mp (coreNormH1_tendsto g (α n))).eventually
      (gt_mem_nhds (normEpsilon_pos n))
    exact h.exists
  choose k hk using hm
  let f := fun n => coreRegularization g (α n) (normEpsilon (k n)) (normEpsilon_pos (k n))
  have he : Tendsto (fun n => scalarLift g (f n) - coreNormH1 g (α n)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => ?_) (normEpsilon_tendsto.mono_right nhdsWithin_le_nhds)
    exact (by simpa only [dist_eq_norm] using (hk n).le)
  refine ⟨α, f, hα, ?_⟩
  have h := he.add hν
  simpa only [sub_add_cancel, zero_add] using h

/-- All approved minimal scalar norm conclusions hold for the actual native fiber norm. -/
theorem formNorm_contract (g : SmoothRiemannianMetric I M)
    (κ : ℝ) (hκ : 0 ≤ κ) (hRic : RicciLower g κ) :
    FormNorm g κ (physicalNorm g) (formNorm g κ hκ hRic) := by
  refine ⟨formNorm_continuous g κ hκ hRic, ?_, ?_, ?_, ?_⟩
  · apply scalarH1ToL2_injective g
    rw [(formNorm_spec g κ hκ hRic 0).1, (realize (baseCore g)).map_zero,
      physicalNorm_zero, (scalarH1ToL2 g).map_zero]
  · intro u
    have hs := formNorm_spec g κ hκ hRic u
    refine ⟨hs.1, hs.2.1, hs.2.2, (scalarGlobalGradient_energy g _).1, ?_,
      formNorm_approximating_cores g κ hκ hRic u⟩
    have h := (scalarGlobalGradient_pairing g (formNorm g κ hκ hRic u)
      (formNorm g κ hκ hRic u)).2
    change _ = ⟪formNorm g κ hκ hRic u, formNorm g κ hκ hRic u⟫_ℝ -
      ⟪scalarH1ToL2 g (formNorm g κ hκ hRic u), scalarH1ToL2 g (formNorm g κ hκ hRic u)⟫_ℝ
    linarith
  · intro α
    rw [formNorm_core g κ hκ hRic]
    refine ⟨coreNormH1_kato g α,
      fun n => coreRegularization g α (normEpsilon n) (normEpsilon_pos n), ?_, ?_⟩
    · intro n x
      rfl
    · exact coreNormH1_tendsto g α
  · exact formNorm_unique g κ hκ hRic


/-- Multiplication uses the original degree-zero wedge and retains compact support. -/
def compactScalarCovector (f : C^∞⟮I, M; ℝ⟯)
    (β : compactForms (I := I) (M := M) 1) : compactForms (I := I) (M := M) 1 :=
  ⟨multiply f β.val, by
    change IsCompact (closure {x : M | multiply f β.val x ≠ 0})
    apply β.property.of_isClosed_subset isClosed_closure
    apply closure_mono
    intro x hx hz
    apply hx
    have h := wedge_ofFunctionMap_apply f β.val x
    change multiply f β.val x = f x • β.val x at h
    rw [h, hz, smul_zero]⟩

omit [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
/-- The physical covariant derivative has the genuine scalar-covector product rule. -/
theorem cotangentCov_multiply (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (β : DifferentialForm I M 1) (x : M) (v : TangentSpace I x) :
    (cotangentCov (LeviCivita g)).toFun (asCovector (multiply f β)) x v =
      f x • (cotangentCov (LeviCivita g)).toFun (asCovector β) x v +
        mvfderiv I f x v • asCovector β x := by
  have he : asCovector (multiply f β) = (f : M → ℝ) • asCovector β := by
    funext y
    exact asCovector_multiply f β y
  rw [he]
  have h := (cotangentCov (LeviCivita g)).isCovariantDerivativeOnUniv.leibniz
    ((asCovector_contMDiff β x).mdifferentiableAt (by simp))
    ((f.contMDiff x).mdifferentiableAt (by simp))
  exact congrArg (fun T => T v) h

omit [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
private lemma covectorPair_smul_self (g : SmoothRiemannianMetric I M) (x : M)
    (t : ℝ) (a : Covector (I := I) x) :
    covectorPair g x (t • a) (t • a) = t ^ 2 * covectorPair g x a a := by
  simp_rw [covectorPair_eq_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [smul_apply, smul_eq_mul]
  ring

omit [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
private lemma covectorPair_add_self_le (g : SmoothRiemannianMetric I M) (x : M)
    (a b : Covector (I := I) x) :
    covectorPair g x (a + b) (a + b) ≤
      2 * covectorPair g x a a + 2 * covectorPair g x b b := by
  simp_rw [covectorPair_eq_sum]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  simp only [add_apply]
  nlinarith [sq_nonneg (a (smoothOrthoFrame g x i x) - b (smoothOrthoFrame g x i x))]

omit [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
/-- The actual scalar-covector product has the physical first-order bound. -/
theorem compactScalarCovector_energy_bound (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (β : compactForms (I := I) (M := M) 1) (x : M) :
    connectionEnergy g (compactScalarCovector f β).val x ≤
      2 * (f x) ^ 2 * connectionEnergy g β.val x +
        2 * normSq g β.val x * g.inner x (gradFun g f x) (gradFun g f x) := by
  classical
  have he (i j : Fin (Module.finrank ℝ E)) :
      g.inner x (smoothOrthoFrame g x i x) (smoothOrthoFrame g x j x) =
        if i = j then (1 : ℝ) else 0 := by
    let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
    exact smoothOrthoFrame_orthonormal_at_center g x i j
  rw [g_inner_eq_orthonormal_parseval_sum g x (gradFun g f x) (gradFun g f x)
    (fun i => smoothOrthoFrame g x i x) he]
  simp only [connectionEnergy, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  change covectorPair g x
    ((cotangentCov (LeviCivita g)).toFun (asCovector (multiply f β.val)) x
      (smoothOrthoFrame g x i x))
    ((cotangentCov (LeviCivita g)).toFun (asCovector (multiply f β.val)) x
      (smoothOrthoFrame g x i x)) ≤ _
  rw [cotangentCov_multiply]
  have h := covectorPair_add_self_le g x
    (f x • (cotangentCov (LeviCivita g)).toFun (asCovector β.val) x
      (smoothOrthoFrame g x i x))
    (mvfderiv I f x (smoothOrthoFrame g x i x) • asCovector β.val x)
  rw [covectorPair_smul_self, covectorPair_smul_self] at h
  rw [g.symm x (smoothOrthoFrame g x i x) (gradFun g f x), inner_gradFun]
  change _ ≤ 2 * (f x) ^ 2 * _ +
    2 * normSq g β.val x * (mvfderiv I f x (smoothOrthoFrame g x i x) *
      mvfderiv I f x (smoothOrthoFrame g x i x))
  dsimp only [normSq]
  nlinarith


/-- The scalar compact lift is the original linear map on its actual core. -/
def scalarLiftLinear (g : SmoothRiemannianMetric I M) :
    compactScalars (I := I) (M := M) →ₗ[ℝ] ScalarDomain g where
  toFun := scalarLift g
  map_add' f h := by
    apply scalarH1ToL2_injective g
    rw [map_add]
    apply Lp.ext
    filter_upwards [scalarLift_ae g (f + h), scalarLift_ae g f, scalarLift_ae g h,
      Lp.coeFn_add (scalarH1ToL2 g (scalarLift g f)) (scalarH1ToL2 g (scalarLift g h))]
        with x ha hb hc hd
    rw [ha, hd, Pi.add_apply, hb, hc]
    rfl
  map_smul' t f := by
    apply scalarH1ToL2_injective g
    rw [map_smul]
    apply Lp.ext
    filter_upwards [scalarLift_ae g (t • f), scalarLift_ae g f,
      Lp.coeFn_smul t (scalarH1ToL2 g (scalarLift g f))] with x ha hb hc
    simp only [RingHom.id_apply]
    rw [ha, hc, Pi.smul_apply, hb]
    rfl

omit [BoundarylessManifold I M] in
/-- The same scalar compact core is dense, including empty and zero-rank models. -/
theorem scalarLift_dense (g : SmoothRiemannianMetric I M) : DenseRange (scalarLiftLinear g) := by
  apply (dense_scalar_lifts_tensorH1Compl g).mono
  rintro a ⟨f, hf, hfc, rfl⟩
  exact ⟨⟨⟨f, hf⟩, hfc⟩, rfl⟩

/-- Scalar multiplication by a fixed compact covector is linear at the original core. -/
def compactScalarCovectorLinear (β : compactForms (I := I) (M := M) 1) :
    compactScalars (I := I) (M := M) →ₗ[ℝ] compactForms (I := I) (M := M) 1 where
  toFun f := compactScalarCovector f.val β
  map_add' f h := by
    apply Subtype.ext
    apply ContMDiffSection.ext
    intro x
    have hf := wedge_ofFunctionMap_apply f.val β.val x
    have hh := wedge_ofFunctionMap_apply h.val β.val x
    have hfh := wedge_ofFunctionMap_apply (f + h).val β.val x
    change multiply (f + h).val β.val x = (multiply f.val β.val + multiply h.val β.val) x
    change multiply f.val β.val x = f.val x • β.val x at hf
    change multiply h.val β.val x = h.val x • β.val x at hh
    change multiply (f + h).val β.val x = (f.val x + h.val x) • β.val x at hfh
    rw [hfh, DifferentialForm.add_apply, hf, hh, add_smul]
  map_smul' t f := by
    apply Subtype.ext
    apply ContMDiffSection.ext
    intro x
    have hf := wedge_ofFunctionMap_apply f.val β.val x
    have htf := wedge_ofFunctionMap_apply (t • f).val β.val x
    change multiply (t • f).val β.val x = (t • multiply f.val β.val) x
    change multiply f.val β.val x = f.val x • β.val x at hf
    change multiply (t • f).val β.val x = (t * f.val x) • β.val x at htf
    rw [htf, DifferentialForm.smul_apply, hf, smul_smul]

omit [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
/-- Literal scalar multiplication gives its physical mass pointwise. -/
theorem compactScalarCovector_normSq (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (β : compactForms (I := I) (M := M) 1) (x : M) :
    normSq g (compactScalarCovector f β).val x = (f x) ^ 2 * normSq g β.val x := by
  change covectorPair g x (asCovector (multiply f β.val) x)
    (asCovector (multiply f β.val) x) = _
  rw [asCovector_multiply, covectorPair_smul_self]
  rfl

/-- The scalar core product has a bounded covariant H¹ lift from its actual physical estimate. -/
theorem compactScalarCovector_bound (g : SmoothRiemannianMetric I M)
    (β : compactForms (I := I) (M := M) 1) :
    ∃ K : ℝ, ∀ f : compactScalars (I := I) (M := M),
      ‖connectionLift g (compactScalarCovector f.val β)‖ ≤ K * ‖scalarLift g f‖ := by
  obtain ⟨C, hC, hb⟩ := compact_covector_bounds g β
  refine ⟨Real.sqrt (3 * C), fun f => ?_⟩
  let μ := riemannianVolumeMeasure I M g
  have hf : Integrable (fun x => (f.val x) ^ 2) μ :=
    Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
      (f.val.contMDiff.continuous.pow 2)
      (by
        apply HasCompactSupport.of_support_subset_isCompact f.property
        intro x hx
        apply subset_closure
        intro hz
        apply hx
        change (f.val x) ^ 2 = 0
        rw [hz]
        norm_num)
  have hd := scalarLift_gradient_integrable g f
  have hv : (∫ x, normSq g (compactScalarCovector f.val β).val x ∂μ) ≤
      C * ∫ x, (f.val x) ^ 2 ∂μ := by
    rw [← integral_const_mul]
    apply integral_mono_ae
      (integrable_covectorPair g (compactScalarCovector f.val β)
        (compactScalarCovector f.val β).val) (hf.const_mul C)
    filter_upwards with x
    change normSq g (compactScalarCovector f.val β).val x ≤ C * (f.val x) ^ 2
    rw [compactScalarCovector_normSq]
    nlinarith [mul_le_mul_of_nonneg_left (hb x).1 (sq_nonneg (f.val x))]
  have he : (∫ x, connectionEnergy g (compactScalarCovector f.val β).val x ∂μ) ≤
      2 * C * ∫ x, (f.val x) ^ 2 ∂μ +
        2 * C * ∫ x, g.inner x (gradFun g f.val x) (gradFun g f.val x) ∂μ := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hf.const_mul (2 * C)) (hd.const_mul (2 * C))]
    apply integral_mono_ae (integrable_connectionEnergy g (compactScalarCovector f.val β))
      ((hf.const_mul (2 * C)).add (hd.const_mul (2 * C)))
    filter_upwards with x
    have h := compactScalarCovector_energy_bound g f.val β x
    have h₁ := mul_le_mul_of_nonneg_left (hb x).2 (sq_nonneg (f.val x))
    have h₂ := mul_le_mul_of_nonneg_right (hb x).1
      (metric_inner_self_nonneg g x (gradFun g f.val x))
    simp only [Pi.add_apply]
    nlinarith
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), connectionLift_norm_sq, oneL2_norm_sq,
    scalarLift_norm_sq]
  have hd0 : 0 ≤ ∫ x, g.inner x (gradFun g f.val x) (gradFun g f.val x) ∂μ :=
    integral_nonneg fun x => metric_inner_self_nonneg g x _
  nlinarith [mul_nonneg hC hd0]

/-- Actual scalar H¹ functions multiply a fixed compact smooth covector in covariant H¹. -/
def scalarCovectorH1 (g : SmoothRiemannianMetric I M)
    (β : compactForms (I := I) (M := M) 1) : ScalarDomain g →L[ℝ] TensorH1Compl g 0 1 :=
  ((connectionLiftLinear g).comp (compactScalarCovectorLinear β)).extendOfNorm
    (scalarLiftLinear g)

/-- The completed scalar-covector multiplication retains the literal compact core. -/
theorem scalarCovectorH1_core (g : SmoothRiemannianMetric I M)
    (β : compactForms (I := I) (M := M) 1) (f : compactScalars (I := I) (M := M)) :
    scalarCovectorH1 g β (scalarLift g f) =
      connectionLift g (compactScalarCovector f.val β) :=
  LinearMap.extendOfNorm_eq (scalarLift_dense g) (compactScalarCovector_bound g β) f

/-- Scalar H¹ multiplication by a compact covector lies in the original minimal Hodge domain. -/
def scalarCovectorHodge (g : SmoothRiemannianMetric I M)
    (β : compactForms (I := I) (M := M) 1) : ScalarDomain g →L[ℝ] HodgeDomain g :=
  (connectionH1ToHodge g).comp (scalarCovectorH1 g β)

/-- The Hodge product realizes precisely the original degree-zero wedge on compact cores. -/
theorem scalarCovectorHodge_core (g : SmoothRiemannianMetric I M)
    (β : compactForms (I := I) (M := M) 1) (f : compactScalars (I := I) (M := M)) :
    scalarCovectorHodge g β (scalarLift g f) =
      coreInclusion (baseCore g) (compactScalarCovector f.val β) := by
  change connectionH1ToHodge g (scalarCovectorH1 g β (scalarLift g f)) = _
  rw [scalarCovectorH1_core, connectionH1ToHodge_core]


omit [BoundarylessManifold I M] in
/-- Scalar approximants are produced in the original compact smooth core. -/
theorem scalarDomain_core_sequence (g : SmoothRiemannianMetric I M) (b : ScalarDomain g) :
    ∃ f : ℕ → compactScalars (I := I) (M := M),
      Tendsto (fun n => scalarLift g (f n)) atTop (𝓝 b) := by
  obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.mp (scalarLift_dense g b)
  choose f hf using hv
  exact ⟨f, hlim.congr' (Eventually.of_forall fun n => (hf n).symm)⟩

/-- Completed multiplication has its literal physical scalar-covector value. -/
theorem scalarCovectorHodge_coordinates (g : SmoothRiemannianMetric I M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := I) (c n))
    (β : compactForms (I := I) (M := M) 1) (b : ScalarDomain g) :
    ∀ᵐ x ∂(riemannianVolumeMeasure I M g),
      covectorCoordinates g c hc (realize (baseCore g) (scalarCovectorHodge g β b)) x =
        scalarH1ToL2 g b x • fiberCoordinates g c hc x (asCovector β.val x) := by
  obtain ⟨f, hf⟩ := scalarDomain_core_sequence g b
  have hcont := (covectorCoordinates g c hc).continuous.comp
    ((realize (baseCore g)).continuous.comp (scalarCovectorHodge g β).continuous)
  have hv := hcont.continuousAt.tendsto.comp hf
  have hs := (scalarH1ToL2 g).continuous.continuousAt.tendsto.comp hf
  apply lp_limit_pointwise_relation _ _ _ _ hs hv
    (fun x t => t • fiberCoordinates g c hc x (asCovector β.val x))
    (fun _ => continuous_id.smul continuous_const)
  intro n
  simp only [Function.comp_apply]
  rw [scalarCovectorHodge_core, ((baseCore_spec g).2.2.1.2.2.2.2.2.1 _).1,
    covectorCoordinates_core]
  filter_upwards [scalarLift_ae g (f n),
    (coreCoordinates_memLp g c hc (compactScalarCovector (f n).val β)).coeFn_toLp]
      with x hs hv
  change coreCoordinateLp g c hc (compactScalarCovector (f n).val β) x =
    fiberCoordinates g c hc x (asCovector (compactScalarCovector (f n).val β).val x) at hv
  rw [hs, hv]
  change fiberCoordinates g c hc x (asCovector (multiply (f n).val β.val) x) = _
  rw [asCovector_multiply, map_smul]

omit [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
/-- The actual selected-frame derivative of a compact product retains both Leibniz terms. -/
theorem compactScalarCovector_derivative_coordinates (g : SmoothRiemannianMetric I M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := I) (c n))
    (f : C^∞⟮I, M; ℝ⟯) (β : compactForms (I := I) (M := M) 1)
    (x : M) (i j : Fin (Module.finrank ℝ E)) :
    coreDerivativeCoordinates g c hc (compactScalarCovector f β).val x (i, j) =
      f x * coreDerivativeCoordinates g c hc β.val x (i, j) +
        g.inner x (smoothOrthoFrame g (c (frameIndex c hc x)) i x) (gradFun g f x) *
          fiberCoordinates g c hc x (asCovector β.val x) j := by
  change ((cotangentCov (LeviCivita g)).toFun (asCovector (multiply f β.val)) x
    (smoothOrthoFrame g (c (frameIndex c hc x)) i x))
    (smoothOrthoFrame g (c (frameIndex c hc x)) j x) = _
  rw [cotangentCov_multiply, add_apply, smul_apply, smul_apply, inner_gradFun_right]
  rfl

/-- The genuine completed product has the full physical covariant derivative almost everywhere. -/
theorem scalarCovectorHodge_derivative_coordinates (g : SmoothRiemannianMetric I M)
    (κ : ℝ) (hκ : 0 ≤ κ) (hRic : RicciLower g κ)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := I) (c n))
    (β : compactForms (I := I) (M := M) 1) (b : ScalarDomain g) :
    ∀ᵐ x ∂(riemannianVolumeMeasure I M g), ∀ i j : Fin (Module.finrank ℝ E),
      covariantCoordinates g c hc (scalarCovectorHodge g β b) x (i, j) =
        scalarH1ToL2 g b x * coreDerivativeCoordinates g c hc β.val x (i, j) +
          g.inner x (smoothOrthoFrame g (c (frameIndex c hc x)) i x)
            (scalarGlobalGradient g b x) * fiberCoordinates g c hc x (asCovector β.val x) j := by
  obtain ⟨f, hf⟩ := scalarDomain_core_sequence g b
  let α := fun n => compactScalarCovector (f n).val β
  have hα : Tendsto (fun n => coreInclusion (baseCore g) (α n)) atTop
      (𝓝 (scalarCovectorHodge g β b)) := by
    have h := (scalarCovectorHodge g β).continuous.continuousAt.tendsto.comp hf
    exact h.congr' (Eventually.of_forall fun n => scalarCovectorHodge_core g β (f n))
  let S := fun n : ℕ => (⟨SmoothCcTensor.ofScalar g (f n).val (f n).val.contMDiff
    (f n).property⟩ : SmoothCcTensorH1 g 0 0)
  have hS : Tendsto (fun n => smoothToTensorH1Compl g 0 0 (S n)) atTop (𝓝 b) := hf
  have hsc n : TensorRSField.scalar0 (S n).toCcTensor.toSection = (f n).val :=
    SmoothCcTensor.scalar0_ofScalar g (f n).val (f n).val.contMDiff (f n).property
  have h := scalarGlobalGradient_core_tendsto g b S hS
  dsimp only at h
  simp_rw [hsc] at h
  let err := fun n x => Real.sqrt (g.inner x
    (gradFun g (f n).val x - scalarGlobalGradient g b x)
    (gradFun g (f n).val x - scalarGlobalGradient g b x))
  have he : TendstoInMeasure (riemannianVolumeMeasure I M g) err atTop (0 : M → ℝ) := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    simpa only [sub_zero] using h.2.2.1
  have hv := (scalarH1ToL2 g).continuous.continuousAt.tendsto.comp hf
  have hd := covariantCoordinates_core_tendsto g κ hκ hRic c hc
    (scalarCovectorHodge g β b) α hα
  obtain ⟨σ, hσ, hpv⟩ := (tendstoInMeasure_of_tendsto_Lp hv).exists_seq_tendsto_ae
  obtain ⟨τ, hτ, hpd⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hd.comp hσ.tendsto_atTop)).exists_seq_tendsto_ae
  obtain ⟨γ, hγ, hpe⟩ := (he.comp (hσ.tendsto_atTop.comp hτ.tendsto_atTop)).exists_seq_tendsto_ae
  have hed : ∀ n, ∀ᵐ x ∂(riemannianVolumeMeasure I M g),
      coreDerivativeLp g c hc (α n) x = coreDerivativeCoordinates g c hc (α n).val x :=
    fun n => (coreDerivativeCoordinates_memLp g c hc (α n)).coeFn_toLp
  filter_upwards [hpv, hpd, hpe, ae_all_iff.mpr (fun n => scalarLift_ae g (f n)),
    ae_all_iff.mpr hed] with x hxv hxd hxe hxev hxed
  intro i j
  let k := fun n => σ (τ (γ n))
  have hv' := (hxv.comp (hτ.tendsto_atTop.comp hγ.tendsto_atTop)).congr'
    (Eventually.of_forall fun n => hxev (k n))
  have hd' := (hxd.comp hγ.tendsto_atTop).congr'
    (Eventually.of_forall fun n => hxed (k n))
  have hz : Tendsto (fun n => g.inner x (smoothOrthoFrame g (c (frameIndex c hc x)) i x)
      (gradFun g (f (k n)).val x - scalarGlobalGradient g b x)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => ?_) hxe
    rw [Real.norm_eq_abs]
    have hh := SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic g x
      (smoothOrthoFrame g (c (frameIndex c hc x)) i x)
      (gradFun g (f (k n)).val x - scalarGlobalGradient g b x)
    rw [selected_frame_orthonormal, ite_eq_left rfl, Real.sqrt_one, one_mul] at hh
    exact hh
  have hz' := hz.add_const (g.inner x (smoothOrthoFrame g (c (frameIndex c hc x)) i x)
    (scalarGlobalGradient g b x))
  simp only [map_sub, sub_add_cancel, zero_add] at hz'
  have hr := (hv'.mul_const (coreDerivativeCoordinates g c hc β.val x (i, j))).add
    (hz'.mul_const (fiberCoordinates g c hc x (asCovector β.val x) j))
  have hl := (PiLp.continuous_apply (p := 2) (β := fun _ : Fin (Module.finrank ℝ E) ×
    Fin (Module.finrank ℝ E) => ℝ) (i, j)).continuousAt.tendsto.comp hd'
  apply tendsto_nhds_unique hl
  exact hr.congr' (Eventually.of_forall fun n =>
    (compactScalarCovector_derivative_coordinates g c hc (f (k n)).val β x i j).symm)


/-- The actual Hodge graph norm is bounded by mass and completed connection energy. -/
theorem hodge_norm_sq_le_coordinates (g : SmoothRiemannianMetric I M)
    (κ : ℝ) (hκ : 0 ≤ κ) (hRic : RicciLower g κ)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := I) (c n))
    (u : HodgeDomain g) :
    ‖u‖ ^ 2 ≤ ((Module.finrank ℝ E : ℝ) + 2) *
      (‖realize (baseCore g) u‖ ^ 2 + ‖covariantCoordinates g c hc u‖ ^ 2) := by
  refine ((baseCore_spec g).2.2.1.2.1).induction_on u
    (isClosed_le (continuous_norm.pow 2)
      (continuous_const.mul (((realize (baseCore g)).continuous.norm.pow 2).add
        ((covariantCoordinates g c hc).continuous.norm.pow 2)))) ?_
  intro α
  rw [((baseCore_spec g).2.2.1.2.2.2.2.2.1 α).1,
    covariantCoordinates_core g κ hκ hRic, coreDerivativeLp_norm_sq]
  have h := pow_le_pow_left₀ (norm_nonneg _) (coreInclusion_norm_le_connectionLift g α) 2
  rw [mul_pow, Real.sq_sqrt (by positivity), connectionLift_norm_sq] at h
  exact h

/-- The sequence-only Hilbert weak compactness argument is reused on the actual graph,
without requiring separability of the ambient Hilbert space. -/
private theorem comparison_hilbert_weak_subsequence
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (s : ℕ → V) (R : NNReal) (hs : ∀ n, ‖s n‖ ≤ (R : ℝ)) :
    ∃ (a : V) (φ : ℕ → ℕ), StrictMono φ ∧ ‖a‖ ≤ (R : ℝ) ∧
      ∀ l : V →L[ℝ] ℝ, Tendsto (fun n => l (s (φ n))) atTop (𝓝 (l a)) := by
  let K := (Submodule.span ℝ (Set.range s)).topologicalClosure
  have hsep : TopologicalSpace.IsSeparable (K : Set V) := by
    simpa only [K, Submodule.topologicalClosure_coe] using
      (Set.countable_range s).isSeparable.span (R := ℝ) |>.closure
  let : TopologicalSpace.SeparableSpace K := hsep.separableSpace
  let t : ℕ → K := fun n => ⟨s n,
    (Submodule.span ℝ (Set.range s)).le_topologicalClosure
      (Submodule.subset_span (Set.mem_range_self n))⟩
  let z : ℕ → WeakDual ℝ K := fun n =>
    (InnerProductSpace.toDual ℝ K (t n)).toWeakDual
  have hz : ∀ n, z n ∈ WeakDual.toStrongDual ⁻¹'
      Metric.closedBall (0 : StrongDual ℝ K) (R : ℝ) := by
    intro n
    rw [Set.mem_preimage, mem_closedBall_zero_iff]
    change ‖InnerProductSpace.toDual ℝ K (t n)‖ ≤ (R : ℝ)
    rw [(InnerProductSpace.toDual ℝ K).norm_map]
    exact hs n
  obtain ⟨w, hw, φ, hφ, hwlim⟩ :=
    (WeakDual.isSeqCompact_closedBall ℝ K (0 : StrongDual ℝ K) (R : ℝ)) hz
  let b : K := (InnerProductSpace.toDual ℝ K).symm w.toStrongDual
  let a : V := b
  refine ⟨a, φ, hφ, ?_, ?_⟩
  · have hw' : ‖w.toStrongDual‖ ≤ (R : ℝ) := by
      simpa only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right] using hw
    simpa only [a, b, Submodule.norm_coe, (InnerProductSpace.toDual ℝ K).symm.norm_map]
      using hw'
  · intro l
    let q : StrongDual ℝ K := l.comp K.subtypeL
    let v : K := (InnerProductSpace.toDual ℝ K).symm q
    have heq (n : ℕ) : z n v = l (s n) := by
      calc
        z n v = ⟪t n, v⟫_ℝ := rfl
        _ = ⟪v, t n⟫_ℝ := real_inner_comm _ _
        _ = q (t n) := InnerProductSpace.toDual_symm_apply
        _ = l (s n) := rfl
    have hval : w v = l a := by
      calc
        w v = ⟪b, v⟫_ℝ := InnerProductSpace.toDual_symm_apply.symm
        _ = ⟪v, b⟫_ℝ := real_inner_comm _ _
        _ = q b := InnerProductSpace.toDual_symm_apply
        _ = l a := rfl
    simpa only [Function.comp_def, heq, hval] using
      ((WeakDual.eval_continuous v).tendsto w).comp hwlim

/-- Bounded original Hodge elements with a strong physical L² limit produce native membership. -/
theorem hodge_weak_subsequence_of_realize_tendsto (g : SmoothRiemannianMetric I M)
    (s : ℕ → HodgeDomain g) (R : NNReal) (hs : ∀ n, ‖s n‖ ≤ (R : ℝ))
    (v : CovectorL2 g) (hv : Tendsto (fun n => realize (baseCore g) (s n)) atTop (𝓝 v)) :
    ∃ (u : HodgeDomain g) (σ : ℕ → ℕ), StrictMono σ ∧ realize (baseCore g) u = v ∧
      ‖u‖ ≤ (R : ℝ) ∧ ∀ l : HodgeDomain g →L[ℝ] ℝ,
        Tendsto (fun n => l (s (σ n))) atTop (𝓝 (l u)) := by
  obtain ⟨u, σ, hσ, hu, hweak⟩ := comparison_hilbert_weak_subsequence s R hs
  refine ⟨u, σ, hσ, ?_, hu, hweak⟩
  apply ext_inner_left ℝ
  intro z
  have h₁ := hweak ((innerSL ℝ z).comp (realize (baseCore g)))
  have h₂ := (innerSL ℝ z).continuous.continuousAt.tendsto.comp (hv.comp hσ.tendsto_atTop)
  exact tendsto_nhds_unique h₁ h₂


/-- The positive regularized denominator is smooth on the original manifold. -/
def normReciprocal (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M 1)
    (ε : ℝ) (hε : 0 < ε) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x => (Real.sqrt (normSq g α x + ε ^ 2))⁻¹, by
    intro x
    have hp : 0 < normSq g α x + ε ^ 2 :=
      add_pos_of_nonneg_of_pos (normSq_nonneg g α x) (sq_pos_of_pos hε)
    have hq : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y => normSq g α y + ε ^ 2) x :=
      (CovectorWeakNorm.normSq_contMDiff g α x).add contMDiffAt_const
    exact ((Real.contDiffAt_sqrt hp.ne').comp_contMDiffAt
      (f := fun y => normSq g α y + ε ^ 2) hq).inv₀
      (Real.sqrt_pos.mpr hp).ne'⟩

omit [SigmaCompactSpace M] [I.Boundaryless] in
/-- The reciprocal denominator differentiates with the exact cubic square-root factor. -/
theorem normReciprocal_gradient (g : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M 1) (ε : ℝ) (hε : 0 < ε) (x : M) :
    gradFun g (normReciprocal g α ε hε) x =
      (-(1 / (2 * Real.sqrt (normSq g α x + ε ^ 2) ^ 3))) •
        gradFun g (normSq g α) x := by
  have hp : 0 < normSq g α x + ε ^ 2 :=
    add_pos_of_nonneg_of_pos (normSq_nonneg g α x) (sq_pos_of_pos hε)
  have hr : Real.sqrt (normSq g α x + ε ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have hd : HasDerivAt (fun z : ℝ => (Real.sqrt (z + ε ^ 2))⁻¹)
      (-(1 / (2 * Real.sqrt (normSq g α x + ε ^ 2) ^ 3))) (normSq g α x) := by
    have hs : HasDerivAt (fun z : ℝ => Real.sqrt (z + ε ^ 2))
        (1 / (2 * Real.sqrt (normSq g α x + ε ^ 2))) (normSq g α x) := by
      simpa only [id_eq] using
        (((hasDerivAt_id (normSq g α x)).add_const (ε ^ 2)).sqrt hp.ne')
    convert hs.inv hr using 1
    field_simp
  exact (gradFun_comp g hd.differentiableAt
    ((CovectorWeakNorm.normSq_contMDiff g α).mdifferentiable (by simp) x)).trans
      (by rw [hd.deriv])

omit [SigmaCompactSpace M] [I.Boundaryless] in
/-- The actual radial reciprocal differentiates by the covariant metric pairing. -/
theorem normReciprocal_mvfderiv (g : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M 1) (ε : ℝ) (hε : 0 < ε)
    (x : M) (v : TangentSpace I x) :
    mvfderiv I (normReciprocal g α ε hε) x v =
      -(covectorPair g x ((cotangentCov (LeviCivita g)).toFun (asCovector α) x v)
        (asCovector α x) / Real.sqrt (normSq g α x + ε ^ 2) ^ 3) := by
  have hd := covectorPair_mvfderiv g α α x v
  rw [covectorPair_symm g x (asCovector α x)] at hd
  have hg := congrArg (fun X => g.inner x v X) (normReciprocal_gradient g α ε hε x)
  rw [inner_gradFun_right, map_smul, inner_gradFun_right] at hg
  change mvfderiv I (normReciprocal g α ε hε) x v =
    (-(1 / (2 * Real.sqrt (normSq g α x + ε ^ 2) ^ 3))) *
      mvfderiv I (normSq g α) x v at hg
  change mvfderiv I (normSq g α) x v = _ at hd
  rw [hd] at hg
  rw [hg]
  ring

/-- The regularized unit direction is actual compact smooth data. -/
def radialCore (g : SmoothRiemannianMetric I M)
    (α : compactForms (I := I) (M := M) 1) (ε : ℝ) (hε : 0 < ε) :
    compactForms (I := I) (M := M) 1 :=
  compactScalarCovector (normReciprocal g α.val ε hε) α

/-- Every positive-epsilon radial test belongs to the original minimal Hodge domain. -/
def radialTest (g : SmoothRiemannianMetric I M)
    (α : compactForms (I := I) (M := M) 1) (b : ScalarDomain g) (ε : ℝ) (hε : 0 < ε) :
    HodgeDomain g := scalarCovectorHodge g (radialCore g α ε hε) b

/-- The radial test's physical value is its literal normalized covector. -/
theorem radialTest_coordinates (g : SmoothRiemannianMetric I M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := I) (c n))
    (α : compactForms (I := I) (M := M) 1) (b : ScalarDomain g) (ε : ℝ) (hε : 0 < ε) :
    ∀ᵐ x ∂(riemannianVolumeMeasure I M g),
      covectorCoordinates g c hc (realize (baseCore g) (radialTest g α b ε hε)) x =
        (scalarH1ToL2 g b x / Real.sqrt (normSq g α.val x + ε ^ 2)) •
          fiberCoordinates g c hc x (asCovector α.val x) := by
  filter_upwards [scalarCovectorHodge_coordinates g c hc (radialCore g α ε hε) b] with x hx
  change covectorCoordinates g c hc
    (realize (baseCore g) (radialTest g α b ε hε)) x = _ at hx
  rw [hx]
  change scalarH1ToL2 g b x • fiberCoordinates g c hc x
    (asCovector (multiply (normReciprocal g α.val ε hε) α.val) x) = _
  rw [asCovector_multiply, map_smul, smul_smul]
  rfl


/-- The radial test has the actual derivative of the normalized physical covector. -/
theorem radialTest_derivative_coordinates (g : SmoothRiemannianMetric I M)
    (κ : ℝ) (hκ : 0 ≤ κ) (hRic : RicciLower g κ)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := I) (c n))
    (α : compactForms (I := I) (M := M) 1) (b : ScalarDomain g) (ε : ℝ) (hε : 0 < ε) :
    ∀ᵐ x ∂(riemannianVolumeMeasure I M g), ∀ i : Fin (Module.finrank ℝ E),
      connectionRow i (covariantCoordinates g c hc (radialTest g α b ε hε) x) =
        (scalarH1ToL2 g b x / Real.sqrt (normSq g α.val x + ε ^ 2)) •
          connectionRow i (coreDerivativeCoordinates g c hc α.val x) +
        (g.inner x (smoothOrthoFrame g (c (frameIndex c hc x)) i x)
            (scalarGlobalGradient g b x) / Real.sqrt (normSq g α.val x + ε ^ 2)) •
          fiberCoordinates g c hc x (asCovector α.val x) -
        ((scalarH1ToL2 g b x / Real.sqrt (normSq g α.val x + ε ^ 2) ^ 3) *
          ⟪connectionRow i (coreDerivativeCoordinates g c hc α.val x),
            fiberCoordinates g c hc x (asCovector α.val x)⟫_ℝ) •
          fiberCoordinates g c hc x (asCovector α.val x) := by
  filter_upwards [scalarCovectorHodge_derivative_coordinates g κ hκ hRic c hc
    (radialCore g α ε hε) b] with x hx
  intro i
  have hip : ⟪connectionRow i (coreDerivativeCoordinates g c hc α.val x),
      fiberCoordinates g c hc x (asCovector α.val x)⟫_ℝ =
      covectorPair g x ((cotangentCov (LeviCivita g)).toFun (asCovector α.val) x
        (smoothOrthoFrame g (c (frameIndex c hc x)) i x)) (asCovector α.val x) := by
    have hrow : connectionRow i (coreDerivativeCoordinates g c hc α.val x) =
        fiberCoordinates g c hc x ((cotangentCov (LeviCivita g)).toFun (asCovector α.val) x
          (smoothOrthoFrame g (c (frameIndex c hc x)) i x)) := by
      ext j
      rfl
    rw [hrow, fiberCoordinates_inner]
  ext j
  have hj := hx i j
  change covariantCoordinates g c hc (radialTest g α b ε hε) x (i, j) = _ at hj
  change covariantCoordinates g c hc (radialTest g α b ε hε) x (i, j) = _
  rw [hj]
  change scalarH1ToL2 g b x * coreDerivativeCoordinates g c hc
      (compactScalarCovector (normReciprocal g α.val ε hε) α).val x (i, j) +
    g.inner x (smoothOrthoFrame g (c (frameIndex c hc x)) i x)
      (scalarGlobalGradient g b x) * fiberCoordinates g c hc x
        (asCovector (multiply (normReciprocal g α.val ε hε) α.val) x) j = _
  rw [compactScalarCovector_derivative_coordinates, inner_gradFun_right,
    asCovector_multiply, map_smul]
  change scalarH1ToL2 g b x * ((Real.sqrt (normSq g α.val x + ε ^ 2))⁻¹ *
      coreDerivativeCoordinates g c hc α.val x (i, j) +
      mvfderiv I (normReciprocal g α.val ε hε) x
        (smoothOrthoFrame g (c (frameIndex c hc x)) i x) *
          fiberCoordinates g c hc x (asCovector α.val x) j) + _ = _
  rw [normReciprocal_mvfderiv, ← hip]
  rw [show normReciprocal g α.val ε hε x =
    (Real.sqrt (normSq g α.val x + ε ^ 2))⁻¹ from rfl]
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, connectionRow]
  ring

private theorem radial_row_estimate {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (v d : V) (r a s : ℝ)
    (hr : 0 < r) (hv : ‖v‖ ≤ r) (ha : 0 ≤ a) (har : a ≤ r) :
    ‖(a / r) • d + (s / r) • v - ((a / r ^ 3) * ⟪d, v⟫_ℝ) • v‖ ≤
      2 * ‖d‖ + |s| := by
  have hvr : ‖v‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv 2
  have hcoeff : a * ‖v‖ ^ 2 ≤ r ^ 3 := by
    have h₁ := mul_le_mul_of_nonneg_left hvr ha
    have h₂ := mul_le_mul_of_nonneg_right har (sq_nonneg r)
    nlinarith
  have h₁ : ‖(a / r) • d‖ ≤ ‖d‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg ha hr.le)]
    exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hr).mpr har)
  have h₂ : ‖(s / r) • v‖ ≤ |s| := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hr]
    have h := mul_le_mul_of_nonneg_left hv (div_nonneg (abs_nonneg s) hr.le)
    simpa only [div_mul_cancel₀ _ hr.ne'] using h
  have h₃ : ‖((a / r ^ 3) * ⟪d, v⟫_ℝ) • v‖ ≤ ‖d‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (div_nonneg ha (pow_nonneg hr.le 3))]
    calc
      _ ≤ (a / r ^ 3) * (‖d‖ * ‖v‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm d v)
            (div_nonneg ha (pow_nonneg hr.le 3))) (norm_nonneg _)
      _ = ‖d‖ * (a * ‖v‖ ^ 2 / r ^ 3) := by ring
      _ ≤ ‖d‖ := mul_le_of_le_one_right (norm_nonneg _)
        ((div_le_one (pow_pos hr 3)).mpr hcoeff)
  exact (norm_sub_le _ _).trans
    ((add_le_add (norm_add_le _ _) le_rfl).trans (by linarith))


omit [FiniteDimensional ℝ E] in
/-- The sum of physical row energies is the same finite coefficient-space energy. -/
theorem sum_connectionRow_norm_sq (D : ConnectionCoordinates (E := E)) :
    (∑ i : Fin (Module.finrank ℝ E), ‖connectionRow i D‖ ^ 2) = ‖D‖ ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, Fintype.sum_prod_type,
    connectionRow]

/-- Every radial test has the coefficient-independent physical derivative bound. -/
theorem radialTest_derivative_bound (g : SmoothRiemannianMetric I M)
    (κ : ℝ) (hκ : 0 ≤ κ) (hRic : RicciLower g κ)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := I) (c n))
    (α : compactForms (I := I) (M := M) 1) (b : ScalarDomain g) (ε : ℝ) (hε : 0 < ε)
    (hb : ∀ᵐ x ∂(riemannianVolumeMeasure I M g),
      0 ≤ scalarH1ToL2 g b x ∧ scalarH1ToL2 g b x ≤ coreNorm g α.val x) :
    ∀ᵐ x ∂(riemannianVolumeMeasure I M g),
      ‖covariantCoordinates g c hc (radialTest g α b ε hε) x‖ ^ 2 ≤
        8 * connectionEnergy g α.val x +
          2 * g.inner x (scalarGlobalGradient g b x) (scalarGlobalGradient g b x) := by
  classical
  filter_upwards [radialTest_derivative_coordinates g κ hκ hRic c hc α b ε hε, hb]
    with x hx hbx
  let r := Real.sqrt (normSq g α.val x + ε ^ 2)
  have hr : 0 < r := Real.sqrt_pos.mpr
    (add_pos_of_nonneg_of_pos (normSq_nonneg g α.val x) (sq_pos_of_pos hε))
  have hn : coreNorm g α.val x ≤ r :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))
  have hv : ‖fiberCoordinates g c hc x (asCovector α.val x)‖ ≤ r := by
    rw [coreCoordinates_norm]
    exact hn
  rw [← sum_connectionRow_norm_sq]
  have hsum : (∑ i : Fin (Module.finrank ℝ E),
      (g.inner x (smoothOrthoFrame g (c (frameIndex c hc x)) i x)
        (scalarGlobalGradient g b x)) ^ 2) =
      g.inner x (scalarGlobalGradient g b x) (scalarGlobalGradient g b x) := by
    rw [g_inner_eq_orthonormal_parseval_sum g x _ _
      (fun i => smoothOrthoFrame g (c (frameIndex c hc x)) i x)
      (selected_frame_orthonormal g c hc x)]
    apply Finset.sum_congr rfl
    intro i _
    rw [g.symm x (scalarGlobalGradient g b x)]
    ring
  rw [← coreDerivativeCoordinates_norm_sq g c hc α x, ← sum_connectionRow_norm_sq,
    ← hsum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h := radial_row_estimate (fiberCoordinates g c hc x (asCovector α.val x))
    (connectionRow i (coreDerivativeCoordinates g c hc α.val x)) r (scalarH1ToL2 g b x)
    (g.inner x (smoothOrthoFrame g (c (frameIndex c hc x)) i x)
      (scalarGlobalGradient g b x)) hr hv hbx.1 (hbx.2.trans hn)
  rw [hx i]
  have hp := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (2 * ‖connectionRow i (coreDerivativeCoordinates g c hc α.val x)‖ -
    |g.inner x (smoothOrthoFrame g (c (frameIndex c hc x)) i x)
      (scalarGlobalGradient g b x)|),
    sq_abs (g.inner x (smoothOrthoFrame g (c (frameIndex c hc x)) i x)
      (scalarGlobalGradient g b x))]

/-- The same radial test is dominated by the actual nonnegative scalar in physical L². -/
theorem radialTest_mass_le (g : SmoothRiemannianMetric I M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := I) (c n))
    (α : compactForms (I := I) (M := M) 1) (b : ScalarDomain g) (ε : ℝ) (hε : 0 < ε)
    (hb : ∀ᵐ x ∂(riemannianVolumeMeasure I M g), 0 ≤ scalarH1ToL2 g b x) :
    ‖realize (baseCore g) (radialTest g α b ε hε)‖ ≤ ‖scalarH1ToL2 g b‖ := by
  rw [← covectorCoordinates_norm g c hc]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [radialTest_coordinates g c hc α b ε hε, hb] with x hx hbx
  rw [hx, norm_smul]
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg hbx, abs_of_nonneg (div_nonneg hbx (Real.sqrt_nonneg _)),
    coreCoordinates_norm]
  have hr : 0 < Real.sqrt (normSq g α.val x + ε ^ 2) := Real.sqrt_pos.mpr
    (add_pos_of_nonneg_of_pos (normSq_nonneg g α.val x) (sq_pos_of_pos hε))
  have hn : coreNorm g α.val x ≤ Real.sqrt (normSq g α.val x + ε ^ 2) :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))
  have h := mul_le_mul_of_nonneg_left hn (div_nonneg hbx hr.le)
  simpa only [div_mul_cancel₀ _ hr.ne'] using h


/-- All radial tests have a Hodge graph bound independent of epsilon. -/
theorem radialTest_graph_bound (g : SmoothRiemannianMetric I M)
    (κ : ℝ) (hκ : 0 ≤ κ) (hRic : RicciLower g κ)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := I) (c n))
    (α : compactForms (I := I) (M := M) 1) (b : ScalarDomain g)
    (hb : ∀ᵐ x ∂(riemannianVolumeMeasure I M g),
      0 ≤ scalarH1ToL2 g b x ∧ scalarH1ToL2 g b x ≤ coreNorm g α.val x) :
    ∃ R : NNReal, ∀ (ε : ℝ) (hε : 0 < ε), ‖radialTest g α b ε hε‖ ≤ (R : ℝ) := by
  let μ := riemannianVolumeMeasure I M g
  let K := ((Module.finrank ℝ E : ℝ) + 2) *
    (‖scalarH1ToL2 g b‖ ^ 2 + 8 * ∫ x, connectionEnergy g α.val x ∂μ +
      2 * ∫ x, g.inner x (scalarGlobalGradient g b x) (scalarGlobalGradient g b x) ∂μ)
  have hK : 0 ≤ K := by
    apply mul_nonneg (by positivity)
    apply add_nonneg
    · exact add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num)
        (integral_nonneg fun x => connectionEnergy_nonneg g α.val x))
    · exact mul_nonneg (by norm_num)
        (integral_nonneg fun x => metric_inner_self_nonneg g x _)
  refine ⟨⟨Real.sqrt K, Real.sqrt_nonneg _⟩, fun ε hε => ?_⟩
  have hd : ‖covariantCoordinates g c hc (radialTest g α b ε hε)‖ ^ 2 ≤
      8 * ∫ x, connectionEnergy g α.val x ∂μ +
        2 * ∫ x, g.inner x (scalarGlobalGradient g b x) (scalarGlobalGradient g b x) ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((integrable_connectionEnergy g α).const_mul 8)
        ((scalarGlobalGradient_energy g b).1.const_mul 2)]
    apply integral_mono_ae ((Lp.memLp _).integrable_norm_pow (by norm_num))
      (((integrable_connectionEnergy g α).const_mul 8).add
        ((scalarGlobalGradient_energy g b).1.const_mul 2))
    exact radialTest_derivative_bound g κ hκ hRic c hc α b ε hε hb
  have hm := pow_le_pow_left₀ (norm_nonneg _)
    (radialTest_mass_le g c hc α b ε hε (hb.mono fun _ hx => hx.1)) 2
  have hg := hodge_norm_sq_le_coordinates g κ hκ hRic c hc (radialTest g α b ε hε)
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg K)).mp
  rw [Real.sq_sqrt hK]
  exact hg.trans (mul_le_mul_of_nonneg_left (by linarith)
    (by positivity : 0 ≤ (Module.finrank ℝ E : ℝ) + 2))


private theorem regularized_radial_norm_le {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (v : V) (a ε : ℝ) :
    ‖(a / Real.sqrt (‖v‖ ^ 2 + ε ^ 2)) • v‖ ≤ |a| := by
  have hvr : ‖v‖ ≤ Real.sqrt (‖v‖ ^ 2 + ε ^ 2) :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg ε))
  by_cases hr : Real.sqrt (‖v‖ ^ 2 + ε ^ 2) = 0
  · simp only [hr, div_zero, zero_smul, norm_zero, abs_nonneg]
  have hrp := lt_of_le_of_ne (Real.sqrt_nonneg (‖v‖ ^ 2 + ε ^ 2)) (Ne.symm hr)
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hrp]
  have h := mul_le_mul_of_nonneg_left hvr (div_nonneg (abs_nonneg a) hrp.le)
  simpa only [div_mul_cancel₀ _ hr] using h

private theorem regularized_radial_memLp
    {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (v : Lp V 2 μ) (a : Lp ℝ 2 μ) (ε : ℝ) :
    MemLp (fun x => (a x / Real.sqrt (‖v x‖ ^ 2 + ε ^ 2)) • v x) 2 μ := by
  have hd : AEMeasurable (fun x => a x / Real.sqrt (‖v x‖ ^ 2 + ε ^ 2)) μ :=
    (Lp.aestronglyMeasurable a).aemeasurable.div
      ((Lp.aestronglyMeasurable v).norm.aemeasurable.pow_const 2 |>.add_const (ε ^ 2)).sqrt
  have hm : AEStronglyMeasurable
      (fun x => (a x / Real.sqrt (‖v x‖ ^ 2 + ε ^ 2)) • v x) μ :=
    hd.aestronglyMeasurable.smul (Lp.aestronglyMeasurable v)
  apply (Lp.memLp a).mono hm
  filter_upwards with x
  change ‖(a x / Real.sqrt (‖v x‖ ^ 2 + ε ^ 2)) • v x‖ ≤ ‖a x‖
  simpa only [Real.norm_eq_abs] using regularized_radial_norm_le (v x) (a x) ε

/-- Radial multiplication is first constructed on genuine physical L² coefficient classes. -/
def radialLp {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (v : Lp V 2 μ) (a : Lp ℝ 2 μ) (ε : ℝ) : Lp V 2 μ :=
  (regularized_radial_memLp v a ε).toLp _

private theorem regularized_radial_tendsto {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (v : V) (a : ℝ) :
    Tendsto (fun n => (a / Real.sqrt (‖v‖ ^ 2 + normEpsilon n ^ 2)) • v) atTop
      (𝓝 ((a / Real.sqrt (‖v‖ ^ 2 + (0 : ℝ) ^ 2)) • v)) := by
  by_cases hv : v = 0
  · simp only [hv, smul_zero]
    exact tendsto_const_nhds
  have hd : Tendsto (fun n => Real.sqrt (‖v‖ ^ 2 + normEpsilon n ^ 2))
      atTop (𝓝 (Real.sqrt (‖v‖ ^ 2 + (0 : ℝ) ^ 2))) :=
    ((tendsto_const_nhds (x := ‖v‖ ^ 2)).add
      ((normEpsilon_tendsto.mono_right nhdsWithin_le_nhds).pow 2)).sqrt
  have hn : Real.sqrt (‖v‖ ^ 2 + (0 : ℝ) ^ 2) ≠ 0 := by
    simpa only [zero_pow (by decide : 2 ≠ 0), add_zero, Real.sqrt_sq_eq_abs, abs_norm]
      using norm_ne_zero_iff.mpr hv
  have hcoef : Tendsto (fun n => a / Real.sqrt (‖v‖ ^ 2 + normEpsilon n ^ 2)) atTop
      (𝓝 (a / Real.sqrt (‖v‖ ^ 2 + (0 : ℝ) ^ 2))) := tendsto_const_nhds.div hd hn
  exact hcoef.smul (tendsto_const_nhds (x := v))

/-- The whole positive-epsilon radial family converges in physical L², also on the zero set. -/
theorem radialLp_tendsto {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (v : Lp V 2 μ) (a : Lp ℝ 2 μ) :
    Tendsto (fun n => radialLp v a (normEpsilon n)) atTop (𝓝 (radialLp v a 0)) := by
  let f := fun n x => (a x / Real.sqrt (‖v x‖ ^ 2 + normEpsilon n ^ 2)) • v x -
    (a x / Real.sqrt (‖v x‖ ^ 2 + (0 : ℝ) ^ 2)) • v x
  have hm : ∀ n, MemLp (f n) 2 μ := fun n =>
    (regularized_radial_memLp v a (normEpsilon n)).sub (regularized_radial_memLp v a 0)
  have hb : ∀ n, ∀ᵐ x ∂μ, ‖‖f n x‖ ^ 2‖ ≤ 4 * ‖a x‖ ^ 2 := by
    intro n
    filter_upwards with x
    have h := (norm_sub_le _ _).trans
      (add_le_add (regularized_radial_norm_le (v x) (a x) (normEpsilon n))
        (regularized_radial_norm_le (v x) (a x) 0))
    have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    dsimp only [f]
    rw [Real.norm_eq_abs]
    nlinarith
  have hp : ∀ᵐ x ∂μ, Tendsto (fun n => ‖f n x‖ ^ 2) atTop (𝓝 0) := by
    filter_upwards with x
    have h := regularized_radial_tendsto (v x) (a x)
    have hs := h.sub_const ((a x / Real.sqrt (‖v x‖ ^ 2 + (0 : ℝ) ^ 2)) • v x)
    change Tendsto (fun n => f n x) atTop
      (𝓝 (((a x / Real.sqrt (‖v x‖ ^ 2 + (0 : ℝ) ^ 2)) • v x) -
        ((a x / Real.sqrt (‖v x‖ ^ 2 + (0 : ℝ) ^ 2)) • v x))) at hs
    rw [sub_self] at hs
    simpa only [norm_zero, zero_pow (by decide : 2 ≠ 0)] using hs.norm.pow 2
  have hi : Tendsto (fun n => ∫ x, ‖f n x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (μ := μ) (F := fun n x => ‖f n x‖ ^ 2) (f := fun _ => (0 : ℝ))
      (fun x => 4 * ‖a x‖ ^ 2)
      (fun n => (hm n).aestronglyMeasurable.norm.pow 2)
      (((Lp.memLp a).integrable_norm_pow (by norm_num)).const_mul 4) hb hp
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
    (fun n x => (a x / Real.sqrt (‖v x‖ ^ 2 + normEpsilon n ^ 2)) • v x)
    (fun n => regularized_radial_memLp v a (normEpsilon n))
    (fun x => (a x / Real.sqrt (‖v x‖ ^ 2 + (0 : ℝ) ^ 2)) • v x)
    (regularized_radial_memLp v a 0)).mpr
  exact vector_eLpNorm_tendsto_of_integral_sq hm hi


/-- The physical coordinate map preserves both distances and original covector pairings. -/
theorem covectorCoordinates_isometry (g : SmoothRiemannianMetric I M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := I) (c n)) :
    Isometry (covectorCoordinates g c hc) := by
  apply Isometry.of_dist_eq
  intro u v
  rw [dist_eq_norm, ← map_sub, covectorCoordinates_norm, dist_eq_norm]

/-- The original physical covector inner product is preserved by the selected coordinates. -/
theorem covectorCoordinates_inner (g : SmoothRiemannianMetric I M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := I) (c n))
    (u v : CovectorL2 g) :
    ⟪covectorCoordinates g c hc u, covectorCoordinates g c hc v⟫_ℝ = ⟪u, v⟫_ℝ := by
  have h := norm_sub_sq_real (covectorCoordinates g c hc u) (covectorCoordinates g c hc v)
  rw [← map_sub, covectorCoordinates_norm, covectorCoordinates_norm,
    covectorCoordinates_norm] at h
  nlinarith [norm_sub_sq_real u v]

/-- The produced positive-epsilon test has the original radial coefficient class. -/
theorem radialTest_coordinates_eq (g : SmoothRiemannianMetric I M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := I) (c n))
    (α : compactForms (I := I) (M := M) 1) (b : ScalarDomain g) (ε : ℝ) (hε : 0 < ε) :
    covectorCoordinates g c hc (realize (baseCore g) (radialTest g α b ε hε)) =
      radialLp (coreCoordinateLp g c hc α) (scalarH1ToL2 g b) ε := by
  apply Lp.ext
  filter_upwards [radialTest_coordinates g c hc α b ε hε,
    (regularized_radial_memLp (coreCoordinateLp g c hc α) (scalarH1ToL2 g b) ε).coeFn_toLp,
    (coreCoordinates_memLp g c hc α).coeFn_toLp] with x hx hw hv
  change coreCoordinateLp g c hc α x = fiberCoordinates g c hc x (asCovector α.val x) at hv
  change radialLp (coreCoordinateLp g c hc α) (scalarH1ToL2 g b) ε x = _ at hw
  rw [hx, hw, hv, coreCoordinates_norm, coreNorm_sq]

/-- The whole radial sequence converges in the ORIGINAL completed covector L² space. -/
theorem radialTest_realize_tendsto (g : SmoothRiemannianMetric I M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := I) (c n))
    (α : compactForms (I := I) (M := M) 1) (b : ScalarDomain g) :
    ∃ v : CovectorL2 g,
      Tendsto (fun n => realize (baseCore g) (radialTest g α b
        (normEpsilon n) (normEpsilon_pos n))) atTop (𝓝 v) ∧
      covectorCoordinates g c hc v = radialLp (coreCoordinateLp g c hc α) (scalarH1ToL2 g b) 0 := by
  let s := fun n => realize (baseCore g) (radialTest g α b
    (normEpsilon n) (normEpsilon_pos n))
  have hs : Tendsto (fun n => covectorCoordinates g c hc (s n)) atTop
      (𝓝 (radialLp (coreCoordinateLp g c hc α) (scalarH1ToL2 g b) 0)) := by
    simpa only [s, radialTest_coordinates_eq] using
      radialLp_tendsto (coreCoordinateLp g c hc α) (scalarH1ToL2 g b)
  have hC : CauchySeq s := by
    have h := hs.cauchySeq
    rw [Metric.cauchySeq_iff] at h ⊢
    intro δ hδ
    obtain ⟨N, hN⟩ := h δ hδ
    refine ⟨N, fun m hm n hn => ?_⟩
    have he := (covectorCoordinates_isometry g c hc).dist_eq (s m) (s n)
    rw [← he]
    exact hN m hm n hn
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨v, hv, ?_⟩
  exact tendsto_nhds_unique
    ((covectorCoordinates g c hc).continuous.continuousAt.tendsto.comp hv) hs

/-- At zero epsilon the radial map has the prescribed norm and exact alignment. -/
theorem radialLp_norm_inner {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (v : Lp V 2 μ) (a : Lp ℝ 2 μ)
    (ha : ∀ᵐ x ∂μ, 0 ≤ a x ∧ a x ≤ ‖v x‖) :
    ∀ᵐ x ∂μ, ‖radialLp v a 0 x‖ = a x ∧
      ⟪v x, radialLp v a 0 x⟫_ℝ = ‖v x‖ * a x := by
  filter_upwards [ha, (regularized_radial_memLp v a 0).coeFn_toLp] with x hx hw
  change radialLp v a 0 x = _ at hw
  rw [hw]
  simp only [zero_pow (by decide : 2 ≠ 0), add_zero, Real.sqrt_sq_eq_abs, abs_norm]
  by_cases hv : v x = 0
  · have hz : a x = 0 := le_antisymm (by simpa only [hv, norm_zero] using hx.2) hx.1
    simp only [hv, hz, norm_zero, div_zero, smul_zero, inner_zero_right, mul_zero]
    trivial
  have hn : 0 < ‖v x‖ := norm_pos_iff.mpr hv
  constructor
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hx.1 hn.le),
      div_mul_cancel₀ _ hn.ne']
  · rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp

/-- Alignment is verified through physical coordinates and original Hilbert pairings. -/
theorem aligned_of_radial_coordinates (g : SmoothRiemannianMetric I M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := I) (c n))
    (u w : CovectorL2 g) (f : ScalarL2 g)
    (hf : ∀ᵐ x ∂(riemannianVolumeMeasure I M g),
      0 ≤ f x ∧ f x ≤ physicalNorm g u x)
    (hw : covectorCoordinates g c hc w = radialLp (covectorCoordinates g c hc u) f 0) :
    Aligned g (physicalNorm g) u w f := by
  have hbound : ∀ᵐ x ∂(riemannianVolumeMeasure I M g),
      0 ≤ f x ∧ f x ≤ ‖covectorCoordinates g c hc u x‖ := by
    filter_upwards [hf, covectorCoordinates_physicalNorm g c hc u] with x hx hn
    simpa only [hn] using hx
  have hr := radialLp_norm_inner (covectorCoordinates g c hc u) f hbound
  constructor
  · apply Lp.ext
    filter_upwards [hr, covectorCoordinates_physicalNorm g c hc w] with x hx hn
    rw [hw] at hn
    exact hn.symm.trans hx.1
  · rw [← covectorCoordinates_inner g c hc, L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hr, covectorCoordinates_physicalNorm g c hc u] with x hx hn
    rw [hw, hx.2, hn, Real.inner_apply]

/-- The bounded epsilon tests yield an aligned member of the original minimal Hodge domain. -/
theorem core_radial_member (g : SmoothRiemannianMetric I M)
    (κ : ℝ) (hκ : 0 ≤ κ) (hRic : RicciLower g κ)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := I) (c n))
    (α : compactForms (I := I) (M := M) 1) (b : ScalarDomain g)
    (hb : ∀ᵐ x ∂(riemannianVolumeMeasure I M g),
      0 ≤ scalarH1ToL2 g b x ∧ scalarH1ToL2 g b x ≤ coreNorm g α.val x) :
    ∃ (w : HodgeDomain g) (σ : ℕ → ℕ), StrictMono σ ∧
      Aligned g (physicalNorm g) (oneL2 (baseCore g) α)
        (realize (baseCore g) w) (scalarH1ToL2 g b) ∧
      ∀ l : HodgeDomain g →L[ℝ] ℝ,
        Tendsto (fun n => l (radialTest g α b (normEpsilon (σ n))
          (normEpsilon_pos (σ n)))) atTop (𝓝 (l w)) := by
  obtain ⟨R, hR⟩ := radialTest_graph_bound g κ hκ hRic c hc α b hb
  obtain ⟨v, hv, hcoord⟩ := radialTest_realize_tendsto g c hc α b
  obtain ⟨w, σ, hσ, hw, _, hweak⟩ := hodge_weak_subsequence_of_realize_tendsto g
    (fun n => radialTest g α b (normEpsilon n) (normEpsilon_pos n)) R
    (fun n => hR (normEpsilon n) (normEpsilon_pos n)) v hv
  refine ⟨w, σ, hσ, ?_, hweak⟩
  apply aligned_of_radial_coordinates g c hc
  · rw [physicalNorm_oneL2]
    filter_upwards [hb, coreNormL2_ae g α] with x hx hn
    simpa only [hn] using hx
  · rw [hw, hcoord, covectorCoordinates_core]

/-- The actual compact scalar Laplacian, with its original support. -/
def compactLaplacian (g : SmoothRiemannianMetric I M)
    (f : compactScalars (I := I) (M := M)) : compactScalars (I := I) (M := M) :=
  ⟨⟨ΔG g f.val, divergence_g_contMDiff g (gradG g f.val)⟩,
    hasCompactSupport_divergence_g g (hasCompactSupport_grad_g g f.val f.property)⟩

omit [BoundarylessManifold I M] in
/-- Compact scalar Green extends to every element of the original scalar H¹ completion. -/
theorem scalar_green_native (g : SmoothRiemannianMetric I M)
    (f : compactScalars (I := I) (M := M)) (b : ScalarDomain g) :
    scalarMinimalEnergy g (scalarLift g f) b =
      -⟪scalarH1ToL2 g (scalarLift g (compactLaplacian g f)), scalarH1ToL2 g b⟫_ℝ := by
  refine (scalarLift_dense g).induction_on b
    (isClosed_eq ((scalarMinimalEnergy g) (scalarLift g f)).continuous
      (((innerSL ℝ (scalarH1ToL2 g (scalarLift g (compactLaplacian g f)))).comp
        (scalarH1ToL2 g)).continuous.neg)) ?_
  intro h
  change scalarMinimalEnergy g (scalarLift g f) (scalarLift g h) = _
  rw [scalarMinimalEnergy_symm, scalarLift_energy, L2.inner_def]
  have he := green_first_integral_inner_grad_eq_neg_integral_smul_laplacian g
    h.val.contMDiff f.val.contMDiff f.property
  change (∫ x, g.inner x (gradFun g h.val x) (gradFun g f.val x)
    ∂(riemannianVolumeMeasure I M g)) = _ at he
  rw [he]
  congr 1
  apply integral_congr_ae
  filter_upwards [scalarLift_ae g (compactLaplacian g f), scalarLift_ae g h] with x hf hh
  change h.val x * ΔG g f.val x =
    ⟪scalarH1ToL2 g (scalarLift g (compactLaplacian g f)) x,
      scalarH1ToL2 g (scalarLift g h) x⟫_ℝ
  rw [hf, hh, Real.inner_apply]
  exact mul_comm _ _

/-- Compact Hodge Green extends to every element of the original graph domain. -/
theorem hodge_green_native (g : SmoothRiemannianMetric I M)
    (α : compactForms (I := I) (M := M) 1) :
    ∃ γ : compactForms (I := I) (M := M) 1,
      (∀ x, asCovector γ.val x = -(hodgeHeat g α.val x)) ∧
      ∀ w : HodgeDomain g, energy (baseCore g) (coreInclusion (baseCore g) α) w =
        ⟪oneL2 (baseCore g) γ, realize (baseCore g) w⟫_ℝ := by
  obtain ⟨γ, hγ, hgreen⟩ := (baseCore_spec g).2.2.2 α
  refine ⟨γ, hγ, fun w => ?_⟩
  refine (baseCore_spec g).2.2.1.2.1.induction_on w
    (isClosed_eq ((energy (baseCore g)) (coreInclusion (baseCore g) α)).continuous
      (((innerSL ℝ (oneL2 (baseCore g) γ)).comp (realize (baseCore g))).continuous)) ?_
  intro β
  rw [(baseCore_spec g).2.2.1.2.2.2.2.2.1 β |>.1]
  exact (hgreen β).1

private lemma regularized_laplacian_bound (q e r k R dq dg κ : ℝ)
    (hr : 0 < r) (he : 0 ≤ e) (hqr : q ≤ r ^ 2)
    (hgrad : dg ≤ 4 * q * e) (hid : e = k - R + dq / 2)
    (hRic : -κ * q ≤ R) :
    -(dq / (2 * r) - dg / (4 * r ^ 3)) ≤ (k + κ * q) / r := by
  have hqe := mul_le_mul_of_nonneg_right hqr he
  have hdg : dg ≤ 4 * r ^ 2 * e := by nlinarith
  have hdiv : dg / (4 * r ^ 3) ≤ e / r := by
    apply (div_le_div_iff₀ (by positivity : 0 < 4 * r ^ 3) hr).mpr
    nlinarith [mul_le_mul_of_nonneg_right hdg hr.le]
  have heq : -(dq / (2 * r)) + e / r = (k - R) / r := by
    rw [hid]
    field_simp
    ring
  calc
    -(dq / (2 * r) - dg / (4 * r ^ 3)) ≤ -(dq / (2 * r)) + e / r := by linarith
    _ = (k - R) / r := heq
    _ ≤ (k + κ * q) / r := div_le_div_of_nonneg_right (by linarith) hr.le

omit [SigmaCompactSpace M] in
/-- The actual compact norm regularization satisfies the coefficient-one shifted Kato inequality. -/
theorem coreRegularization_laplacian_bound (g : SmoothRiemannianMetric I M)
    (κ : ℝ) (hRic : RicciLower g κ)
    (α : compactForms (I := I) (M := M) 1) (ε : ℝ) (hε : 0 < ε) (x : M) :
    -(ΔG g (coreRegularization g α ε hε).val x) ≤
      (covectorPair g x (-(hodgeHeat g α.val x)) (asCovector α.val x) +
        κ * normSq g α.val x) / Real.sqrt (normSq g α.val x + ε ^ 2) := by
  obtain ⟨q, hq, hΔ⟩ := compact_spatialNormIdentity g α
  obtain ⟨q', u', hq', hu', huΔ⟩ := covector_regularization g α.val hε
  have heq : q' = q.val := by ext y; exact (hq' y).trans (hq y).symm
  have heu : u' = (coreRegularization g α ε hε).val := by ext y; exact hu' y
  rw [heq, heu] at huΔ
  obtain ⟨q'', hq'', _, hgrad⟩ := covector_gradient g α.val
  have heq' : q'' = q.val := by ext y; exact (hq'' y).trans (hq y).symm
  rw [heq'] at hgrad
  have hRic' : -κ * normSq g α.val x ≤ ricciPair g α.val α.val x := by
    simpa only [inner_metricSharp, ContinuousLinearMap.coe_coe, normSq, covectorPair,
      ricciPair] using hRic x (metricSharp g x (asCovector α.val x).toLinearMap)
  rw [(huΔ x).2.1, hq]
  apply regularized_laplacian_bound (normSq g α.val x) (connectionEnergy g α.val x)
    (Real.sqrt (normSq g α.val x + ε ^ 2))
    (covectorPair g x (-(hodgeHeat g α.val x)) (asCovector α.val x))
    (ricciPair g α.val α.val x) (ΔG g q.val x)
    (g.inner x (gradFun g q.val x) (gradFun g q.val x)) κ
  · simpa only [hq] using (huΔ x).1
  · exact connectionEnergy_nonneg g α.val x
  · rw [Real.sq_sqrt (add_nonneg (normSq_nonneg g α.val x) (sq_nonneg ε))]
    exact le_add_of_nonneg_right (sq_nonneg ε)
  · simpa only [hq] using (hgrad x).2.2
  · exact connectionEnergy_eq_heat_ricci_laplacian g α.val q.val hΔ x
  · exact hRic'

/-- Actual scalar multiplication and compact covector pairing are adjoint in physical L². -/
theorem scalarCovectorHodge_pairing (g : SmoothRiemannianMetric I M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := I) (c n))
    (γ β : compactForms (I := I) (M := M) 1) (b : ScalarDomain g) :
    ⟪oneL2 (baseCore g) γ, realize (baseCore g) (scalarCovectorHodge g β b)⟫_ℝ =
      ⟪scalarH1ToL2 g (scalarLift g (pairingScalar g β γ)), scalarH1ToL2 g b⟫_ℝ := by
  rw [← covectorCoordinates_inner g c hc, L2.inner_def, L2.inner_def,
    covectorCoordinates_core]
  apply integral_congr_ae
  filter_upwards [scalarCovectorHodge_coordinates g c hc β b,
    (coreCoordinates_memLp g c hc γ).coeFn_toLp,
    scalarLift_ae g (pairingScalar g β γ)] with x hw hγ hp
  change coreCoordinateLp g c hc γ x = fiberCoordinates g c hc x (asCovector γ.val x) at hγ
  rw [hw, hγ, hp, real_inner_smul_right, fiberCoordinates_inner, Real.inner_apply]
  exact mul_comm _ _

/-- The regularized squared norm divided by its length is a compact scalar. -/
def radialMassScalar (g : SmoothRiemannianMetric I M)
    (α : compactForms (I := I) (M := M) 1) (ε : ℝ) (hε : 0 < ε) :
    compactScalars (I := I) (M := M) := pairingScalar g α (radialCore g α ε hε)

omit [SigmaCompactSpace M] [I.Boundaryless] in
/-- Its value is the actual physical squared norm over the square-root denominator. -/
theorem radialMassScalar_apply (g : SmoothRiemannianMetric I M)
    (α : compactForms (I := I) (M := M) 1) (ε : ℝ) (hε : 0 < ε) (x : M) :
    (radialMassScalar g α ε hε).val x =
      normSq g α.val x / Real.sqrt (normSq g α.val x + ε ^ 2) := by
  change covectorPair g x
    (asCovector (multiply (normReciprocal g α.val ε hε) α.val) x)
    (asCovector α.val x) = _
  rw [asCovector_multiply]
  simp only [covectorPair, smul_apply, smul_eq_mul, normReciprocal]
  change (Real.sqrt (normSq g α.val x + ε ^ 2))⁻¹ * normSq g α.val x = _
  rw [div_eq_mul_inv, mul_comm]

/-- A nonnegative native scalar test gives the exact shifted mixed inequality before the limit. -/
theorem core_radial_regularized_energy (g : SmoothRiemannianMetric I M)
    (κ : ℝ) (hRic : RicciLower g κ)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := I) (c n))
    (α : compactForms (I := I) (M := M) 1) (b : ScalarDomain g) (ε : ℝ) (hε : 0 < ε)
    (hb : ∀ᵐ x ∂(riemannianVolumeMeasure I M g), 0 ≤ scalarH1ToL2 g b x) :
    scalarMinimalEnergy g (scalarLift g (coreRegularization g α ε hε)) b ≤
      energy (baseCore g) (coreInclusion (baseCore g) α) (radialTest g α b ε hε) +
        κ * ⟪scalarH1ToL2 g (scalarLift g (radialMassScalar g α ε hε)),
          scalarH1ToL2 g b⟫_ℝ := by
  obtain ⟨γ, hγ, hgreen⟩ := hodge_green_native g α
  rw [scalar_green_native, hgreen]
  change -⟪scalarH1ToL2 g (scalarLift g (compactLaplacian g
      (coreRegularization g α ε hε))), scalarH1ToL2 g b⟫_ℝ ≤
    ⟪oneL2 (baseCore g) γ, realize (baseCore g)
      (scalarCovectorHodge g (radialCore g α ε hε) b)⟫_ℝ + _
  rw [scalarCovectorHodge_pairing g c hc]
  let l := scalarH1ToL2 g (scalarLift g
    (compactLaplacian g (coreRegularization g α ε hε)))
  let p := scalarH1ToL2 g (scalarLift g (pairingScalar g (radialCore g α ε hε) γ))
  let m := scalarH1ToL2 g (scalarLift g (radialMassScalar g α ε hε))
  change -⟪l, scalarH1ToL2 g b⟫_ℝ ≤ ⟪p, scalarH1ToL2 g b⟫_ℝ +
    κ * ⟪m, scalarH1ToL2 g b⟫_ℝ
  rw [L2.inner_def, L2.inner_def, L2.inner_def, ← integral_neg, ← integral_const_mul,
    ← integral_add (L2.integrable_inner (𝕜 := ℝ) p (scalarH1ToL2 g b))
      ((L2.integrable_inner (𝕜 := ℝ) m (scalarH1ToL2 g b)).const_mul κ)]
  apply integral_mono_ae (L2.integrable_inner (𝕜 := ℝ) l (scalarH1ToL2 g b)).neg
    ((L2.integrable_inner (𝕜 := ℝ) p (scalarH1ToL2 g b)).add
      ((L2.integrable_inner (𝕜 := ℝ) m (scalarH1ToL2 g b)).const_mul κ))
  filter_upwards [hb,
    scalarLift_ae g (compactLaplacian g (coreRegularization g α ε hε)),
    scalarLift_ae g (pairingScalar g (radialCore g α ε hε) γ),
    scalarLift_ae g (radialMassScalar g α ε hε)] with x hbx hl hp hm
  change -(scalarH1ToL2 g b x * l x) ≤ scalarH1ToL2 g b x * p x +
    κ * (scalarH1ToL2 g b x * m x)
  dsimp only [l, p, m]
  rw [hl, hp, hm, radialMassScalar_apply]
  have hpv : (pairingScalar g (radialCore g α ε hε) γ).val x =
      covectorPair g x (-(hodgeHeat g α.val x)) (asCovector α.val x) /
        Real.sqrt (normSq g α.val x + ε ^ 2) := by
    change covectorPair g x (asCovector γ.val x)
      (asCovector (multiply (normReciprocal g α.val ε hε) α.val) x) = _
    rw [hγ, asCovector_multiply]
    rw [covectorPair_symm g x]
    simp only [covectorPair, smul_apply, smul_eq_mul, normReciprocal]
    change (Real.sqrt (normSq g α.val x + ε ^ 2))⁻¹ *
      covectorPair g x (asCovector α.val x) (-(hodgeHeat g α.val x)) =
      covectorPair g x (-(hodgeHeat g α.val x)) (asCovector α.val x) /
        Real.sqrt (normSq g α.val x + ε ^ 2)
    rw [covectorPair_symm g x (asCovector α.val x)]
    ring
  rw [hpv]
  have h := mul_le_mul_of_nonneg_left
    (coreRegularization_laplacian_bound g κ hRic α ε hε x) hbx
  change -(scalarH1ToL2 g b x * ΔG g (coreRegularization g α ε hε).val x) ≤ _
  convert h using 1 <;> ring

/-- The literal radial mass factor converges in physical scalar L², without finite volume. -/
theorem radialMassScalar_tendsto (g : SmoothRiemannianMetric I M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := I) (c n))
    (α : compactForms (I := I) (M := M) 1) :
    Tendsto (fun n => scalarH1ToL2 g (scalarLift g
      (radialMassScalar g α (normEpsilon n) (normEpsilon_pos n)))) atTop
      (𝓝 (coreNormL2 g α)) := by
  let v := coreCoordinateLp g c hc α
  let a := coreNormL2 g α
  let N : Lp (FiberCoordinates (E := E)) 2 (riemannianVolumeMeasure I M g) → ScalarL2 g :=
    lipschitzWith_one_norm.compLp (norm_zero : ‖(0 : FiberCoordinates (E := E))‖ = 0)
  have hcont : Continuous N := lipschitzWith_one_norm.continuous_compLp _
  have he (n : ℕ) : N (radialLp v a (normEpsilon n)) =
      scalarH1ToL2 g (scalarLift g (radialMassScalar g α (normEpsilon n)
        (normEpsilon_pos n))) := by
    apply Lp.ext
    filter_upwards [lipschitzWith_one_norm.coeFn_compLp
      (norm_zero : ‖(0 : FiberCoordinates (E := E))‖ = 0)
      (radialLp v a (normEpsilon n)),
      (regularized_radial_memLp v a (normEpsilon n)).coeFn_toLp,
      (coreCoordinates_memLp g c hc α).coeFn_toLp, coreNormL2_ae g α,
      scalarLift_ae g (radialMassScalar g α (normEpsilon n) (normEpsilon_pos n))]
      with x hN hr hv ha hm
    change N (radialLp v a (normEpsilon n)) x = _ at hN
    change radialLp v a (normEpsilon n) x = _ at hr
    change v x = fiberCoordinates g c hc x (asCovector α.val x) at hv
    change a x = coreNorm g α.val x at ha
    rw [hN, Function.comp_apply, hr, ha, hv, norm_smul, Real.norm_eq_abs,
      coreCoordinates_norm, hm, radialMassScalar_apply, coreNorm_sq]
    have hn : 0 ≤ coreNorm g α.val x := Real.sqrt_nonneg _
    rw [abs_of_nonneg (div_nonneg hn (Real.sqrt_nonneg _))]
    rw [div_mul_eq_mul_div, ← pow_two, coreNorm_sq]
  have hb : ∀ᵐ x ∂(riemannianVolumeMeasure I M g), 0 ≤ a x ∧ a x ≤ ‖v x‖ := by
    filter_upwards [coreNormL2_ae g α, (coreCoordinates_memLp g c hc α).coeFn_toLp]
      with x ha hv
    change a x = coreNorm g α.val x at ha
    change v x = fiberCoordinates g c hc x (asCovector α.val x) at hv
    rw [ha, hv, coreCoordinates_norm]
    exact ⟨Real.sqrt_nonneg _, le_rfl⟩
  have hz : N (radialLp v a 0) = a := by
    apply Lp.ext
    filter_upwards [radialLp_norm_inner v a hb,
      lipschitzWith_one_norm.coeFn_compLp
        (norm_zero : ‖(0 : FiberCoordinates (E := E))‖ = 0) (radialLp v a 0)] with x hr hn
    exact hn.trans hr.1
  have ht := hcont.continuousAt.tendsto.comp (radialLp_tendsto v a)
  simpa only [Function.comp_def, he, hz] using ht

/-- Every order-bounded native scalar test of a compact covector has an ideal Hodge test. -/
theorem core_ideal_test (g : SmoothRiemannianMetric I M)
    (κ : ℝ) (hκ : 0 ≤ κ) (hRic : RicciLower g κ)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := I) (c n))
    (α : compactForms (I := I) (M := M) 1) (b : ScalarDomain g)
    (hb : ∀ᵐ x ∂(riemannianVolumeMeasure I M g),
      0 ≤ scalarH1ToL2 g b x ∧ scalarH1ToL2 g b x ≤ coreNorm g α.val x) :
    ∃ w : HodgeDomain g,
      Aligned g (physicalNorm g) (oneL2 (baseCore g) α) (realize (baseCore g) w)
        (scalarH1ToL2 g b) ∧
      scalarMinimalEnergy g (coreNormH1 g α) b ≤
        energy (baseCore g) (coreInclusion (baseCore g) α) w +
          κ * ⟪coreNormL2 g α, scalarH1ToL2 g b⟫_ℝ := by
  obtain ⟨w, σ, hσ, hw, hweak⟩ := core_radial_member g κ hκ hRic c hc α b hb
  refine ⟨w, hw, ?_⟩
  have hf := (coreNormH1_tendsto g α).comp hσ.tendsto_atTop
  have hleft := (((scalarMinimalEnergy g).flip b).continuous.continuousAt.tendsto).comp hf
  have hm := ((innerSL ℝ (scalarH1ToL2 g b)).continuous.continuousAt.tendsto).comp
    ((radialMassScalar_tendsto g c hc α).comp hσ.tendsto_atTop)
  have hm' : Tendsto (fun n => ⟪scalarH1ToL2 g (scalarLift g
      (radialMassScalar g α (normEpsilon (σ n)) (normEpsilon_pos (σ n)))),
        scalarH1ToL2 g b⟫_ℝ) atTop (𝓝 ⟪coreNormL2 g α, scalarH1ToL2 g b⟫_ℝ) := by
    simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm] using hm
  have hright := (hweak ((energy (baseCore g)) (coreInclusion (baseCore g) α))).add
    (hm'.const_mul κ)
  exact le_of_tendsto_of_tendsto' hleft hright (fun n =>
    core_radial_regularized_energy g κ hRic c hc α b (normEpsilon (σ n))
      (normEpsilon_pos (σ n)) (hb.mono fun _ hx => hx.1))

/-- Radial multiplication is contractive in the prescribed scalar value. -/
theorem radialLp_scalar_dist_le {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (v : Lp V 2 μ) (a b : Lp ℝ 2 μ) (ε : ℝ) :
    ‖radialLp v a ε - radialLp v b ε‖ ≤ ‖a - b‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_sub (radialLp v a ε) (radialLp v b ε), Lp.coeFn_sub a b,
    (regularized_radial_memLp v a ε).coeFn_toLp,
    (regularized_radial_memLp v b ε).coeFn_toLp] with x hs hab ha hb
  change radialLp v a ε x = _ at ha
  change radialLp v b ε x = _ at hb
  rw [hs, hab]
  simp only [Pi.sub_apply]
  rw [ha, hb]
  have he : (a x / Real.sqrt (‖v x‖ ^ 2 + ε ^ 2)) • v x -
      (b x / Real.sqrt (‖v x‖ ^ 2 + ε ^ 2)) • v x =
      ((a x - b x) / Real.sqrt (‖v x‖ ^ 2 + ε ^ 2)) • v x := by
    rw [sub_div, sub_smul]
  rw [he, Real.norm_eq_abs]
  exact regularized_radial_norm_le (v x) (a x - b x) ε

private theorem radialLp_fixed_tendsto_ae
    {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (v : ℕ → Lp V 2 μ) (v₀ : Lp V 2 μ) (a : Lp ℝ 2 μ)
    (hz : ∀ᵐ x ∂μ, v₀ x = 0 → a x = 0)
    (hv : ∀ᵐ x ∂μ, Tendsto (fun n => v n x) atTop (𝓝 (v₀ x))) :
    Tendsto (fun n => radialLp (v n) a 0) atTop (𝓝 (radialLp v₀ a 0)) := by
  let e := fun n x => (a x / Real.sqrt (‖v n x‖ ^ 2 + (0 : ℝ) ^ 2)) • v n x -
    (a x / Real.sqrt (‖v₀ x‖ ^ 2 + (0 : ℝ) ^ 2)) • v₀ x
  have hm n : MemLp (e n) 2 μ :=
    (regularized_radial_memLp (v n) a 0).sub (regularized_radial_memLp v₀ a 0)
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ _ _ _).mpr
  apply vector_eLpNorm_tendsto_of_integral_sq hm
  have hb : ∀ n, ∀ᵐ x ∂μ, ‖‖e n x‖ ^ 2‖ ≤ 4 * ‖a x‖ ^ 2 := by
    intro n
    filter_upwards with x
    have h : ‖e n x‖ ≤ |a x| + |a x| := (norm_sub_le _ _).trans
      (add_le_add (regularized_radial_norm_le (v n x) (a x) 0)
        (regularized_radial_norm_le (v₀ x) (a x) 0))
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
    nlinarith [sq_nonneg (‖e n x‖ - 2 * |a x|), norm_nonneg (e n x)]
  have hp : ∀ᵐ x ∂μ, Tendsto (fun n => ‖e n x‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [hv, hz] with x hx hz'
    by_cases hzero : v₀ x = 0
    · have he : ∀ n, e n x = 0 := by
        intro n
        simp only [e, hz' hzero, zero_div, zero_smul, sub_self]
      simp only [he, norm_zero, zero_pow (by decide : 2 ≠ 0)]
      exact tendsto_const_nhds
    · have hd : Tendsto (fun n => Real.sqrt (‖v n x‖ ^ 2 + (0 : ℝ) ^ 2)) atTop
          (𝓝 (Real.sqrt (‖v₀ x‖ ^ 2 + (0 : ℝ) ^ 2))) :=
        ((hx.norm.pow 2).add_const _).sqrt
      have hn : Real.sqrt (‖v₀ x‖ ^ 2 + (0 : ℝ) ^ 2) ≠ 0 := by
        simpa only [zero_pow (by decide : 2 ≠ 0), add_zero, Real.sqrt_sq_eq_abs, abs_norm]
          using norm_ne_zero_iff.mpr hzero
      have ht := ((tendsto_const_nhds (x := a x)).div hd hn).smul hx
      have hs := ht.sub_const ((a x / Real.sqrt (‖v₀ x‖ ^ 2 + (0 : ℝ) ^ 2)) • v₀ x)
      simpa only [e, Pi.div_apply, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)]
        using hs.norm.pow 2
  have ht := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n x => ‖e n x‖ ^ 2) (f := fun _ => (0 : ℝ)) (fun x => 4 * ‖a x‖ ^ 2)
    (fun n => (hm n).aestronglyMeasurable.norm.pow 2)
    (((Lp.memLp a).integrable_norm_pow (by norm_num)).const_mul 4) hb hp
  simpa only [integral_zero] using ht

/-- Strong physical convergence gives radial convergence when the limiting scalar vanishes
on the zero fiber. No H¹ continuity of a lattice operation is assumed. -/
theorem radialLp_joint_tendsto
    {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {v : ℕ → Lp V 2 μ} {v₀ : Lp V 2 μ} {a : ℕ → Lp ℝ 2 μ} {a₀ : Lp ℝ 2 μ}
    (hv : Tendsto v atTop (𝓝 v₀)) (ha : Tendsto a atTop (𝓝 a₀))
    (hz : ∀ᵐ x ∂μ, v₀ x = 0 → a₀ x = 0) :
    Tendsto (fun n => radialLp (v n) (a n) 0) atTop (𝓝 (radialLp v₀ a₀ 0)) := by
  have hfix : Tendsto (fun n => radialLp (v n) a₀ 0) atTop (𝓝 (radialLp v₀ a₀ 0)) := by
    apply tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨ms, _, hms⟩ := ((tendstoInMeasure_of_tendsto_Lp hv).comp hns).exists_seq_tendsto_ae
    exact ⟨ms, radialLp_fixed_tendsto_ae (fun n => v (ns (ms n))) v₀ a₀ hz hms⟩
  have hsmall : Tendsto (fun n => radialLp (v n) (a n) 0 - radialLp (v n) a₀ 0) atTop
      (𝓝 0) := by
    apply squeeze_zero_norm (fun n => radialLp_scalar_dist_le (v n) (a n) a₀ 0)
    simpa only [sub_self, norm_zero] using (ha.sub_const a₀).norm
  simpa only [sub_add_cancel, zero_add] using hsmall.add hfix

/-- The radial graph bound is uniform in both varying native inputs and epsilon. -/
theorem radialTest_uniform_graph_bound (g : SmoothRiemannianMetric I M)
    (κ : ℝ) (hκ : 0 ≤ κ) (hRic : RicciLower g κ)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := I) (c n))
    (α : compactForms (I := I) (M := M) 1) (b : ScalarDomain g) (ε : ℝ) (hε : 0 < ε)
    (hb : ∀ᵐ x ∂(riemannianVolumeMeasure I M g),
      0 ≤ scalarH1ToL2 g b x ∧ scalarH1ToL2 g b x ≤ coreNorm g α.val x) :
    ‖radialTest g α b ε hε‖ ^ 2 ≤ ((Module.finrank ℝ E : ℝ) + 2) *
      (3 * ‖b‖ ^ 2 + 8 * (1 + κ) * ‖coreInclusion (baseCore g) α‖ ^ 2) := by
  let μ := riemannianVolumeMeasure I M g
  have hd : ‖covariantCoordinates g c hc (radialTest g α b ε hε)‖ ^ 2 ≤
      8 * ∫ x, connectionEnergy g α.val x ∂μ +
        2 * ∫ x, g.inner x (scalarGlobalGradient g b x) (scalarGlobalGradient g b x) ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((integrable_connectionEnergy g α).const_mul 8)
        ((scalarGlobalGradient_energy g b).1.const_mul 2)]
    apply integral_mono_ae ((Lp.memLp _).integrable_norm_pow (by norm_num))
      (((integrable_connectionEnergy g α).const_mul 8).add
        ((scalarGlobalGradient_energy g b).1.const_mul 2))
    exact radialTest_derivative_bound g κ hκ hRic c hc α b ε hε hb
  have hm := pow_le_pow_left₀ (norm_nonneg _)
    (radialTest_mass_le g c hc α b ε hε (hb.mono fun _ hx => hx.1)) 2
  have hcE := pow_le_pow_left₀ (norm_nonneg _)
    (coreDerivativeLp_norm_le g κ hκ hRic c hc α) 2
  rw [coreDerivativeLp_norm_sq, mul_pow, Real.sq_sqrt (by linarith : 0 ≤ 1 + κ)] at hcE
  have hscalar := (scalarGlobalGradient_energy g b).2.2
  have hmass := pow_le_pow_left₀ (norm_nonneg _) (norm_scalarH1ToL2_apply_le g b) 2
  apply (hodge_norm_sq_le_coordinates g κ hκ hRic c hc (radialTest g α b ε hε)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ (Module.finrank ℝ E : ℝ) + 2)
  change ‖b‖ ^ 2 = ‖scalarH1ToL2 g b‖ ^ 2 +
    ∫ x, g.inner x (scalarGlobalGradient g b x) (scalarGlobalGradient g b x) ∂μ at hscalar
  dsimp only [μ] at hd hscalar
  nlinarith [sq_nonneg ‖b‖, sq_nonneg ‖scalarH1ToL2 g b‖]

/-- The compact-input ideal test retains a quantitative bound for the completion passage. -/
theorem core_ideal_test_bounded (g : SmoothRiemannianMetric I M)
    (κ : ℝ) (hκ : 0 ≤ κ) (hRic : RicciLower g κ)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := I) (c n))
    (α : compactForms (I := I) (M := M) 1) (b : ScalarDomain g)
    (hb : ∀ᵐ x ∂(riemannianVolumeMeasure I M g),
      0 ≤ scalarH1ToL2 g b x ∧ scalarH1ToL2 g b x ≤ coreNorm g α.val x) :
    ∃ w : HodgeDomain g,
      Aligned g (physicalNorm g) (oneL2 (baseCore g) α) (realize (baseCore g) w)
        (scalarH1ToL2 g b) ∧
      scalarMinimalEnergy g (coreNormH1 g α) b ≤
        energy (baseCore g) (coreInclusion (baseCore g) α) w +
          κ * ⟪coreNormL2 g α, scalarH1ToL2 g b⟫_ℝ ∧
      covectorCoordinates g c hc (realize (baseCore g) w) =
        radialLp (coreCoordinateLp g c hc α) (scalarH1ToL2 g b) 0 ∧
      ‖w‖ ^ 2 ≤ ((Module.finrank ℝ E : ℝ) + 2) *
        (3 * ‖b‖ ^ 2 + 8 * (1 + κ) * ‖coreInclusion (baseCore g) α‖ ^ 2) := by
  let C := ((Module.finrank ℝ E : ℝ) + 2) *
    (3 * ‖b‖ ^ 2 + 8 * (1 + κ) * ‖coreInclusion (baseCore g) α‖ ^ 2)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  let R : NNReal := ⟨Real.sqrt C, Real.sqrt_nonneg _⟩
  have hs (n : ℕ) : ‖radialTest g α b (normEpsilon n) (normEpsilon_pos n)‖ ≤ (R : ℝ) := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg C)).mp
    rw [Real.sq_sqrt hC]
    exact radialTest_uniform_graph_bound g κ hκ hRic c hc α b
      (normEpsilon n) (normEpsilon_pos n) hb
  obtain ⟨v, hv, hcoord⟩ := radialTest_realize_tendsto g c hc α b
  obtain ⟨w, σ, hσ, hw, hwR, _⟩ := hodge_weak_subsequence_of_realize_tendsto g
    (fun n => radialTest g α b (normEpsilon n) (normEpsilon_pos n)) R hs v hv
  obtain ⟨w', halign, henergy⟩ := core_ideal_test g κ hκ hRic c hc α b hb
  have hbound : ∀ᵐ x ∂(riemannianVolumeMeasure I M g),
      0 ≤ scalarH1ToL2 g b x ∧ scalarH1ToL2 g b x ≤ physicalNorm g (oneL2 (baseCore g) α) x := by
    rw [physicalNorm_oneL2]
    filter_upwards [hb, coreNormL2_ae g α] with x hx hn
    simpa only [hn] using hx
  have halign' : Aligned g (physicalNorm g) (oneL2 (baseCore g) α)
      (realize (baseCore g) w) (scalarH1ToL2 g b) := by
    apply aligned_of_radial_coordinates g c hc _ _ _ hbound
    rw [hw, hcoord, covectorCoordinates_core]
  have heq : w' = w := (baseCore_spec g).2.2.1.2.2.1
    (aligned_unique g _ _ _ _ hbound halign halign')
  subst w'
  refine ⟨w, halign', henergy, ?_, ?_⟩
  · rw [hw, hcoord]
  · have h := pow_le_pow_left₀ (norm_nonneg _) hwR 2
    change ‖w‖ ^ 2 ≤ (Real.sqrt C) ^ 2 at h
    rw [Real.sq_sqrt hC] at h
    exact h

private theorem bilinear_strong_weak_tendsto
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (B : X →L[ℝ] Y →L[ℝ] ℝ) {x : ℕ → X} {x₀ : X} {y : ℕ → Y} {y₀ : Y}
    (hx : Tendsto x atTop (𝓝 x₀)) (R : ℝ) (hy : ∀ n, ‖y n‖ ≤ R)
    (hw : ∀ l : Y →L[ℝ] ℝ, Tendsto (fun n => l (y n)) atTop (𝓝 (l y₀))) :
    Tendsto (fun n => B (x n) (y n)) atTop (𝓝 (B x₀ y₀)) := by
  have hsmall : Tendsto (fun n => B (x n - x₀) (y n)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => ?_)
      (by simpa only [sub_self, norm_zero, mul_zero, zero_mul] using
        (((hx.sub_const x₀).norm.const_mul ‖B‖).mul_const R))
    exact ((B (x n - x₀)).le_opNorm (y n)).trans
      (mul_le_mul (B.le_opNorm _) (hy n) (norm_nonneg _) (mul_nonneg (norm_nonneg _)
        (norm_nonneg _)))
  have h := hsmall.add (hw (B x₀))
  simpa only [map_sub, sub_apply, sub_add_cancel, zero_add] using h

omit [BoundarylessManifold I M] in
/-- Order truncation gives bounded native tests and whole physical L² convergence. -/
theorem scalar_order_truncation_sequence (g : SmoothRiemannianMetric I M)
    (s : ℕ → ScalarDomain g) (a b : ScalarDomain g) (hs : Tendsto s atTop (𝓝 a))
    (hb : ∀ᵐ x ∂(riemannianVolumeMeasure I M g),
      scalarH1ToL2 g b x ≤ scalarH1ToL2 g a x) :
    (∃ R : NNReal, ∀ n, ‖scalarH1Min g b (s n)‖ ≤ (R : ℝ)) ∧
    Tendsto (fun n => scalarH1ToL2 g (scalarH1Min g b (s n))) atTop
      (𝓝 (scalarH1ToL2 g b)) := by
  constructor
  · obtain ⟨C, hC, hCs⟩ := (Metric.isBounded_range_of_tendsto _ hs).exists_pos_norm_le
    refine ⟨⟨Real.sqrt (‖b‖ ^ 2 + C ^ 2), Real.sqrt_nonneg _⟩, fun n => ?_⟩
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    have hnorm := scalarH1Lattice_norm g b (s n)
    have hbound := pow_le_pow_left₀ (norm_nonneg _) (hCs _ (mem_range_self n)) 2
    linarith [sq_nonneg ‖scalarH1Max g b (s n)‖]
  · have hval := (scalarH1ToL2 g).continuous.continuousAt.tendsto.comp hs
    have hbound (n : ℕ) :
        ‖scalarH1ToL2 g (scalarH1Min g b (s n)) - scalarH1ToL2 g b‖ ≤
          ‖scalarH1ToL2 g (s n) - scalarH1ToL2 g a‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [scalarH1Min_scalar g b (s n), hb,
        Lp.coeFn_sub (scalarH1ToL2 g (scalarH1Min g b (s n))) (scalarH1ToL2 g b),
        Lp.coeFn_sub (scalarH1ToL2 g (s n)) (scalarH1ToL2 g a)] with x hmin hba hsub hdiff
      rw [hsub, hdiff]
      simp only [Pi.sub_apply, Real.norm_eq_abs]
      rw [hmin]
      by_cases h : scalarH1ToL2 g b x ≤ scalarH1ToL2 g (s n) x
      · rw [min_eq_left h, sub_self, abs_zero]
        exact abs_nonneg _
      · rw [min_eq_right (le_of_not_ge h), abs_of_nonpos (by linarith),
          abs_of_nonpos (by linarith)]
        linarith
    have hz : Tendsto (fun n => scalarH1ToL2 g (scalarH1Min g b (s n)) -
        scalarH1ToL2 g b) atTop (𝓝 0) := by
      apply squeeze_zero_norm hbound
      simpa only [Function.comp_def, sub_self, norm_zero] using
        (hval.sub_const (scalarH1ToL2 g a)).norm
    exact (tendsto_sub_nhds_zero_iff).mp hz

/-- The actual compact-core radial tests produce a generalized ideal test for every native input. -/
theorem exists_ideal_test (g : SmoothRiemannianMetric I M)
    (κ : ℝ) (hκ : 0 ≤ κ) (hRic : RicciLower g κ)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := I) (c n))
    (u : HodgeDomain g) (b : ScalarDomain g)
    (hb : ∀ᵐ x ∂(riemannianVolumeMeasure I M g),
      0 ≤ scalarH1ToL2 g b x ∧ scalarH1ToL2 g b x ≤ physicalNorm g (realize (baseCore g) u) x) :
    ∃ w : HodgeDomain g,
      Aligned g (physicalNorm g) (realize (baseCore g) u) (realize (baseCore g) w)
        (scalarH1ToL2 g b) ∧
      scalarMinimalEnergy g (formNorm g κ hκ hRic u) b ≤
        energy (baseCore g) u w + κ * ⟪physicalNorm g (realize (baseCore g) u),
          scalarH1ToL2 g b⟫_ℝ := by
  classical
  obtain ⟨α, hα⟩ := hodgeDomain_core_sequence g u
  let s := fun n => coreNormH1 g (α n)
  let a := formNorm g κ hκ hRic u
  let bs := fun n => scalarH1Min g b (s n)
  have hs : Tendsto s atTop (𝓝 a) := formNorm_core_sequence_tendsto g κ hκ hRic c hc u α hα
  have hba : ∀ᵐ x ∂(riemannianVolumeMeasure I M g),
      scalarH1ToL2 g b x ≤ scalarH1ToL2 g a x := by
    rw [(formNorm_spec g κ hκ hRic u).1]
    exact hb.mono fun _ hx => hx.2
  obtain ⟨⟨Rb, hRb⟩, hbs⟩ := scalar_order_truncation_sequence g s a b hs hba
  have hbcore (n : ℕ) : ∀ᵐ x ∂(riemannianVolumeMeasure I M g),
      0 ≤ scalarH1ToL2 g (bs n) x ∧
        scalarH1ToL2 g (bs n) x ≤ coreNorm g (α n).val x := by
    filter_upwards [scalarH1Min_scalar g b (s n), hb, coreNormH1_scalar_ae g (α n)]
      with x hm hx hn
    change scalarH1ToL2 g (bs n) x = min (scalarH1ToL2 g b x) (scalarH1ToL2 g (s n) x) at hm
    change scalarH1ToL2 g (s n) x = coreNorm g (α n).val x at hn
    rw [hm, hn]
    exact ⟨le_min hx.1 (Real.sqrt_nonneg _), min_le_right _ _⟩
  choose ws hwa hwE hwcoord hwnorm using
    (fun n => core_ideal_test_bounded g κ hκ hRic c hc (α n) (bs n) (hbcore n))
  obtain ⟨C, hC, hCα⟩ := (Metric.isBounded_range_of_tendsto _ hα).exists_pos_norm_le
  let K := ((Module.finrank ℝ E : ℝ) + 2) * (3 * (Rb : ℝ) ^ 2 + 8 * (1 + κ) * C ^ 2)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  let Rw : NNReal := ⟨Real.sqrt K, Real.sqrt_nonneg _⟩
  have hRw (n : ℕ) : ‖ws n‖ ≤ (Rw : ℝ) := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg K)).mp
    rw [Real.sq_sqrt hK]
    apply (hwnorm n).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ (Module.finrank ℝ E : ℝ) + 2)
    exact add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hRb n) 2) (by norm_num))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        (hCα _ (mem_range_self n)) 2) (by positivity))
  obtain ⟨b', σ, hσ, hb', _, hweakb, _, _, _⟩ :=
    scalarH1_weak_subsequence_of_tendsto_L2 g bs (scalarH1ToL2 g b) Rb hRb hbs
  have heqb : b' = b := scalarH1ToL2_injective g hb'
  subst b'
  obtain ⟨w, τ, hτ, _, hweakw⟩ := comparison_hilbert_weak_subsequence
    (fun n => ws (σ n)) Rw (fun n => hRw (σ n))
  let ρ := fun n => σ (τ n)
  have hρ : Tendsto ρ atTop atTop := hσ.tendsto_atTop.comp hτ.tendsto_atTop
  have hweakb' (l : ScalarDomain g →L[ℝ] ℝ) :
      Tendsto (fun n => l (bs (ρ n))) atTop (𝓝 (l b)) :=
    (hweakb l).comp hτ.tendsto_atTop
  have hr : Tendsto (fun n => oneL2 (baseCore g) (α n)) atTop
      (𝓝 (realize (baseCore g) u)) := by
    have h := (realize (baseCore g)).continuous.continuousAt.tendsto.comp hα
    exact h.congr' (Eventually.of_forall fun n =>
      ((baseCore_spec g).2.2.1.2.2.2.2.2.1 (α n)).1)
  have hv : Tendsto (fun n => coreCoordinateLp g c hc (α n)) atTop
      (𝓝 (covectorCoordinates g c hc (realize (baseCore g) u))) := by
    simpa only [Function.comp_def, covectorCoordinates_core] using
      (covectorCoordinates g c hc).continuous.continuousAt.tendsto.comp hr
  have hz : ∀ᵐ x ∂(riemannianVolumeMeasure I M g),
      covectorCoordinates g c hc (realize (baseCore g) u) x = 0 → scalarH1ToL2 g b x = 0 := by
    filter_upwards [hb, covectorCoordinates_physicalNorm g c hc (realize (baseCore g) u)]
      with x hx hn
    intro hz
    rw [hz, norm_zero] at hn
    exact le_antisymm (hx.2.trans (le_of_eq hn.symm)) hx.1
  have hradial := radialLp_joint_tendsto hv hbs hz
  have hwcoords : covectorCoordinates g c hc (realize (baseCore g) w) =
      radialLp (covectorCoordinates g c hc (realize (baseCore g) u)) (scalarH1ToL2 g b) 0 := by
    apply ext_inner_left ℝ
    intro z
    have hwlim := hweakw ((innerSL ℝ z).comp
      ((covectorCoordinates g c hc).comp (realize (baseCore g))))
    have hrlim := (innerSL ℝ z).continuous.continuousAt.tendsto.comp (hradial.comp hρ)
    have he : Tendsto (fun n => ⟪z, covectorCoordinates g c hc
        (realize (baseCore g) (ws (ρ n)))⟫_ℝ) atTop
        (𝓝 ⟪z, radialLp (covectorCoordinates g c hc (realize (baseCore g) u))
          (scalarH1ToL2 g b) 0⟫_ℝ) := by
      simpa only [hwcoord, Function.comp_def, innerSL_apply_apply] using hrlim
    exact tendsto_nhds_unique hwlim he
  refine ⟨w, aligned_of_radial_coordinates g c hc _ _ _ hb hwcoords, ?_⟩
  have hleft := bilinear_strong_weak_tendsto (scalarMinimalEnergy g) (hs.comp hρ)
    (Rb : ℝ) (fun n => hRb (ρ n)) hweakb'
  have hright := bilinear_strong_weak_tendsto (energy (baseCore g)) (hα.comp hρ)
    (Rw : ℝ) (fun n => hRw (ρ n)) hweakw
  have hN : Tendsto (fun n => coreNormL2 g (α n)) atTop
      (𝓝 (physicalNorm g (realize (baseCore g) u))) := by
    simpa only [Function.comp_def, physicalNorm_oneL2] using
      (physicalNorm_lipschitz g).continuous.continuousAt.tendsto.comp hr
  have hmass := ((hN.comp hρ).inner (hbs.comp hρ)).const_mul κ
  exact le_of_tendsto_of_tendsto' hleft (hright.add hmass) (fun n => hwE (ρ n))

/-- The complete generalized ideal-test producer includes the empty manifold case. -/
theorem idealTests_contract (g : SmoothRiemannianMetric I M)
    (κ : ℝ) (hκ : 0 ≤ κ) (hRic : RicciLower g κ) :
    IdealTests g κ (physicalNorm g) (formNorm g κ hκ hRic) := by
  classical
  intro u b hb
  cases isEmpty_or_nonempty M with
  | inl he =>
      let := he
      have hsb (a : ScalarDomain g) : a = 0 := by
        apply scalarH1ToL2_injective g
        apply Lp.ext
        exact Eventually.of_forall fun x => isEmptyElim x
      have hN (v : CovectorL2 g) : physicalNorm g v = 0 := by
        apply Lp.ext
        exact Eventually.of_forall fun x => isEmptyElim x
      have hu (v : CovectorL2 g) : v = 0 := by
        apply norm_eq_zero.mp
        rw [← physicalNorm_norm g v, hN, norm_zero]
      have hH (v : HodgeDomain g) : v = 0 := by
        apply (baseCore_spec g).2.2.1.2.2.1
        exact (hu (realize (baseCore g) v)).trans ((realize (baseCore g)).map_zero).symm
      have hub := hH u
      have hbb := hsb b
      subst u
      subst b
      have hν : formNorm g κ hκ hRic 0 = 0 := hsb _
      refine ⟨0, ?_, fun w _ => hH w⟩
      have hr0 : realize (baseCore g) (0 : HodgeDomain g) = 0 :=
        (realize (baseCore g)).map_zero
      have hs0 : scalarH1ToL2 g (0 : ScalarDomain g) = 0 := (scalarH1ToL2 g).map_zero
      have he0 : energy (baseCore g) (0 : HodgeDomain g) 0 = 0 :=
        ((energy (baseCore g)) 0).map_zero
      have hsE : scalarMinimalEnergy g (0 : ScalarDomain g) 0 = 0 :=
        ((scalarMinimalEnergy g) 0).map_zero
      simp only [Aligned, hr0, hs0, hν, he0, hsE, physicalNorm_zero, inner_zero_right,
        mul_zero, zero_add, le_refl, and_self]
  | inr he =>
      let := he
      obtain ⟨c, hc⟩ := exists_frame_centers (I := I) (M := M)
      obtain ⟨w, hw, hE⟩ := exists_ideal_test g κ hκ hRic c hc u b hb
      exact ⟨w, ⟨hw, hE⟩, fun w' hw' => ideal_test_unique g u w' w b hb hw'.1 hw⟩

/-- The complete physical scalar/covector minimal-form comparison family. -/
theorem scalar_covector_form_comparison (g : SmoothRiemannianMetric I M) : WholeContract g := by
  refine ⟨coreWeitzenbock g, physicalNorm g, physicalNorm_spec g, ?_, fun κ hκ hRic => ?_⟩
  · intro N hN
    exact (physicalNorm_exists_unique g).unique hN (physicalNorm_spec g)
  · exact ⟨formNorm g κ hκ hRic, formNorm_contract g κ hκ hRic,
      idealTests_contract g κ hκ hRic⟩

end DifferentialGeometry.Geometry.Riemannian.Forms.ScalarComparison

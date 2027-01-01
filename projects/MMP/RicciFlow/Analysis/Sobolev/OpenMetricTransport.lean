/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorRelativeForm
import RicciFlow.Analysis.Sobolev.VectorMetricFamilyForms
import RicciFlow.Analysis.Sobolev.ScalarMetricFamilyForms
import RicciFlow.Analysis.Sobolev.ScalarRelativeWeakLaplacian

/-! # Native open extension and physical metric transport -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.VectorField DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

omit [I.Boundaryless] [SigmaCompactSpace M] in
private theorem native_difference_restrictOpen (q r : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) (x : U) (v w : TangentSpace I x) :
    CovariantDerivative.difference (LeviCivita (q.restrictOpen U))
        (LeviCivita (r.restrictOpen U)) x v w =
      CovariantDerivative.difference (LeviCivita q) (LeviCivita r) (x : M) v w := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨Y, hY⟩ := ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
    (F := E) (V := TangentSpace I) (x : M) v
  have hYU : restrictOpenTangentField U (fun y => Y y) x = v := by
    simpa only [restrictOpenTangentField_apply] using! hY
  conv_lhs => rw [← hYU]
  conv_rhs => rw [← hY]
  unfold CovariantDerivative.difference
  rw [IsCovariantDerivativeOn.difference_apply _ _ (mem_univ x)
    (mdiffAt_restrictOpen_section U Y x),
    IsCovariantDerivativeOn.difference_apply _ _ (mem_univ (x : M)) Y.mdifferentiableAt]
  simp only [sub_apply]
  exact congrArg₂ (· - ·) (metricCov_restrictOpen_globalSection q U Y x w)
    (metricCov_restrictOpen_globalSection r U Y x w)


/-- The actual native vector open isometry preserves L2 mass and Dirichlet energy. -/
theorem vectorOpenH1Isometry_mass_energy (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    ∀ a b : TensorH1Compl (g.restrictOpen U) 1 0,
      ⟪TensorH1ComplToTensorL2 g 1 0 (vectorOpenH1Isometry g U a),
        TensorH1ComplToTensorL2 g 1 0 (vectorOpenH1Isometry g U b)⟫_ℝ =
        ⟪TensorH1ComplToTensorL2 (g.restrictOpen U) 1 0 a,
          TensorH1ComplToTensorL2 (g.restrictOpen U) 1 0 b⟫_ℝ ∧
      vectorH1Energy g (vectorOpenH1Isometry g U a) (vectorOpenH1Isometry g U b) =
        vectorH1Energy (g.restrictOpen U) a b := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  intro _σ a b
  obtain ⟨L, hL, _⟩ := exists_unique_native_vector_open_extension g U
  have hc := (exists_unique_native_vector_open_H1_extension g U).choose_spec.1.2 L hL.1
  have hcL (v : TensorH1Compl (g.restrictOpen U) 1 0) :
      TensorH1ComplToTensorL2 g 1 0 (vectorOpenH1Isometry g U v) =
        L (TensorH1ComplToTensorL2 (g.restrictOpen U) 1 0 v) := hc.1 v
  have hm : ⟪TensorH1ComplToTensorL2 g 1 0 (vectorOpenH1Isometry g U a),
      TensorH1ComplToTensorL2 g 1 0 (vectorOpenH1Isometry g U b)⟫_ℝ =
      ⟪TensorH1ComplToTensorL2 (g.restrictOpen U) 1 0 a,
        TensorH1ComplToTensorL2 (g.restrictOpen U) 1 0 b⟫_ℝ := by
    rw [hcL a, hcL b, L.inner_map_map]
  refine ⟨hm, ?_⟩
  rw [vectorH1Energy_apply, vectorH1Energy_apply,
    (vectorOpenH1Isometry g U).inner_map_map, hm]

/-- Canonical scalar metric transport commutes with the actual open H1 extension. -/
theorem scalarH1MetricEquiv_openExtension (g h : SmoothRiemannianMetric I M) {C CU : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g h C)
    (U : TopologicalSpace.Opens M)
    (hbU : MetricUniformEquivalentOn (univ : Set U)
      (g.restrictOpen U) (h.restrictOpen U) CU) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    ∀ a : TensorH1Compl (g.restrictOpen U) 0 0,
      scalarH1MetricEquiv g h hb (scalarOpenH1Isometry g U a) =
        scalarOpenH1Isometry h U
          (scalarH1MetricEquiv (g.restrictOpen U) (h.restrictOpen U) hbU a) := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  intro _σ a
  refine UniformSpace.Completion.induction_on a (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro S
  have hs := congrArg (smoothToTensorH1Compl (g.restrictOpen U) 0 0)
    (SmoothCcTensorH1.eq_ofScalar_scalar0 (g.restrictOpen U) S)
  change scalarH1MetricEquiv g h hb
    (scalarOpenH1Isometry g U (smoothToTensorH1Compl (g.restrictOpen U) 0 0 S)) =
      scalarOpenH1Isometry h U (scalarH1MetricEquiv (g.restrictOpen U) (h.restrictOpen U)
        hbU (smoothToTensorH1Compl (g.restrictOpen U) 0 0 S))
  rw [hs, scalarOpenH1Isometry_ofScalar, scalarH1MetricEquiv_ofScalar,
    scalarH1MetricEquiv_ofScalar, scalarOpenH1Isometry_ofScalar]

/-- Canonical vector metric transport commutes with the actual open H1 extension. -/
theorem vectorH1MetricEquiv_openExtension (g h : SmoothRiemannianMetric I M) {C B CU BU : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g h C) (hA : VectorConnectionBound g h B)
    (U : TopologicalSpace.Opens M)
    (hbU : MetricUniformEquivalentOn (univ : Set U)
      (g.restrictOpen U) (h.restrictOpen U) CU)
    (hAU : VectorConnectionBound (g.restrictOpen U) (h.restrictOpen U) BU) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    ∀ a : TensorH1Compl (g.restrictOpen U) 1 0,
      vectorH1MetricEquiv g h hb hA (vectorOpenH1Isometry g U a) =
        vectorOpenH1Isometry h U
          (vectorH1MetricEquiv (g.restrictOpen U) (h.restrictOpen U) hbU hAU a) := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  intro _σ a
  refine (denseRange_compactTangentTensorH1 (g.restrictOpen U)).induction_on a
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro X
  obtain ⟨Y, hY, heY⟩ := (exists_unique_native_vector_open_H1_extension g U).choose_spec.1.1 X
  obtain ⟨Z, hZ, heZ⟩ := (exists_unique_native_vector_open_H1_extension h U).choose_spec.1.1 X
  have hyz : Y = Z := by
    apply Subtype.ext
    apply ContMDiffSection.ext
    intro x
    exact (hY x).trans (hZ x).symm
  change vectorH1MetricEquiv g h hb hA
    (vectorOpenH1Isometry g U (smoothToTensorH1Compl (g.restrictOpen U) 1 0
      (vectorCoreToTensorH1 (g.restrictOpen U)
        (compactlySupportedSmoothTangentSections I U).subtype
        compactlySupportedSmoothTangentSections_support X))) = _
  change vectorOpenH1Isometry g U (smoothToTensorH1Compl (g.restrictOpen U) 1 0
    (vectorCoreToTensorH1 (g.restrictOpen U)
      (compactlySupportedSmoothTangentSections I U).subtype
      compactlySupportedSmoothTangentSections_support X)) =
    smoothToTensorH1Compl g 1 0 (vectorCoreToTensorH1 g
      (compactlySupportedSmoothTangentSections I M).subtype
      compactlySupportedSmoothTangentSections_support Y) at heY
  change vectorOpenH1Isometry h U (smoothToTensorH1Compl (h.restrictOpen U) 1 0
    (vectorCoreToTensorH1 (h.restrictOpen U)
      (compactlySupportedSmoothTangentSections I U).subtype
      compactlySupportedSmoothTangentSections_support X)) =
    smoothToTensorH1Compl h 1 0 (vectorCoreToTensorH1 h
      (compactlySupportedSmoothTangentSections I M).subtype
      compactlySupportedSmoothTangentSections_support Z) at heZ
  erw [heY, vectorH1MetricEquiv_tangent, vectorH1MetricEquiv_tangent, heZ, hyz]

/-- Open restriction retains the same metric bounds and the actual transported mass and energy. -/
theorem exists_native_open_metric_transport (q h : SmoothRiemannianMetric I M) {C B : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) q h C) (hA : VectorConnectionBound q h B)
    (U : TopologicalSpace.Opens M) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    ∃ (hbU : MetricUniformEquivalentOn (univ : Set U) (q.restrictOpen U) (h.restrictOpen U) C)
      (hAU : VectorConnectionBound (q.restrictOpen U) (h.restrictOpen U) B),
      let F := vectorH1MetricEquiv q h hb hA
      let FU := vectorH1MetricEquiv (q.restrictOpen U) (h.restrictOpen U) hbU hAU
      let T := scalarH1MetricEquiv q h hb
      let TU := scalarH1MetricEquiv (q.restrictOpen U) (h.restrictOpen U) hbU
      (∀ a, F (vectorOpenH1Isometry q U a) = vectorOpenH1Isometry h U (FU a)) ∧
      (∀ f, T (scalarOpenH1Isometry q U f) = scalarOpenH1Isometry h U (TU f)) ∧
      (∀ a b,
        ⟪TensorH1ComplToTensorL2 h 1 0 (F (vectorOpenH1Isometry q U a)),
          TensorH1ComplToTensorL2 h 1 0 (F (vectorOpenH1Isometry q U b))⟫_ℝ =
          ⟪TensorH1ComplToTensorL2 (h.restrictOpen U) 1 0 (FU a),
            TensorH1ComplToTensorL2 (h.restrictOpen U) 1 0 (FU b)⟫_ℝ ∧
        vectorH1Energy h (F (vectorOpenH1Isometry q U a)) (F (vectorOpenH1Isometry q U b)) =
          vectorH1Energy (h.restrictOpen U) (FU a) (FU b)) ∧
      (∀ f k,
        ⟪scalarH1ToL2 h (T (scalarOpenH1Isometry q U f)),
          scalarH1ToL2 h (T (scalarOpenH1Isometry q U k))⟫_ℝ =
          ⟪scalarH1ToL2 (h.restrictOpen U) (TU f), scalarH1ToL2 (h.restrictOpen U) (TU k)⟫_ℝ ∧
        scalarMinimalEnergy h (T (scalarOpenH1Isometry q U f)) (T (scalarOpenH1Isometry q U k)) =
          scalarMinimalEnergy (h.restrictOpen U) (TU f) (TU k)) := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  have hbU : MetricUniformEquivalentOn (univ : Set U) (q.restrictOpen U) (h.restrictOpen U) C :=
    ⟨hb.1, fun x _ v => by
      simpa only [SmoothRiemannianMetric.restrictOpen_inner] using hb.2 x.val (mem_univ _) v⟩
  have hAU : VectorConnectionBound (q.restrictOpen U) (h.restrictOpen U) B := by
    refine ⟨hA.1, fun x v w => ?_⟩
    dsimp only
    rw [native_difference_restrictOpen]
    simpa only [SmoothRiemannianMetric.restrictOpen_inner] using! hA.2 x.val v w
  refine ⟨hbU, hAU, ?_⟩
  dsimp only
  have hv := vectorH1MetricEquiv_openExtension q h hb hA U hbU hAU
  have hs := scalarH1MetricEquiv_openExtension q h hb U hbU
  refine ⟨hv, hs, ?_, ?_⟩
  · intro a b
    rw [hv a, hv b]
    exact vectorOpenH1Isometry_mass_energy h U _ _
  · intro f k
    rw [hs f, hs k]
    refine ⟨?_, scalarOpenH1Isometry_energy h U _ _⟩
    have hm (v : TensorH1Compl (h.restrictOpen U) 0 0) :
        scalarH1ToL2 h (scalarOpenH1Isometry h U v) =
          scalarOpenL2Isometry h U (scalarH1ToL2 (h.restrictOpen U) v) :=
      scalarOpenH1Isometry_scalar h U v
    rw [hm, hm, (scalarOpenL2Isometry h U).inner_map_map]

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral

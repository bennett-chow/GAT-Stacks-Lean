/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.NestedLocalMetricTransport
import RicciFlow.Analysis.Sobolev.OpenMetricTransport

/-! # Native local metric transport preserves extension agreement -/
noncomputable section
open DifferentialGeometry.Geometry.Operator
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.VectorField DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev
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

/-- Agreement of native extensions is preserved using bounds on one common open carrier. -/
def nativeLocalMetricExtensionCongruenceContract
    (q g : SmoothRiemannianMetric I M) (B U V : TopologicalSpace.Opens M) : Prop :=
  let : SigmaCompactSpace B := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I B.isOpen)
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I V.isOpen)
  let qB := q.restrictOpen B
  let qU := q.restrictOpen U
  let qV := q.restrictOpen V
  let gB := g.restrictOpen B
  let gU := g.restrictOpen U
  let gV := g.restrictOpen V
  ∀ {CB CU CV KB KU KV : ℝ}
    (_hbB : MetricUniformEquivalentOn (univ : Set B) qB gB CB)
    (_hAB : VectorConnectionBound qB gB KB)
    (hbU : MetricUniformEquivalentOn (univ : Set U) qU gU CU)
    (hAU : VectorConnectionBound qU gU KU)
    (hbV : MetricUniformEquivalentOn (univ : Set V) qV gV CV)
    (hAV : VectorConnectionBound qV gV KV),
    let HU := vectorH1MetricEquiv qU gU hbU hAU
    let HV := vectorH1MetricEquiv qV gV hbV hAV
    ∀ (a : TensorH1Compl qU 1 0) (b : TensorH1Compl qV 1 0),
      vectorOpenH1Isometry q U a = vectorOpenH1Isometry q V b →
      vectorOpenH1Isometry g U (HU a) = vectorOpenH1Isometry g V (HV b)

private lemma common_carrier_lift
    (q g : SmoothRiemannianMetric I M) (B U : TopologicalSpace.Opens M)
    [SigmaCompactSpace B] [SigmaCompactSpace U] (hUB : U ≤ B)
    {CB CU KB KU : ℝ}
    (hbB : MetricUniformEquivalentOn (univ : Set B) (q.restrictOpen B) (g.restrictOpen B) CB)
    (hAB : VectorConnectionBound (q.restrictOpen B) (g.restrictOpen B) KB)
    (hbU : MetricUniformEquivalentOn (univ : Set U) (q.restrictOpen U) (g.restrictOpen U) CU)
    (hAU : VectorConnectionBound (q.restrictOpen U) (g.restrictOpen U) KU)
    (a : TensorH1Compl (q.restrictOpen U) 1 0) :
    ∃ z : TensorH1Compl (q.restrictOpen B) 1 0,
      vectorOpenH1Isometry q B z = vectorOpenH1Isometry q U a ∧
      vectorOpenH1Isometry g B
          (vectorH1MetricEquiv (q.restrictOpen B) (g.restrictOpen B) hbB hAB z) =
        vectorOpenH1Isometry g U
          (vectorH1MetricEquiv (q.restrictOpen U) (g.restrictOpen U) hbU hAU a) := by
  let qB := q.restrictOpen B
  let gB := g.restrictOpen B
  let W := nestedOpen (U := B) (V := U)
  let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
  let Kq := (exists_unique_native_nested_vector_H1_transport q hUB).choose
  let Kg := (exists_unique_native_nested_vector_H1_transport g hUB).choose
  let z := Kq.symm a
  have hz : Kq z = a := Kq.apply_symm_apply a
  have hq := (exists_unique_native_nested_vector_H1_transport q hUB).choose_spec.1.2.2.2.2.2 z
  obtain ⟨hbW, hAW, _⟩ := exists_native_open_metric_transport qB gB hbB hAB W
  let HW := vectorH1MetricEquiv (qB.restrictOpen W) (gB.restrictOpen W) hbW hAW
  let HB := vectorH1MetricEquiv qB gB hbB hAB
  let HU := vectorH1MetricEquiv (q.restrictOpen U) (g.restrictOpen U) hbU hAU
  have ht : HU (Kq z) = Kg (HW z) :=
    (native_nested_local_metric_transport q g hUB hbU hbW hAU hAW).2.1 z
  have hg := (exists_unique_native_nested_vector_H1_transport g hUB).choose_spec.1.2.2.2.2.2
    (HW z)
  refine ⟨vectorOpenH1Isometry qB W z, hq.symm.trans (congrArg _ hz), ?_⟩
  calc
    vectorOpenH1Isometry g B (HB (vectorOpenH1Isometry qB W z)) =
        vectorOpenH1Isometry g B (vectorOpenH1Isometry gB W (HW z)) :=
      congrArg (vectorOpenH1Isometry g B)
        (vectorH1MetricEquiv_openExtension qB gB hbB hAB W hbW hAW z)
    _ = vectorOpenH1Isometry g U (Kg (HW z)) := hg.symm
    _ = vectorOpenH1Isometry g U (HU (Kq z)) := congrArg _ ht.symm
    _ = vectorOpenH1Isometry g U (HU a) :=
      congrArg (fun v => vectorOpenH1Isometry g U (HU v)) hz

/-- Native metric transport preserves extension agreement using common local bounds. -/
theorem native_local_metric_extension_congruence
    (q g : SmoothRiemannianMetric I M) (B U V : TopologicalSpace.Opens M)
    (hUB : U ≤ B) (hVB : V ≤ B) :
    nativeLocalMetricExtensionCongruenceContract q g B U V := by
  unfold nativeLocalMetricExtensionCongruenceContract
  intro _σB _σU _σV qB qU qV gB gU gV CB CU CV KB KU KV
    hbB hAB hbU hAU hbV hAV HU HV a b hab
  obtain ⟨z, hz, hzg⟩ := common_carrier_lift q g B U hUB hbB hAB hbU hAU a
  obtain ⟨w, hw, hwg⟩ := common_carrier_lift q g B V hVB hbB hAB hbV hAV b
  have he : z = w := (vectorOpenH1Isometry q B).injective (hz.trans (hab.trans hw.symm))
  exact hzg.symm.trans ((congrArg (fun v => vectorOpenH1Isometry g B
    (vectorH1MetricEquiv qB gB hbB hAB v)) he).trans hwg)

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral

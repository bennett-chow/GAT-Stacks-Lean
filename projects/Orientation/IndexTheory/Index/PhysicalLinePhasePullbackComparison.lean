import IndexTheory.Index.PhysicalLinePhaseComparison
import Mathlib.Geometry.Manifold.ContMDiff.Basic
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.PhysicalLinePhasePullbackComparison
open Set Topology Bundle OrbitPrincipalFiber
open scoped ContDiff Manifold
variable {A E : Type*} [NormedAddCommGroup A]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  (S T : Set (A × E)) (u v : E)
  [aS : MulAction Circle S] [aT : MulAction Circle T]
  (haS : ∀ (z : Circle) (x : S), (z • x).val=UniversalCircle4.shiftCircle u z x.val)
  (haT : ∀ (z : Circle) (x : T), (z • x).val=UniversalCircle4.shiftCircle v z x.val)
  {V H Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace H] [TopologicalSpace Y] [ChartedSpace H Y]
  (I : ModelWithCorners ℝ V H)
  (qS : C(Y,QuotientBase (X:=S))) (qT : C(Y,QuotientBase (X:=T)))
  (hrep : ∀ y : Y, ∃ x : S, ∃ z : T,
    qS y=projection x ∧ qT y=projection z ∧ u+x.val.2=v+z.val.2)

include haS haT hrep in
/-- Exact original representatives identify both native patch domains and
phase cocycles. Thus smoothness transports to the actual original line. -/
theorem transition_contMDiffOn
    (hsmooth : ∀ l m : E →L[ℂ] ℂ,
      ContMDiffOn I 𝓘(ℝ,ℂ) ∞
        (fun y => ((CircleCoordinateBundle.transition (PhysicalPrincipalBundle.coordinate S u) l m (qS y) : Circle) : ℂ))
        (qS ⁻¹' (CircleCoordinatePrincipal.chartDomain (PhysicalPrincipalBundle.coordinate S u) l ∩
          CircleCoordinatePrincipal.chartDomain (PhysicalPrincipalBundle.coordinate S u) m)))
    (l m : E →L[ℂ] ℂ) :
    ContMDiffOn I 𝓘(ℝ,ℂ) ∞
      (fun y => ((CircleCoordinateBundle.transition (PhysicalPrincipalBundle.coordinate T v) l m (qT y) : Circle) : ℂ))
      (qT ⁻¹' (CircleCoordinatePrincipal.chartDomain (PhysicalPrincipalBundle.coordinate T v) l ∩
        CircleCoordinatePrincipal.chartDomain (PhysicalPrincipalBundle.coordinate T v) m)) := by
  have hd : qT ⁻¹' (CircleCoordinatePrincipal.chartDomain (PhysicalPrincipalBundle.coordinate T v) l ∩
      CircleCoordinatePrincipal.chartDomain (PhysicalPrincipalBundle.coordinate T v) m)=
      qS ⁻¹' (CircleCoordinatePrincipal.chartDomain (PhysicalPrincipalBundle.coordinate S u) l ∩
      CircleCoordinatePrincipal.chartDomain (PhysicalPrincipalBundle.coordinate S u) m) := by
    ext y
    obtain ⟨x,z,hx,hz,hspin⟩ := hrep y
    change (qT y ∈ _ ∧ qT y ∈ _) ↔ (qS y ∈ _ ∧ qS y ∈ _)
    rw [hx,hz]
    exact and_congr
      (PhysicalLinePhaseComparison.projection_comparison S T u v haS haT x z hspin l m).1.symm
      (PhysicalLinePhaseComparison.projection_comparison S T u v haS haT x z hspin m l).1.symm
  have hs := hsmooth l m
  rw [← hd] at hs
  apply hs.congr
  intro y hy
  obtain ⟨x,z,hx,hz,hspin⟩ := hrep y
  have h := (PhysicalLinePhaseComparison.projection_comparison S T u v haS haT x z hspin l m).2
  rw [hx,hz]
  exact (h (by simpa only [mem_preimage,hz] using hy)).symm
end IndexTheory.Index.PhysicalLinePhasePullbackComparison
#lint- only unusedArguments simpNF synTaut

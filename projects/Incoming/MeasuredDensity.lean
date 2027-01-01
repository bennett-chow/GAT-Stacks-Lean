/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
-- Private adaptation using Peng Lu’s scalar comparison in the original affine gauge.
import MarkedWitness
import MeasuredLabels
import OpenMeasure
import TerminalMoments
import AmbientMoment

/-! # The terminal top power on the regular labels

Use the equation at one proper time. The measured label map comes
from the completion marking and the open embedding of the resolution.
No assertion of full mass across the exceptional image is implicit.
-/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow.FixedMeasure

variable {σ : Type*} {A : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

open Set Filter
open scoped _root_.Topology ContDiff

open _root_.Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.Integral.Measure
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
open scoped _root_.Manifold
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

open _root_.MeasureTheory DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

private local instance {E : Type*} [NormedAddCommGroup E] : MeasurableSpace E := borel E
private local instance {E : Type*} [NormedAddCommGroup E] : BorelSpace E := ⟨rfl⟩
private local instance {Y : Type*} [TopologicalSpace Y] (Ω : TopologicalSpace.Opens Y) :
    MeasurableSpace Ω := borel Ω
private local instance {Y : Type*} [TopologicalSpace Y] (Ω : TopologicalSpace.Opens Y) :
    BorelSpace Ω := ⟨rfl⟩

open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing

open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Riemannian

open DifferentialGeometry.Geometry.Connection

open FCapacityCanonicalApproximation FCapacityReferenceVolumeRicciProof
open DifferentialGeometry.Geometry.VectorField

open scoped BoundedContinuousFunction
open DifferentialGeometry.Geometry

open MMPCheck

set_option maxHeartbeats 1200000 in
-- Keep the same resolution, smooth measure and completion labels through the comparison.
/-- Both measures have higher integrability on the regular labels for
the same ambient volume. The hypotheses on the Jacobian are geometric.
Neither of the needed integrability exponents is an input. -/
theorem _root_.MMPCheck.measured_density
    {V N X : Type} [TopologicalSpace X] [TopologicalSpace N] [T2Space N]
    {M M' : Scheme.{0}} {π : M ⟶ M'} {rV : V → (Spec (CommRingCat.of ℂ) ⟶ M)}
    {p : V → X} {πC : X → N}
    {E Y δ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Nontrivial E]
    [FiniteDimensional ℂ E] [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y] [Fintype δ]
    [TopologicalSpace V] [T2Space V] [SigmaCompactSpace V] [ConnectedSpace V]
    [ChartedSpace E V] [IsManifold 𝓘(ℂ, E) ∞ V]
    {Ω : TopologicalSpace.Opens Y} [SigmaCompactSpace Ω]
    {n : ℕ} {α : δ → ℝ} {mem : Y → δ → Prop} {regular : Ω → Prop}
    {q : Y → N} {H₁ : Y → E → ℝ} {iV : Ω → V} {AV BV : Form E V 2}
    {T t₀ : ℝ} {l : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) V}
    {φ : ℝ → C^∞⟮𝓘(ℝ, E), V; ℝ⟯}
    {D : TopologicalSpace.Opens Ω} {O : TopologicalSpace.Opens V} [PreconnectedSpace O]
    {kO : SmoothRiemannianMetric 𝓘(ℝ, E) O}
    (hn : Module.finrank ℂ E = n + 2) (hα : ∀ i, -1 < α i)
    (hm : ∀ y, y ∈ Ω ↔ ∀ i, mem y i)
    (hd : Dense (Set.range fun x : D => (x.val : Y)))
    (hw : MarkedWitness Ω n α mem regular q H₁ iV AV BV T t₀ l (fun t x => φ t x) D O kO)
    (hi : nativeDiscPointForward E iV) (eq : ∀ x : Ω, q x.val = πC (p (iV x)))
    {t : ℝ} {ht : t ∈ Ioo 0 T} {S : Type} {b : S → N} {j₀ : S → V}
    (ho : IncomingOnOpen ht l π rV p πC b j₀ O kO) :
    letI : MeasurableSpace V := borel V
    letI : MeasurableSpace N := borel N
    let : SigmaCompactSpace D := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, E) D.isOpen)
    let ι := fun x : D => q x.val.val
    let i := fun x : D => iV x
    ∀ (μ : Measure V) (u : V → ℝ), RegularMeasureSolution T AV BV μ φ l u →
    MeasurableEmbedding ι ∧
    ∃ Ψ : N → ℝ, UpperSemicontinuous Ψ ∧ (∃ K : ℝ, ∀ z, |Ψ z| ≤ K) ∧
    (∀ x : Ω, Tendsto (fun s => φ s (iV x)) (𝓝[<] T) (𝓝 (Ψ (q x)))) ∧
    ∃ h : SmoothRiemannianMetric 𝓘(ℝ, E) Y, CanonicalKahlerPotential.IsKahler h ∧
    ∃ W : Ω → ℝ, adaptedVolume (h.restrictOpen Ω) W = μ.comap iV ∧
    let kD := (h.restrictOpen Ω).restrictOpen D
    let mD := fun x : D => W x
    let ψD := Ψ ∘ ι
    adaptedVolume kD mD = μ.comap i ∧
    (∃ p : ℝ, 1 < p ∧ Integrable (fun z => mD z ^ p)
      (riemannianVolumeMeasure 𝓘(ℝ, E) D kD)) ∧
    ∃ hin : ∀ x : D, i x ∈ O,
    let j := fun x : D => (⟨i x, hin x⟩ : O)
    ∃ hr : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ iV,
    let β := DifferentialForm.pullback (Subtype.val : D → Ω) contMDiff_subtype_val
      (DifferentialForm.pullback iV hr BV)
    let σ := DifferentialForm.pullback (Subtype.val : D → Ω) contMDiff_subtype_val
      (DifferentialForm.pullback iV hr (T⁻¹ • (BV - AV)))
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ k : SmoothRiemannianMetric 𝓘(ℝ, E) D,
      TerminalData kD k mD ψD β σ T c C ∧
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ j ∧ nativeDiscPointIsometry k kO j ∧
      (∀ J : Y → ℝ, AmbientGram E J → (∀ z : D, 0 < J z.val.val) →
        let V₀ := riemannianVolumeMeasure 𝓘(ℝ, E) D kD
        let J₀ := fun z : D => J z.val.val
        ∀ θ : Measure N, θ = (V₀.withDensity (fun z => ENNReal.ofReal (J₀ z))).map ι →
          HasHigherDensity ((μ.comap i).map ι) θ ∧
          HasHigherDensity ((ENNReal.ofReal ((Module.finrank ℂ E).factorial : ℝ) •
            riemannianVolumeMeasure 𝓘(ℝ, E) D k).map ι) θ) ∧
      ∃ R : N → ℝ, Measurable R ∧ (∀ y, 0 ≤ R y) ∧ (∀ y, R y ≤ C) ∧
        (∀ x, R (ι x) = riemannianVolumeDensity kD k x / mD x) ∧
        (ENNReal.ofReal ((Module.finrank ℂ E).factorial : ℝ) •
          riemannianVolumeMeasure 𝓘(ℝ, E) D k).map ι =
          ((μ.comap i).map ι).withDensity (fun y => ENNReal.ofReal (R y)) := by
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  let : MeasurableSpace N := borel N
  let : BorelSpace N := ⟨rfl⟩
  let : SigmaCompactSpace D := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, E) D.isOpen)
  intro _ ι i μ u sol
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hr, _, hB, _, _, _, _, _, _, _, _, h, hk, Ψ, ha,
    hvol, lim, hin, c, C, hc, hC, k, term, hj, iso⟩ := hw
  have emb : MeasurableEmbedding ι :=
    measured_labels (b := ι) hi hin (regular_label_embedding ho) (fun x => eq x.val)
  have e := hvol μ t ht (sol.2.2.2.1 t ht)
  have e' := open_measure D (h.restrictOpen Ω) _ (forward_measurable hi) μ e
  obtain ⟨_, p₀, pp₀, _, ip⟩ := adapted_power ha hn hα hm
  obtain ⟨_, _, _, usc, bd, _⟩ := ha
  refine ⟨emb, Ψ, usc, bd, lim, h, hk, _, e, e', ⟨p₀, pp₀, ip D⟩, hin, hr, c, C, hc, hC, k,
    ?_, hj, iso, ?_, ?_⟩
  · rw [hB]
    exact term
  · intro J gram pj V₀ J₀ θ hθ
    have hp : ∀ y ∈ Set.range (fun x : D => (x.val : Y)), 0 < J y := by
      rintro _ ⟨z, rfl⟩
      exact pj z
    obtain ⟨a, pa, ia⟩ := ambient_moment h gram hd hp
    have ib := integrable_on_open_metric D (h.restrictOpen Ω)
      (integrable_on_open_metric Ω h ia)
    have mj : Measurable J₀ := (gram.1.comp
      (continuous_subtype_val.comp continuous_subtype_val)).measurable
    have res := terminal_moments ι emb _ _ _ _ _ _ term pp₀ pa mj
      (ae_of_all _ pj) (ip D) ib hθ
    rw [e'] at res
    exact res
  obtain ⟨R, mr, hn, hb, heq, mass⟩ := terminal_mass ι emb _ _ _ _ _ _ term
  rw [e'] at mass
  exact ⟨R, mr, hn, hb, heq, mass⟩

end DifferentialGeometry.PDE.RicciFlow.FixedMeasure
end

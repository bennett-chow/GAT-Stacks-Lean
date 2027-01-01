/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscCoverForms

/-! # Restrict the compact reference and extract the adapted cover -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.ComplexDifferential
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
open MeasureTheory DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Analysis.ConvexLogCutoff
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.PDE.RicciFlow


variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ, E) ∞ X]
attribute [local instance] ComplexManifold.realIsManifold
local notation "II" => 𝓘(ℝ, E)
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance (Ω : TopologicalSpace.Opens X) : MeasurableSpace Ω := borel Ω
private local instance (Ω : TopologicalSpace.Opens X) : BorelSpace Ω := ⟨rfl⟩

/-- Obtain the actual smooth logarithm, proper sublevels and
finite-volume restricted metric, and extract one finite cover
from neighborhoods on the compact ambient manifold. -/
def nativeDiscResolutionCoverContract (h : SmoothRiemannianMetric II X) : Prop :=
  CanonicalKahlerPotential.IsKahler h →
  ∀ (Ω : TopologicalSpace.Opens X) {ι : Type*} [Fintype ι] (r : X → ι → ℝ),
    (∀ p, p ∈ Ω ↔ 0 < ∏ i, r p i) →
    (∀ x : Ω, ∀ i, r x i ∈ Ioc (0 : ℝ) 1) →
    (∀ i, ContMDiff II 𝓘(ℝ) ∞ (fun x => r x i)) →
    let H := h.restrictOpen Ω
    let L := fun x : Ω => 1 - Real.log (∏ i, r x i)
    letI : SigmaCompactSpace Ω := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen II Ω.isOpen)
    ∀ (k : ℕ) (Θ : Form E Ω 2),
    (∀ F : C^∞⟮II, Ω; ℝ⟯, (∀ x, F x = L x) →
      ∀ x : X, ∃ O : Set X, IsOpen O ∧ x ∈ O ∧
        nativeDiscAdaptedPatch F H Θ k {y | (y : X) ∈ O}) →
    CanonicalKahlerPotential.IsKahler H ∧ IsFiniteMeasure (riemannianVolumeMeasure II Ω H) ∧
    ∃ F : C^∞⟮II, Ω; ℝ⟯, (∀ x, F x = L x) ∧ (∀ x, 1 ≤ F x) ∧
      (∀ z : ℝ, IsCompact {x | F x ≤ z}) ∧ ∃ (s : Finset X) (V : s → Set Ω),
        (∀ x, ∃ i, x ∈ V i) ∧ ∀ i, nativeDiscAdaptedPatch F H Θ k (V i)

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

private lemma finite_open_volume (h : SmoothRiemannianMetric II X) (Ω : TopologicalSpace.Opens X) :
    letI : SigmaCompactSpace Ω := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen II Ω.isOpen)
    IsFiniteMeasure (riemannianVolumeMeasure II Ω (h.restrictOpen Ω)) := by
  let : SigmaCompactSpace Ω := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen II Ω.isOpen)
  let : IsFiniteMeasure (riemannianVolumeMeasure II X h) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace h
  have hm : Measurable (Subtype.val : Ω → X) := continuous_subtype_val.measurable
  let μ := riemannianVolumeMeasure II Ω (h.restrictOpen Ω)
  have hf : IsFiniteMeasure (Measure.map (Subtype.val : Ω → X) μ) := by
    dsimp only [μ]
    rw [map_riemannianVolumeMeasure_restrictOpen h Ω]
    infer_instance
  constructor
  change μ univ < ⊤
  have hu := hf.measure_univ_lt_top
  rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ] at hu
  exact hu

omit [CompactSpace X] in
private lemma kahler_open (h : SmoothRiemannianMetric II X)
    (hh : CanonicalKahlerPotential.IsKahler h) (Ω : TopologicalSpace.Opens X) :
    CanonicalKahlerPotential.IsKahler (h.restrictOpen Ω) := by
  refine ⟨HolomorphicPullbackHarmonic.hermitian_restrictOpen h hh.1 Ω, ?_⟩
  rw [← HolomorphicPullbackHarmonic.fundamentalForm_restrictOpen,
    ← DifferentialForm.exteriorDerivative_pullback, hh.2]
  ext x v
  simp [DifferentialForm.pullback_apply]

/-- Take the subcover on the compact resolution, including the
divisor centers. Only then pass to the regular parts of those sets. -/
theorem native_disc_resolution_cover (h : SmoothRiemannianMetric II X) :
    nativeDiscResolutionCoverContract h := by
  intro hh Ω ι _ r ho hr hs H L k Θ hloc
  let : SigmaCompactSpace Ω := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen II Ω.isOpen)
  let R := fun p => ∏ i, r p i
  have hR : ContMDiff II 𝓘(ℝ) ∞ R :=
    ContMDiff.prod (f := fun i x => r x i) (fun i _ => hs i)
  have hp (x : Ω) : 0 < R x := (ho _).mp x.property
  have hf : ContMDiff II 𝓘(ℝ) ∞ (fun x : Ω => R x) := hR.comp contMDiff_subtype_val
  have hL : ContMDiff II 𝓘(ℝ) ∞ L :=
    contMDiff_const.sub (fun x =>
      (Real.contDiffAt_log.mpr (hp x).ne').contMDiffAt.comp x (hf x))
  let F : C^∞⟮II, Ω; ℝ⟯ := ⟨L, hL⟩
  refine ⟨kahler_open h hh Ω, finite_open_volume h Ω, F, fun _ => rfl, ?_, ?_, ?_⟩
  · intro x
    have hx : R x ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ => (hr x i).1.le) (fun i _ => (hr x i).2)
    change 1 ≤ 1 - Real.log (R x)
    linarith only [Real.log_nonpos (hp x).le hx]
  · intro z
    rw [Subtype.isCompact_iff]
    have he : Subtype.val '' {x : Ω | F x ≤ z} = {p | Real.exp (1 - z) ≤ R p} := by
      ext p
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact (Real.le_log_iff_exp_le (hp x)).mp (sub_le_comm.mp hx)
      intro hx
      have hp' := (Real.exp_pos (1 - z)).trans_le hx
      exact ⟨⟨p, (ho _).mpr hp'⟩, sub_le_comm.mp ((Real.le_log_iff_exp_le hp').mpr hx), rfl⟩
    rw [he]
    exact (isClosed_le continuous_const hR.continuous).isCompact
  choose O hopen hmem hpatch using hloc F (fun _ => rfl)
  have hc : (univ : Set X) ⊆ ⋃ x, O x := fun x _ => mem_iUnion.mpr ⟨x, hmem x⟩
  obtain ⟨s, hcov⟩ := isCompact_univ.elim_finite_subcover O hopen hc
  refine ⟨s, fun i => {y | (y : X) ∈ O i}, ?_, fun i => hpatch i⟩
  intro x
  obtain ⟨i, hi, hi'⟩ := mem_iUnion₂.mp (hcov (mem_univ (x : X)))
  exact ⟨⟨i, hi⟩, hi'⟩

end DifferentialGeometry.PDE.RicciFlow
end

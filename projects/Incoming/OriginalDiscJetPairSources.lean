/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscJetPair
import OriginalDiscAffineGrowthSources

/-! # Iteration of the interior estimates at every spatial order -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

open FCapacityCanonicalApproximation

universe u v

/-- No growth bound on the base nonlinear source is needed.
Only the first derivative estimate is supplied separately.
The constants may depend on the order, compact set and delay. -/
def nativeDiscSmoothJetsContract : Prop :=
  ∀ {X : Type u} {F : Type (max u v)}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (b : Module.Basis (Fin (Module.finrank ℝ X)) ℝ X)
    (A : Fin (Module.finrank ℝ X) → F → X) (f : F × (X →L[ℝ] F) → F)
    (w : ℝ → X → F) (g : ℝ → X → X →L[ℝ] X →L[ℝ] ℝ)
    (s T : ℝ) (Ω : Set X) (U : Set F),
    nativeDiscJetSystem b A f w g s T Ω U →
    (∀ L : Set X, IsCompact L → L ⊆ Ω → ∀ σ ∈ Ioo s T,
      ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ico σ T, ∀ z ∈ L, ‖fderiv ℝ (w t) z‖ ≤ B) →
    ∀ n : ℕ, ∀ L : Set X, IsCompact L → L ⊆ Ω → ∀ σ ∈ Ioo s T,
      ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ico σ T, ∀ z ∈ L, ‖iteratedFDeriv ℝ n (w t) z‖ ≤ B

private theorem joined_system
    {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (b : Module.Basis (Fin (Module.finrank ℝ X)) ℝ X)
    (A : Fin (Module.finrank ℝ X) → F → X) (f : F × (X →L[ℝ] F) → F)
    (w : ℝ → X → F) (g : ℝ → X → X →L[ℝ] X →L[ℝ] ℝ)
    (s T : ℝ) (Ω : Set X) (U : Set F)
    (hsys : nativeDiscJetSystem b A f w g s T Ω U)
    (hfirst : ∀ L : Set X, IsCompact L → L ⊆ Ω → ∀ σ ∈ Ioo s T,
      ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ico σ T, ∀ z ∈ L, ‖fderiv ℝ (w t) z‖ ≤ B) :
    let V := U ×ˢ (univ : Set (X →L[ℝ] F))
    let J := fun t z => (w t z, fderiv ℝ (w t) z)
    let P := fun i (x : F × (X →L[ℝ] F)) => A i x.1
    nativeDiscJetSystem b P (nativeDiscLiftSource b A f) J g s T Ω V ∧
      nativeDiscJetGrowth V (nativeDiscLiftSource b A f) := by
  intro V J P
  obtain ⟨ho, hu, ha, hf, hw, he, hbounds⟩ := hsys
  obtain ⟨hreg, hgr⟩ := native_disc_lift_growth b A f U hu ha hf
  have hd : ContDiffOn ℝ ∞ (Function.uncurry fun t => fderiv ℝ (w t)) (Ioo s T ×ˢ Ω) :=
    hw.fderiv_snd ho (by simp)
  refine ⟨⟨ho, hu.prod isOpen_univ, fun i =>
    (ha i).comp contDiffOn_fst (fun _ hx => hx.1), hreg, hw.prodMk hd, ?_, ?_⟩, hgr⟩
  · intro t ht z hz
    obtain ⟨hx, hdual, hp⟩ := he t ht z hz
    refine ⟨⟨hx, mem_univ _⟩, hdual, ?_⟩
    have hs : ContDiffAt ℝ ∞ (w t) z :=
      (hw.contDiffAt ((isOpen_Ioo.prod ho).mem_nhds ⟨ht, hz⟩)).comp z
        (contDiffAt_const.prodMk contDiffAt_id)
    apply native_disc_jet_pair b A f w t z hs hp
    apply native_disc_prolongation (fun i => b i) A f w (Ioo s T) Ω isOpen_Ioo ho hw
      (fun r hr y hy => (he r hr y hy).2.2) t ht z hz
    · exact fun i => ((ha i).contDiffAt (hu.mem_nhds hx)).differentiableAt (by simp)
    · exact (hf.contDiffAt ((hu.prod isOpen_univ).mem_nhds
        ⟨hx, mem_univ _⟩)).differentiableAt (by simp)
  intro L hL hl σ hσ
  obtain ⟨K, hk, hku, R, hr, h⟩ := hbounds L hL hl σ hσ
  obtain ⟨B, _, hb⟩ := hfirst L hL hl σ hσ
  let _ := FiniteDimensional.proper ℝ (X →L[ℝ] F)
  refine ⟨K ×ˢ Metric.closedBall 0 B, hk.prod (isCompact_closedBall _ _),
    Set.prod_mono hku (subset_univ _), R, hr, ?_⟩
  intro t ht z hz
  have hi : fderiv ℝ (w t) z ∈ Metric.closedBall 0 B :=
    Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hb t ht z hz)
  exact ⟨⟨(h t ht z hz).1, hi⟩, (h t ht z hz).2⟩

/-- Induct on the requested order, allowing the state space
to grow. Each step uses only a first derivative bound for the
current state. The clocks and the physical metric are unchanged. -/
theorem native_disc_smooth_jets : nativeDiscSmoothJetsContract := by
  intro X F _ _ _ _ _ _ b A f w g s T Ω U hsys hfirst n
  induction n generalizing F with
  | zero =>
    intro L hL hl σ hσ
    obtain ⟨K, hK, _, R, _, h⟩ := hsys.2.2.2.2.2.2 L hL hl σ hσ
    obtain ⟨B, hb⟩ := hK.exists_bound_of_continuousOn (continuousOn_id (s := K))
    refine ⟨max B 0, le_max_right _ _, ?_⟩
    intro t ht z hz
    rw [norm_iteratedFDeriv_zero]
    exact (hb _ (h t ht z hz).1).trans (le_max_left _ _)
  | succ n ih =>
    let J := fun t z => (w t z, fderiv ℝ (w t) z)
    let V := U ×ˢ (univ : Set (X →L[ℝ] F))
    let P := fun i (x : F × (X →L[ℝ] F)) => A i x.1
    obtain ⟨hj, hg⟩ := joined_system b A f w g s T Ω U hsys hfirst
    have hd := native_disc_variable_gradient b P (nativeDiscLiftSource b A f) J g s T Ω V hj hg
    intro L hL hl σ hσ
    obtain ⟨B, hb, h⟩ := ih P (nativeDiscLiftSource b A f) J V hj hd L hL hl σ hσ
    refine ⟨B, hb, ?_⟩
    intro t ht z hz
    have hi : t ∈ Ioo s T := ⟨hσ.1.trans_le ht.1, ht.2⟩
    have hs : ContDiffAt ℝ ∞ (J t) z :=
      (hj.2.2.2.2.1.contDiffAt ((isOpen_Ioo.prod hj.1).mem_nhds ⟨hi, hl hz⟩)).comp z
        (contDiffAt_const.prodMk contDiffAt_id)
    rw [← norm_iteratedFDeriv_fderiv]
    let proj := ContinuousLinearMap.snd ℝ F (X →L[ℝ] F)
    have hp : ‖proj‖ ≤ 1 := ContinuousLinearMap.norm_snd_le ..
    refine (proj.norm_iteratedFDeriv_comp_left hs (n := n) (by simp)).trans ?_
    exact (mul_le_of_le_one_left (norm_nonneg _) hp).trans (h t ht z hz)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_smooth_jets))

end DifferentialGeometry.PDE.RicciFlow
end

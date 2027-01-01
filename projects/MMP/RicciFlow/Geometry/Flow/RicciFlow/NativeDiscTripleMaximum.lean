/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscParabolicContact

/-! # Maximum over the moving unit triples -/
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

open DifferentialGeometry.Geometry FCapacityCanonicalApproximation

/-- Take a joint maximum without differentiating a family of
maximizing directions. A test triple supplies nonemptiness. -/
def nativeDiscTripleMaximumContract : Prop :=
  ∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (I : Set ℝ) (U : Set V) (G : ℝ → V → V →L[ℝ] V →L[ℝ] ℝ)
    (W : Set (ℝ × V)) (ρ T : ℝ × V → ℝ) (R A : ℝ),
    IsOpen U → IsCompact W → W ⊆ I ×ˢ U → (∀ r ∈ I, nativePositiveChart U (G r)) →
    (∀ u w, ContDiffOn ℝ ∞ (fun q : ℝ × V => G q.1 q.2 u w) (I ×ˢ U)) →
    ContinuousOn ρ W → ContinuousOn T W →
    let g := fun q : ℝ × V => G q.1 q.2
    let Γ := fun q : ℝ × V => nativeKahlerGamma (G q.1) q.2
    let f := fun q a d v => (ρ q * g q (Γ q v d) a) ^ 2 + A * T q
    (∀ q ∈ W, ∀ a, g q a a = 1 → ‖a‖ ≤ R) →
    ∀ z ∈ W, ∀ a d v, g z a a = 1 → g z d d = 1 → g z v v = 1 →
    ∃ y ∈ W, ∃ u w l, g y u u = 1 ∧ g y w w = 1 ∧ g y l l = 1 ∧
      ∀ q ∈ W, ∀ i j k, g q i i = 1 → g q j j = 1 → g q k k = 1 →
        f q i j k ≤ f y u w l

/-- Extend the compact triple argument to a time-space set.
Only the spatial first derivative of the metric enters the
component, so continuity follows from joint smoothness. -/
theorem native_disc_triple_maximum : nativeDiscTripleMaximumContract := by
  intro V _ _ _ I U G W ρ T R A ho hc hu h hs hρ ht g Γ f hr z hz a d v ha hd hv
  have hG : ContDiffOn ℝ ∞ (Function.uncurry G) (I ×ˢ U) :=
    contDiffOn_clm_apply.mpr fun l => contDiffOn_clm_apply.mpr fun j => hs l j
  let C := Metric.closedBall (0 : V) R
  let X := ↥W × ↥C × ↥C × ↥C
  let : CompactSpace ↥W := isCompact_iff_compactSpace.mp hc
  let : CompactSpace ↥C := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : V) R)
  let p := fun x : X => x.1.val
  let u := fun x : X => x.2.1.val
  let w := fun x : X => x.2.2.1.val
  let t := fun x : X => x.2.2.2.val
  have hp : Continuous p := by dsimp [p, X]; fun_prop
  have hi : Continuous u := by dsimp [u, X]; fun_prop
  have hj : Continuous w := by dsimp [w, X]; fun_prop
  have hk : Continuous t := by dsimp [t, X]; fun_prop
  have hx (x : X) : p x ∈ W := x.1.property
  have hg : Continuous (fun x => g (p x)) :=
    hG.continuousOn.comp_continuous hp fun x => hu (hx x)
  let Y := {x : X | g (p x) (u x) (u x) = 1 ∧ g (p x) (w x) (w x) = 1 ∧
    g (p x) (t x) (t x) = 1}
  have hY : IsClosed Y :=
    (isClosed_eq ((hg.clm_apply hi).clm_apply hi) continuous_const).inter
      ((isClosed_eq ((hg.clm_apply hj).clm_apply hj) continuous_const).inter
        (isClosed_eq ((hg.clm_apply hk).clm_apply hk) continuous_const))
  have hmem (q : ℝ × V) (hq : q ∈ W) (l : V) (hl : g q l l = 1) : l ∈ C :=
    Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hr q hq l hl)
  have hy : Y.Nonempty :=
    ⟨(⟨z, hz⟩, ⟨a, hmem z hz a ha⟩, ⟨d, hmem z hz d hd⟩, ⟨v, hmem z hz v hv⟩), ha, hd, hv⟩
  have h₁ : Continuous (fun x => ρ (p x)) :=
    hρ.comp_continuous hp hx
  have h₂ : Continuous (fun x => T (p x)) :=
    ht.comp_continuous hp hx
  let L := fun x : X => fderiv ℝ (G (p x).1) (p x).2
  have hL : Continuous L :=
    (hG.fderiv_snd (m := ∞) ho (by simp)).continuousOn.comp_continuous hp fun x => hu (hx x)
  have h₃ : Continuous (fun x => g (p x) (Γ (p x) (t x) (w x)) (u x)) := by
    refine Continuous.congr (f := fun x => (L x (t x) (w x) (u x) -
      L x (Complex.I • t x) (Complex.I • w x) (u x)) / 2) ?_ ?_
    · fun_prop
    intro x
    have hq := hu (hx x)
    have he := (native_kahler_connection V U _ (h _ hq.1) _ hq.2).2.2.2.2.2
      (t x) (w x) (u x)
    exact (div_eq_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr
      (he.symm.trans (mul_comm _ _))
  have hf : Continuous (fun x => f (p x) (u x) (w x) (t x)) :=
    ((h₁.mul h₃).pow 2).add (continuous_const.mul h₂)
  obtain ⟨x, hxy, hm⟩ := hY.isCompact.exists_isMaxOn hy hf.continuousOn
  refine ⟨p x, hx x, u x, w x, t x, hxy.1, hxy.2.1, hxy.2.2, ?_⟩
  intro q hq l j k hl hj' hk'
  let y : X := (⟨q, hq⟩, ⟨l, hmem q hq l hl⟩, ⟨j, hmem q hq j hj'⟩, ⟨k, hmem q hq k hk'⟩)
  exact hm (show y ∈ Y from ⟨hl, hj', hk'⟩)

end DifferentialGeometry.PDE.RicciFlow
end

import IndexTheory.Index.ActualLocalOrientationObstruction
import IndexTheory.Index.LevelSetFredholmCriticalValues
import IndexTheory.Index.PhaseChartDataCompatibility
import Mathlib.Tactic.Linter

/-!
# Literal-shape index nonpositivity with S06 only near compact sets

This is `LiteralShapeNonpositivity.index_nonpos_of_literal_shapes` with the orientation
premise weakened from `OrientableAtlas` to `ActualLocalOrientationObstruction.OrientableAtlasNear`:
every compact subset of the irreducible locus has an open neighbourhood with a locally constant
orientation. The proof is the same, with `no_smoothly_oriented_irreducible_locus_near`.

The original module docstring follows.

# Index nonpositivity in the conclusion shapes of Codex's literal SW theorems

Codex's literal SW modules prove, on the original carriers and conditional on the Coulomb
inverse `T3`, three statements:
- `SWCommonRegularValues4`: every nonempty open set of curvature values contains a common
  regular value of the full curvature map `f1` and the curvature-only map `f2`
  (`RegularAt`);
- `SWRegularReducible4`: at an `f2`-regular value `z` with positive reference index `k`,
  the Dirac operator at the reducible parameter `T3 (-z - c)` is Fredholm and onto, with
  finite-dimensional kernel of complex dimension `k`;
- `SWIrreducibleManifold4`: at an `f1`-regular value the irreducible quotient carries
  Codex's smooth witness atlas of dimension `2k - 1` (`ManifoldsAt`).

`index_nonpos_of_literal_shapes` takes exactly these three conclusions as hypotheses,
together with compactness of the solution fibres (S03) and orientability of the atlases
(S06), and proves `k ≤ 0`. The generic logic is checked here, before any substitution of
the large literal carriers.
-/
noncomputable section
set_option autoImplicit false
namespace IndexTheory.Index.LiteralShapeNonpositivityNear
open Set Topology
open scoped Manifold ContDiff
open LevelSetFredholmCriticalValues ActualPhysicalAtlasObstruction
open IndexTheory.Index.ActualIrreducibleLocusObstruction
open IndexTheory.Index.ActualLocalOrientationObstruction

/-- Regularity of the curvature map `f` at the value `z` on the irreducible Dirac level. -/
def RegularAt {P E F Z : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (G : P × E → F) (f : P × E → Z) (u : E) (z : Z) : Prop :=
  ∀ x : P × E, u+x.2 ≠ 0 → G x = 0 → f x = z → Function.Surjective (restrictedDerivative G f x)

/-- At every `f1`-regular value, Codex's witness atlas of dimension `2k - 1` is smooth. -/
def ManifoldsAt {P E F Z : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (G : P × E → F) (f1 : P × E → Z) (D : P → E →L[ℂ] F) (u : E)
    (hG : G=fun x => D x.1 (u+x.2))
    (hfeq : ∀ (z : Circle) x, f1 (UniversalCircle4.shiftCircle u z x) = f1 x) (k : ℤ) : Prop :=
  ∀ η : Z, RegularAt G f1 u η →
    let hS := PhaseChartDataCompatibility.physical_joint_fiber_invariant G f1 D u hG hfeq η
    let act := RegularFiberQuotientChart.physicalAction G f1 u η hS
    let hc := RegularFiberQuotientChart.physicalAction_continuous G f1 u η hS
    ∃ w : ∀ q : IrreducibleQuotientLocus.locus u act, IrreducibleQuotientManifold.Witness act k q,
      @IsManifold ℝ _ (EuclideanSpace ℝ (Fin (2*k-1).toNat)) _ _
        (EuclideanSpace ℝ (Fin (2*k-1).toNat)) _
        (𝓘(ℝ, EuclideanSpace ℝ (Fin (2*k-1).toNat))) ∞
        (IrreducibleQuotientManifold.openLocus (u := u) act hc) _
        (IrreducibleQuotientManifold.chartedSpace act hc k w)

variable {P E F Z : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [CompleteSpace F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

omit [CompleteSpace P] [InnerProductSpace ℂ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  [CompleteSpace F] in
/-- The curvature component is invariant under the physical phase shift. -/
theorem curvature_shift_invariant [NormedSpace ℂ E]
    (f1 : P × E → Z) (L : P →L[ℝ] Z) (B : E →L[ℝ] E →L[ℝ] Z) (c : Z) (u : E)
    (hf1 : f1=fun x => B (u+x.2) (u+x.2)-(c+L x.1))
    (hinv : ∀ (z : Circle) v, B ((z : ℂ) • v) ((z : ℂ) • v)=B v v) :
    ∀ (z : Circle) x, f1 (UniversalCircle4.shiftCircle u z x)=f1 x := by
  intro z x
  rw [hf1]
  change B (u + ((z : ℂ) • (u + x.2) - u)) (u + ((z : ℂ) • (u + x.2) - u)) - (c + L x.1) = _
  have hphys : u + ((z : ℂ) • (u + x.2) - u) = (z : ℂ) • (u + x.2) := by abel
  rw [hphys, hinv]

/-- **Index nonpositivity from the conclusions of Codex's literal SW theorems.** -/
theorem index_nonpos_of_literal_shapes
    (G : P × E → F) (f1 f2 : P × E → Z) (D : P → E →L[ℂ] F)
    (L : P →L[ℝ] Z) (B : E →L[ℝ] E →L[ℝ] Z) (c : Z) (u : E)
    (hG : G=fun x => D x.1 (u+x.2))
    (hf1 : f1=fun x => B (u+x.2) (u+x.2)-(c+L x.1))
    (hg : ContDiff ℝ ∞ G)
    (hB : ∀ v w, B v w=B w v)
    (hinv : ∀ (z : Circle) v, B ((z : ℂ) • v) ((z : ℂ) • v)=B v v)
    (T3 : Z →L[ℝ] P)
    (hr : L.comp T3=ContinuousLinearMap.id ℝ Z)
    (hl : T3.comp L=ContinuousLinearMap.id ℝ P) (k : ℤ)
    (hsel : ∀ W : Set Z, IsOpen W → W.Nonempty → ∃ z ∈ W, RegularAt G f1 u z ∧ RegularAt G f2 u z)
    (hred : ∀ z : Z, RegularAt G f2 u z → 0 < k →
      (D (T3 (-z-c))).IsFredholm ∧ Function.Surjective (D (T3 (-z-c))) ∧
        FiniteDimensional ℂ (D (T3 (-z-c))).ker ∧
        (Module.finrank ℂ (D (T3 (-z-c))).ker : ℤ) = k ∧ ∃ v, v ≠ 0 ∧ D (T3 (-z-c)) v = 0)
    (hman : ManifoldsAt G f1 D u hG (curvature_shift_invariant f1 L B c u hf1 hinv) k)
    (hcompact : ∀ η : Z, IsCompact {x | G x=0 ∧ f1 x=η})
    (horient : ∀ (η : Z) (hs : ∀ z x, UniversalCircle4.shiftCircle u z x ∈
        RegularFiberQuotientPatch.equationFiber G f1 η ↔ x ∈ RegularFiberQuotientPatch.equationFiber G f1 η)
      (w : ∀ q : IrreducibleQuotientLocus.locus u (RegularFiberQuotientChart.physicalAction G f1 u η hs),
        IrreducibleQuotientManifold.Witness (RegularFiberQuotientChart.physicalAction G f1 u η hs) k q),
      OrientableAtlasNear (u := u) (RegularFiberQuotientChart.physicalAction G f1 u η hs)
        (RegularFiberQuotientChart.physicalAction_continuous G f1 u η hs) k w) :
    k ≤ 0 := by
  by_contra hk
  rw [not_le] at hk
  obtain ⟨η, -, hreg1, hreg2⟩ := hsel univ isOpen_univ univ_nonempty
  obtain ⟨-, hD, hfinite, hdim, -⟩ := hred η hreg2 hk
  have hη : -(c+L (T3 (-η-c)))=η := by
    have h := congrArg (fun A : Z →L[ℝ] Z => A (-η-c)) hr
    change L (T3 (-η-c))=(-η-c) at h
    rw [h]
    abel
  obtain ⟨m, hm⟩ : ∃ m : ℕ, Module.finrank ℂ (D (T3 (-η-c))).ker = m + 1 :=
    ⟨Module.finrank ℂ (D (T3 (-η-c))).ker - 1, by omega⟩
  let hS := PhaseChartDataCompatibility.physical_joint_fiber_invariant G f1 D u hG
    (curvature_shift_invariant f1 L B c u hf1 hinv) η
  obtain ⟨w, hw⟩ := hman η hreg1
  let := IrreducibleQuotientManifold.chartedSpace (RegularFiberQuotientChart.physicalAction G f1 u η hS)
    (RegularFiberQuotientChart.physicalAction_continuous G f1 u η hS) k w
  have := hw
  exact no_smoothly_oriented_irreducible_locus_near G f1 D L B c u hG hf1 hg hB hinv T3 hr hl
    (T3 (-η-c)) η hη hD hfinite (hcompact η) m hm hS
    (EuclideanSpace ℝ (Fin (2 * k - 1).toNat)) (horient η hS w)

end IndexTheory.Index.LiteralShapeNonpositivityNear
#lint- only unusedArguments simpNF checkType synTaut

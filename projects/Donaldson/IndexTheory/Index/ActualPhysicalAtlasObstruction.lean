import IndexTheory.Index.ActualIrreducibleLocusObstruction
import IndexTheory.Index.OriginalIrreducibleManifold
import Mathlib.Tactic.Linter

/-!
# Conditional index bound on Codex's actual irreducible atlas

Codex's `OriginalIrreducibleManifold.exists_physical_manifold` builds a smooth atlas of
dimension `2k - 1` on the open irreducible locus of the original SW solution fibre. Its input
is the regular-point chart data `PointData` at every physically nonzero solution, with
index `2k - 1`. This file combines that atlas with
`ActualIrreducibleLocusObstruction.no_smoothly_oriented_irreducible_locus`.

`no_orientable_physical_atlas` assumes the following in the original Coulomb-slice SW model:
- an onto Dirac operator, and `dim_ℂ ker D_p = m + 1`;
- a compact solution fibre;
- Codex's chart data with some index `2k - 1`;
- every atlas so produced admits a locally constant tangent orientation (`OrientableAtlas`).

From these it derives `False`. The dimension identification `2k - 1 = 2m + 1` is not a
hypothesis: invariance of dimension along the actual collar forces it inside the proof.

Equivalently, once regularity (`PointData`), orientability (S06) and compactness (S03) are
supplied at a parameter with onto Dirac operator and finite-dimensional kernel, that kernel
is zero.
-/
noncomputable section
set_option autoImplicit false
namespace IndexTheory.Index.ActualPhysicalAtlasObstruction
open Set Topology
open scoped Manifold ContDiff
open OriginalProductCircleAction ReducibleBlockSplitting ReducibleEquationRecenter
open SplitSubmersionLevelSet EquivariantExcisionGraph ZeroSetCircleExcision
open RecenterSolutionQuotient
open IndexTheory.Index.SmoothHomologicalOrientation
open IndexTheory.Index.ActualIrreducibleLocusObstruction

/-- The atlas of Codex's irreducible locus selected by the witness family `w` admits a
locally constant tangent orientation once it is smooth (the orientation input S06). -/
def OrientableAtlas {P E F Z : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : P × E → F} {g : P × E → Z} {u : E} {η : Z}
    (act : MulAction Circle (RegularFiberQuotientPatch.equationFiber f g η))
    (hc : @ContinuousSMul Circle (RegularFiberQuotientPatch.equationFiber f g η) act.toSMul _ _)
    (k : ℤ) (w : ∀ q : IrreducibleQuotientLocus.locus u act,
      IrreducibleQuotientManifold.Witness act k q) : Prop :=
  letI := IrreducibleQuotientManifold.chartedSpace act hc k w
  ∀ [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * k - 1).toNat)) ∞
      (IrreducibleQuotientManifold.openLocus (u := u) act hc)],
    ∃ o : ∀ y : IrreducibleQuotientManifold.openLocus (u := u) act hc,
      Orientation ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * k - 1).toNat)) y)
        (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * k - 1).toNat)))),
      IsLocallyConstantOrientation o

variable {P E F Z : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [CompleteSpace F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- **Conditional index bound: Codex's actual atlas is not orientable when `ker D_p ≠ 0`.** -/
theorem no_orientable_physical_atlas
    (G : P × E → F) (f1 : P × E → Z) (D : P → E →L[ℂ] F)
    (L : P →L[ℝ] Z) (B : E →L[ℝ] E →L[ℝ] Z) (c : Z) (u : E)
    (hG : G=fun x => D x.1 (u+x.2))
    (hf1 : f1=fun x => B (u+x.2) (u+x.2)-(c+L x.1))
    (hg : ContDiff ℝ ∞ G)
    (hB : ∀ v w, B v w=B w v)
    (hinv : ∀ (z : Circle) v, B ((z : ℂ) • v) ((z : ℂ) • v)=B v v)
    (T3 : Z →L[ℝ] P)
    (hr : L.comp T3=ContinuousLinearMap.id ℝ Z)
    (hl : T3.comp L=ContinuousLinearMap.id ℝ P)
    (p : P) (η : Z) (hη : -(c+L p)=η) (hD : Function.Surjective (D p))
    (hfinite : FiniteDimensional ℂ (D p).ker)
    (hcompact : IsCompact {x | G x=0 ∧ f1 x=η})
    (m : ℕ) (hm : Module.finrank ℂ (D p).ker = m + 1)
    (hs : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ RegularFiberQuotientPatch.equationFiber G f1 η ↔
      x ∈ RegularFiberQuotientPatch.equationFiber G f1 η)
    (k : ℤ) (hData : IrreducibleQuotientManifold.PointData G f1 u η k)
    (horient : ∀ w, OrientableAtlas (u := u) (RegularFiberQuotientChart.physicalAction G f1 u η hs)
      (RegularFiberQuotientChart.physicalAction_continuous G f1 u η hs) k w) : False := by
  obtain ⟨w, hman, -, -⟩ := OriginalIrreducibleManifold.exists_physical_manifold hs k hData
  let := IrreducibleQuotientManifold.chartedSpace (RegularFiberQuotientChart.physicalAction G f1 u η hs)
    (RegularFiberQuotientChart.physicalAction_continuous G f1 u η hs) k w
  obtain ⟨o, ho⟩ := horient w
  exact no_smoothly_oriented_irreducible_locus G f1 D L B c u hG hf1 hg hB hinv T3 hr hl p η hη hD
    hfinite hcompact m hm hs (EuclideanSpace ℝ (Fin (2 * k - 1).toNat)) o ho

end IndexTheory.Index.ActualPhysicalAtlasObstruction
#lint- only unusedArguments simpNF checkType synTaut

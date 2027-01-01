import IndexTheory.Index.ActualRetainedInteriorCompact
import IndexTheory.Index.ActualPhysicalAtlasObstruction
import Mathlib.Tactic.Linter

/-!
# The whole-boundary obstruction needs orientations only near compact sets

`ActualIrreducibleLocusObstruction` and `ActualPhysicalAtlasObstruction` derive a contradiction
from an orientation of the *whole* open irreducible locus `Y` of the original SW solution
fibre. The argument only uses the orientation on the image of the retained interior, which lies
in a compact subset of `Y` (`ActualRetainedInteriorCompact`). This file therefore weakens the
orientation hypothesis to: every compact subset of `Y` has an open neighbourhood carrying an
orientation.
- `no_oriented_irreducible_locus_near`: homological orientations near compact sets;
- `no_smoothly_oriented_irreducible_locus_near`: locally constant tangent orientations near
  compact sets;
- `OrientableAtlasNear` and `no_orientable_physical_atlas_near`: the same for Codex's atlas.

This is the scope of Codex's kernel-orientation producer
`ActualConstructedJoinedRegularConsumer.actual_constructed_regular_orientation`, which works over
compact sets of irreducible solutions.
-/
noncomputable section
namespace IndexTheory.Index.ActualLocalOrientationObstruction
open Set Metric Topology Bundle OrbitPrincipalFiber DifferentialGeometry.Topology
open scoped Manifold ContDiff
open OriginalProductCircleAction ReducibleBlockSplitting ReducibleEquationRecenter
open SplitSubmersionLevelSet EquivariantExcisionGraph ZeroSetCircleExcision
open RecenterSolutionQuotient
open IndexTheory.Donaldson
open IndexTheory.Index.SmoothHomologicalOrientation
open IndexTheory.Index.ActualRetainedCollar IndexTheory.Index.SpinorFramedBundle
open IndexTheory.Index.OpenEmbeddingLocalOrientation
open IndexTheory.Index.ActualRetainedInteriorCompact
open IndexTheory.Index.ActualIrreducibleLocusObstruction
open IndexTheory.Index.ActualPhysicalAtlasObstruction

variable {P E F Z : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [CompleteSpace F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- **The irreducible locus has no homological orientation near its compact subsets.** -/
theorem no_oriented_irreducible_locus_near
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
    (M : Type) [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    [ChartedSpace M (IrreducibleQuotientManifold.openLocus (u := u)
      (RegularFiberQuotientChart.physicalAction G f1 u η hs)
      (RegularFiberQuotientChart.physicalAction_continuous G f1 u η hs))]
    (horient : ∀ K : Set (IrreducibleQuotientManifold.openLocus (u := u)
      (RegularFiberQuotientChart.physicalAction G f1 u η hs)
      (RegularFiberQuotientChart.physicalAction_continuous G f1 u η hs)), IsCompact K →
      ∃ U : TopologicalSpace.Opens (IrreducibleQuotientManifold.openLocus (u := u)
        (RegularFiberQuotientChart.physicalAction G f1 u η hs)
        (RegularFiberQuotientChart.physicalAction_continuous G f1 u η hs)), K ⊆ U ∧
        ∃ μ : ∀ y : U, integralLocalHomology (Module.finrank ℝ M) y,
          IsLocallyRealizedOrientation (Module.finrank ℝ M) μ) : False := by
  have := t2_openLocus G f1 u η hcompact hs
  obtain ⟨hR, hs0, ε, hε, δ, hδ, hdata⟩ := actual_retained_collar
    G f1 D L B c u hG hf1 hg hB hinv T3 hr hl p η hη hD hfinite hcompact m hm
  obtain ⟨hR1, hs1, hemb⟩ := actual_retained_interior_embeds_compact
    G f1 D L B c u hG hf1 hg hB hinv T3 hr hl p η hη hD hcompact
  obtain ⟨hup, ⟨hcont, hcU, ht2, s, hs_eq, hs_ne⟩, hcollar⟩ :=
    hdata (ε / 2) (half_pos hε) (half_lt_self hε)
  obtain ⟨hup1, j, hj, ⟨K, hK, hKL, hjK⟩, hjeq⟩ := hemb δ (ε / 2) hδ (half_pos hε)
  -- The compact set, seen in the open locus.
  let K' : Set (IrreducibleQuotientManifold.openLocus (u := u)
      (RegularFiberQuotientChart.physicalAction G f1 u η hs)
      (RegularFiberQuotientChart.physicalAction_continuous G f1 u η hs)) := Subtype.val ⁻¹' K
  have hK' : IsCompact K' := by
    rw [Subtype.isCompact_iff]
    convert hK using 1
    ext w
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hw
      exact ⟨⟨w, hKL hw⟩, hw, rfl⟩
  obtain ⟨U, hKU, μ, hμ⟩ := horient K' hK'
  let j'' : C(_, U) :=
    ⟨fun q => ⟨⟨j q, hKL (hjK ⟨q, rfl⟩)⟩, hKU (hjK ⟨q, rfl⟩)⟩,
      (j.continuous.subtype_mk _).subtype_mk _⟩
  have hj'' : IsOpenEmbedding j'' := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap j''.continuous
      (fun a b h => hj.injective (congrArg (fun w : U => w.1.1) h)) (fun V hV => ?_)
    have himg : j'' '' V = (fun w : U => w.1.1) ⁻¹' (j '' V) := by
      ext w
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨v, hv, rfl⟩
      · rintro ⟨v, hv, hvw⟩
        exact ⟨v, hv, Subtype.ext (Subtype.ext hvw)⟩
    rw [himg]
    exact (hj.isOpenMap V hV).preimage (continuous_subtype_val.comp continuous_subtype_val)
  have := hfinite
  let := originalSolutionAction G f1 u η hs0
  let upstairs := solutionHomeomorph G f1 p u η '' LocalGraphExcision.exterior
    (equation G f1 p u η) (kernelProjection (fderiv ℝ (equation G f1 p u η) 0)
      (rightInverse (D p) hD T3) hR) δ (ε / 2)
  let := CompactCircleSolutionQuotient.invariantSetAction upstairs (fun z x => z • x)
    (fun x => one_smul Circle x) (fun z t x => mul_smul z t x) hup
  exact no_oriented_embedding_of_collar (D p).ker m hm s hs_eq hs_ne _ (ε / 2) _ hcollar
    j'' hj'' μ hμ

/-- **The irreducible locus has no locally constant tangent orientation near its compact
subsets**, for any `C¹` atlas of any dimension. -/
theorem no_smoothly_oriented_irreducible_locus_near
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
    (M : Type) [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    [ChartedSpace M (IrreducibleQuotientManifold.openLocus (u := u)
      (RegularFiberQuotientChart.physicalAction G f1 u η hs)
      (RegularFiberQuotientChart.physicalAction_continuous G f1 u η hs))]
    [IsManifold 𝓘(ℝ, M) 1 (IrreducibleQuotientManifold.openLocus (u := u)
      (RegularFiberQuotientChart.physicalAction G f1 u η hs)
      (RegularFiberQuotientChart.physicalAction_continuous G f1 u η hs))]
    (horient : ∀ K : Set (IrreducibleQuotientManifold.openLocus (u := u)
      (RegularFiberQuotientChart.physicalAction G f1 u η hs)
      (RegularFiberQuotientChart.physicalAction_continuous G f1 u η hs)), IsCompact K →
      ∃ U : TopologicalSpace.Opens (IrreducibleQuotientManifold.openLocus (u := u)
        (RegularFiberQuotientChart.physicalAction G f1 u η hs)
        (RegularFiberQuotientChart.physicalAction_continuous G f1 u η hs)), K ⊆ U ∧
        ∃ o : ∀ y : U, Orientation ℝ (TangentSpace 𝓘(ℝ, M) y) (Fin (Module.finrank ℝ M)),
          IsLocallyConstantOrientation o) : False := by
  have := t2_openLocus G f1 u η hcompact hs
  refine no_oriented_irreducible_locus_near G f1 D L B c u hG hf1 hg hB hinv T3 hr hl p η hη hD
    hfinite hcompact m hm hs M (fun K hK => ?_)
  obtain ⟨U, hKU, o, ho⟩ := horient K hK
  obtain ⟨μ, hμ, hloc⟩ := exists_homological_orientation o ho
  exact ⟨U, hKU, μ, hμ, hloc⟩

/-- The atlas of Codex's irreducible locus selected by the witness family `w` admits, near every
compact subset, a locally constant tangent orientation once it is smooth. This is S06 restricted
to compact sets. -/
def OrientableAtlasNear {P E F Z : Type}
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
    ∀ K : Set (IrreducibleQuotientManifold.openLocus (u := u) act hc), IsCompact K →
      ∃ U : TopologicalSpace.Opens (IrreducibleQuotientManifold.openLocus (u := u) act hc),
        K ⊆ U ∧
        ∃ o : ∀ y : U, Orientation ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * k - 1).toNat)) y)
          (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * k - 1).toNat)))),
          IsLocallyConstantOrientation o

/-- **Conditional index bound with S06 only near compact sets: Codex's actual atlas is not
orientable near compact sets when `ker D_p ≠ 0`.** -/
theorem no_orientable_physical_atlas_near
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
    (horient : ∀ w, OrientableAtlasNear (u := u) (RegularFiberQuotientChart.physicalAction G f1 u η hs)
      (RegularFiberQuotientChart.physicalAction_continuous G f1 u η hs) k w) : False := by
  obtain ⟨w, hman, -, -⟩ := OriginalIrreducibleManifold.exists_physical_manifold hs k hData
  let := IrreducibleQuotientManifold.chartedSpace (RegularFiberQuotientChart.physicalAction G f1 u η hs)
    (RegularFiberQuotientChart.physicalAction_continuous G f1 u η hs) k w
  exact no_smoothly_oriented_irreducible_locus_near G f1 D L B c u hG hf1 hg hB hinv T3 hr hl p η hη
    hD hfinite hcompact m hm hs (EuclideanSpace ℝ (Fin (2 * k - 1).toNat)) (horient w)

end IndexTheory.Index.ActualLocalOrientationObstruction
#lint- only unusedArguments simpNF checkType synTaut
